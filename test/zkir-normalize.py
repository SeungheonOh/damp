"""Rewrite a compactc ZKIR file into the form Damp emits for the same circuit,
undoing the differences documented in docs/tokens.md ("Differences from
compactc"): those of the token library (1 to 3), the one of typed values (4)
and the two of byte arithmetic (5, 6).

1. compactc computes a persistent hash again each time the source asks for it;
   Damp shares a hash of the same inputs. A `persistent_hash` whose alignment
   and inputs equal an earlier one is dropped, with its `bytes_into_natives`,
   and later uses refer to the earlier results.
2. compactc writes some constants through `copy` (the zero top byte of
   `upgradeFromTransient`), and then selects between that copy and the same
   constant; Damp uses the constant and folds the select. A `copy` of a
   constant is dropped and replaced by the constant; a `cond_select` whose two
   branches are then the same constant is replaced by it.
3. compactc's coin commitment inside `writeCoin`/`insertCoin`/`pushFrontCoin`
   (its built-in `rt-coin-commit`, not the library's `coinCommitment`) selects
   the recipient's bytes with a `cond_select` even when the selector is a
   constant (`right(kernel.self())`: bit 0); Damp folds it. A `cond_select`
   with a constant bit is replaced by the branch it picks.
4. compactc declares the result of a ledger query (`public_input`) before it
   `encode`s a typed value the query takes (the key of `Map.member` or
   `Set.member`); Damp encodes the value where it is handed to the query,
   before the query's instructions. An `encode` that directly follows
   `public_input`s is moved in front of them (not in front of the
   `public_input` of the value it encodes: that is a typed value being read).
5. compactc takes a byte of a `Bytes` value with two `div_mod_power_of_two`:
   the quotient by `2 ^ 8k`, then that quotient's remainder by `2 ^ 8`. For
   the top byte of a limb the quotient is already below `2 ^ 8`, because the
   limb was range-checked (`constrain_bits`); Damp's default level knows the
   bound and uses the quotient itself (`Damp/Optimize/Bounds.lean`, rule 2).
   A `div_mod_power_of_two` by `2 ^ bits` of a value that the preceding
   `constrain_bits` and `div_mod_power_of_two` instructions bound below
   `2 ^ bits`, and whose quotient nothing reads, is dropped, and later uses of
   its remainder refer to the value. (The dropped instruction can only yield
   quotient 0 and the value as remainder, so it constrains nothing new.)
6. compactc computes the negation of a constant with a `neg` instruction (the
   `- 128`, `- 64`, … of `ed25519Verify`'s test of the low bit of a byte);
   Damp's default level folds it (`mkNeg` of `Damp/Optimize/Simplify.lean`).
   A `neg` of a constant is dropped and replaced by the negated constant.

Usage: python3 -I test/zkir-normalize.py IN.zkir OUT.zkir
Used by test/oracle.sh only for circuits listed in test/oracle/known-differences.
"""
import json, sys

src = json.load(open(sys.argv[1]))
ren, hashes, natives, out = {}, {}, {}, []
width = {}   # register -> a number of bits its value is known to fit (rule 5)

def operands_of(ins):
    for k, v in ins.items():
        if k in ('output', 'outputs'): continue
        for x in (v if isinstance(v, list) else [v]):
            if isinstance(x, str): yield x

# Registers some instruction reads.
used = {x for ins in src['instructions'] for x in operands_of(ins)}

def sub(v):
    if isinstance(v, str): return ren.get(v, v)
    if isinstance(v, list): return [sub(x) for x in v]
    return v

def is_const(v): return isinstance(v, str) and v.startswith(('0x', '-0x'))

# The scalar field's order; an immediate is a field element, written as its
# bytes least significant first, as Damp writes one that is not small.
P = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

def value(c):
    v = int.from_bytes(bytes.fromhex(c.lstrip('-')[2:]), 'little')
    return -v if c.startswith('-') else v

def imm(v):
    v %= P
    return '0x' + v.to_bytes(max(1, (v.bit_length() + 7) // 8), 'little').hex()

for ins in src['instructions']:
    i = {k: sub(v) for k, v in ins.items()}
    op = i['op']
    if op == 'copy' and is_const(i['val']):
        ren[i['output']] = i['val']; continue
    if op == 'cond_select' and is_const(i['a']) and i['a'] == i['b']:
        ren[i['output']] = i['a']; continue
    if op == 'cond_select' and i['bit'] in ('0x00', '0x01'):
        ren[i['output']] = i['a'] if i['bit'] == '0x01' else i['b']; continue
    if op == 'neg' and is_const(i['a']):
        ren[i['output']] = imm(-value(i['a'])); continue
    if op == 'constrain_bits':
        width[i['val']] = min(i['bits'], width.get(i['val'], i['bits']))
    if op == 'div_mod_power_of_two':
        quo, rem = ins['outputs']
        w = width.get(i['val'])
        if w is not None and w <= i['bits'] and quo not in used:
            ren[rem] = i['val']; continue
        if w is not None: width[quo] = max(w - i['bits'], 0)
        width[rem] = i['bits'] if w is None else min(w, i['bits'])
    if op == 'persistent_hash':
        key = json.dumps([i['alignment'], i['inputs']])
        if key in hashes:
            ren[i['output']] = hashes[key]; continue
        hashes[key] = i['output']
    if op == 'bytes_into_natives':
        if i['bytes'] in natives:
            for a, b in zip(i['outputs'], natives[i['bytes']]): ren[a] = b
            continue
        natives[i['bytes']] = i['outputs']
    if op == 'encode':
        k = len(out)
        while k > 0 and out[k - 1]['op'] == 'public_input' and out[k - 1]['output'] != i['input']: k -= 1
        out.insert(k, i); continue
    out.append(i)

src['instructions'] = out
json.dump(src, open(sys.argv[2], 'w'), indent=2)
