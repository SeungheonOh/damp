// Malicious-prover check: build a witness by evaluating each instruction with its
// IN-CIRCUIT meaning (no preprocess), prove with `prove_unchecked`, then verify.
#[path = "common/mod.rs"]
mod common;

use common::TestParams;
use midnight_zkir::{Identifier, IrSource, Preprocessed, ir_types::IrValue};
use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use serde_json::Value;
use std::collections::HashMap;
use transient_crypto::curve::Fr;
use transient_crypto::hash::transient_hash;
use transient_crypto::proofs::{PARAMS_VERIFIER, Zkir};

fn imm(s: &str) -> Fr {
    let (neg, h) = match s.strip_prefix('-') { Some(r) => (true, r), None => (false, s) };
    let bytes = hex::decode(h.trim_start_matches("0x")).unwrap();
    let mut acc = Fr::from(0u64);
    for b in bytes.iter().rev() { acc = acc * Fr::from(256u64) + Fr::from(*b as u64); }
    if neg { Fr::from(0u64) - acc } else { acc }
}

fn get(m: &HashMap<String, Fr>, s: &str) -> Fr {
    if s.starts_with('%') { *m.get(s).unwrap_or_else(|| panic!("unbound {s}")) } else { imm(s) }
}

/// Evaluate in-circuit semantics; `free` gives values for transcript reads and inputs.
fn forge(ir: &Value, free: &[(&str, u64)]) -> (HashMap<String, Fr>, Vec<Fr>, Vec<Option<usize>>) {
    let mut m: HashMap<String, Fr> = free.iter().map(|(k, v)| (k.to_string(), Fr::from(*v))).collect();
    let mut pis = vec![];
    let mut skips = vec![];
    for ins in ir["instructions"].as_array().unwrap() {
        let s = |k: &str| ins[k].as_str().unwrap().to_string();
        match ins["op"].as_str().unwrap() {
            "mul" => { let v = get(&m, &s("a")) * get(&m, &s("b")); m.insert(s("output"), v); }
            "add" => { let v = get(&m, &s("a")) + get(&m, &s("b")); m.insert(s("output"), v); }
            "test_eq" => { let v = if get(&m, &s("a")) == get(&m, &s("b")) { 1u64 } else { 0 }; m.insert(s("output"), Fr::from(v)); }
            "cond_select" => { let v = if get(&m, &s("bit")) == Fr::from(1u64) { get(&m, &s("a")) } else { get(&m, &s("b")) }; m.insert(s("output"), v); }
            "impact" => {
                let g = get(&m, &s("guard"));
                let xs = ins["inputs"].as_array().unwrap();
                for x in xs { pis.push(if g == Fr::from(1u64) { get(&m, x.as_str().unwrap()) } else { Fr::from(0u64) }); }
                skips.push(if g == Fr::from(1u64) { None } else { Some(xs.len()) });
            }
            "private_input" | "public_input" | "assert" | "constrain_to_boolean" | "constrain_eq" | "output" => {}
            op => panic!("unsupported {op}"),
        }
    }
    (m, pis, skips)
}

async fn attempt(file: &str, claim: &str, free: &[(&str, u64)]) -> String {
    let txt = std::fs::read_to_string(file).unwrap();
    let json: Value = serde_json::from_str(&txt).unwrap();
    let ir = IrSource::load(txt.as_bytes()).unwrap();
    let (mem, _own_pis, skips) = forge(&json, free);
    // The public statement claimed: the pis the O3 circuit yields for this witness.
    let cjson: Value = serde_json::from_str(&std::fs::read_to_string(claim).unwrap()).unwrap();
    let (_, body_pis, _) = forge(&cjson, free);
    let inputs: Vec<Fr> = json["inputs"].as_array().unwrap().iter().map(|i| mem[i["name"].as_str().unwrap()]).collect();
    let rand = Fr::from(7u64);
    let mut pre = vec![rand];
    pre.extend(inputs.iter().copied());
    let comm = transient_hash(&pre);
    let binding = Fr::from(42u64);
    let mut pis = vec![binding, comm];
    pis.extend(body_pis);
    let memory: HashMap<Identifier, IrValue> =
        mem.iter().map(|(k, v)| (Identifier(k.clone()), IrValue::Native(*v))).collect();
    let (pk, vk) = ir.keygen(&TestParams).await.unwrap();
    let preproc = Preprocessed { memory, pis: pis.iter().map(|x| x.0).collect(), pi_skips: skips, binding_input: binding.0, comm_comm: Some((comm.0, rand.0)) };
    let proof = ir.prove_unchecked(&mut ChaCha20Rng::from_seed([42; 32]), &TestParams, pk, preproc).await;
    let res = match proof {
        Err(e) => format!("PROVE-ERROR {e}"),
        Ok(p) => match vk.verify(&PARAMS_VERIFIER, &p, pis.iter().copied()) {
            Ok(()) => "VERIFIED (forgery accepted)".to_string(),
            Err(e) => format!("VERIFY-REJECTED {e:?}"),
        },
    };
    let line = format!("{file}: free={free:?} claimed-pis={:?} => {res}", pis);
    println!("FORGE {line}");
    line
}

#[test]
fn forge_all() { futures_executor::block_on(forge_all_inner()) }
async fn forge_all_inner() {
    let d = env!("FORGE_IR");
    for lvl in ["no-opt", "default", "O2", "O3"] {
        // F4-1: x = 2, i = 3 (x*i = 6 != 1)
        attempt(&format!("{d}/{lvl}-inverse.zkir"), &format!("{d}/claim-inverse.zkir"), &[("%x.0", 2), ("%t.1", 3)]).await;
        // honest control: x = 1, i = 1
        attempt(&format!("{d}/{lvl}-inverse.zkir"), &format!("{d}/claim-inverse.zkir"), &[("%x.0", 1), ("%t.1", 1)]).await;
        // G1: g = 0, guarded witness cell = 5 written to the ledger
        attempt(&format!("{d}/{lvl}-guarded.zkir"), &format!("{d}/claim-guarded.zkir"), &[("%g.0", 0), ("%t.1", 5)]).await;
        // G2: g = 0, guarded ledger-read cell = 5 written to `other`
        attempt(&format!("{d}/{lvl}-guardedRead.zkir"), &format!("{d}/claim-guardedRead.zkir"), &[("%g.0", 0), ("%t.1", 5)]).await;
    }
}
