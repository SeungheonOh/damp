/-!
# BLS12-381 scalar field and Blaster-friendly primitives

Field elements are represented as raw `Nat` values below `FR` (just as `blaster-evm`
represents 256-bit words as raw `Nat` below `2^256`). Well-formedness is an explicit
hypothesis (`x < FR`) rather than a proof-carrying structure field, so Blaster keeps
bounded arithmetic in linear integer arithmetic (`LIA`).
-/

namespace DampBlaster

/-- Order of the BLS12-381 scalar field. -/
def FR : Nat :=
  0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

def U8 : Nat := 2 ^ 8
def U16 : Nat := 2 ^ 16
def U32 : Nat := 2 ^ 32
def U64 : Nat := 2 ^ 64
def U248 : Nat := 2 ^ 248
def U256 : Nat := 2 ^ 256

/-- A value boxed in a single-constructor `inductive` (not a `structure`) so Blaster
    unrolls recursion over concrete ASTs, register files, and overlays even when
    carried values contain free variables. -/
inductive Box (α : Type) where
  | mk (val : α)

namespace Fr

def add (a b : Nat) : Nat := (a + b) % FR
def mul (a b : Nat) : Nat := (a * b) % FR
def neg (a : Nat) : Nat := if a = 0 then 0 else FR - a
def ofBool (b : Bool) : Nat := if b then 1 else 0

/-- Bit-width predicate used by `constrain_bits` and `less_than`. -/
def fitsBitsB (x n : Nat) : Bool := decide (n < 255) && decide (x < 2 ^ n)

def fitsBits (x n : Nat) : Prop := n < 255 ∧ x < 2 ^ n

end Fr

end DampBlaster
