/-
F1 (fidelity run, test only). The on-curve test of `solana_pubkey::bytes_are_curve_point` (solana-pubkey 2.4.0
src/lib.rs:456, host build), which is `CompressedEdwardsY::from_slice(b).decompress().is_some()` of
curve25519-dalek 4.1.3 (src/edwards.rs:194-220): y is the low 255 bits of `b` reduced mod p
(`FieldElement::from_bytes` masks bit 255 and does not require a canonical encoding); u = y^2 - 1,
v = d y^2 + 1; `sqrt_ratio_i(u, v)` reports a square exactly when u = 0, or v != 0 and u/v is a square in
GF(p). For v != 0, u/v is a square iff u*v is, decided here by Euler's criterion. The sign bit does not
affect the result (`step_2` only negates x).
On Solana, `Pubkey::create_program_address` calls the `sol_create_program_address` syscall, which applies the
same test (agave `Pubkey::create_program_address` inside the syscall).
Checked in the host job against Rust `Pubkey::create_program_address` on seeded random seeds. Never imported
by a proof.
-/
module
@[expose] public section

namespace F1.Ed25519

def p : Nat := 2 ^ 255 - 19
def d : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555

def powMod (b e m : Nat) : Nat := Id.run do
  let mut result := 1 % m
  let mut base := b % m
  let mut exp := e
  while exp > 0 do
    if exp % 2 == 1 then
      result := result * base % m
    base := base * base % m
    exp := exp / 2
  return result

/-- Little-endian value of the 32 bytes with bit 255 cleared. -/
def yOf (b : ByteArray) : Nat := Id.run do
  let mut y := 0
  for i in [0:32] do
    let byte := if i == 31 then (b.get! 31).toNat % 128 else (b.get! i).toNat
    y := y + byte * 2 ^ (8 * i)
  return y

def isCurvePoint (b : ByteArray) : Bool :=
  if b.size != 32 then false else
  let y := yOf b % p
  let yy := y * y % p
  let u := (yy + p - 1) % p
  let v := (d * yy + 1) % p
  if v == 0 then u == 0
  else u == 0 || powMod (u * v % p) ((p - 1) / 2) p == 1

end F1.Ed25519
