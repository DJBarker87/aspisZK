import AspisX2.Funs

/-! SdkAddressDerivation, adopted ASPIS-TRUST-ROWS-20261112.md:69 and
Pool external trust-map rows 38-40: "find_program_address /
create_program_address / create_with_seed compute the address as SHA-256 of
the stated bytes, with the off-curve rule for program addresses (syscall on
SBF, SDK code on host)".

Pinned Cargo.lock at 25693841f3e: solana-pubkey 2.4.0. Source:
/Users/dominic/.cargo/registry/src/index.crates.io-1949cf8c6b5b557f/solana-pubkey-2.4.0/src/lib.rs
SHA256 a667b28ce392328ef9ef3a6a4ef24606e9c764d58c9c536afe1d22a191898a24.
Lines 800-803: find calls try_find and panics on None, with message
"Unable to find a viable program address bump seed".
Lines 828-841: bump starts at u8::MAX; 0..u8::MAX tries 255 through 1;
seeds_with_bump.push(&bump_seed); create_program_address success returns
Some((address, bump_seed[0])); InvalidSeeds continues; other errors break;
exhaustion returns None. Lines 845-859 use sol_try_find_program_address on
SBF, returning Some on SUCCESS and None otherwise.

The contract specifies the descending search exactly, including its failure
on exhaustion; the successful consistency projection is included explicitly.
It does not prove SHA-256 fidelity or the syscall implementation.
The adopted row is instantiated as a hypothesis, never as an axiom. -/
namespace AspisContracts.SdkAddressDerivation
open Aeneas Aeneas.Std

/-- Search at n, n-1, ..., 1. Zero is the failure base case and is
never passed to create. Only InvalidSeeds (retry=true) continues searching;
other SDK errors and exhaustion abort the handler. -/
def search {S K E : Type} (create : S → U8 → Result (core.result.Result K E))
    (retry : E → Bool) (s : S) : (n : Nat) → n ≤ 255 → Result (K × U8)
  | 0, _ => Result.fail .panic
  | n+1, hn => do
    let bump := U8.ofNat (n+1) hn
    let r ← create s bump
    match r with
    | .Ok k => .ok (k,bump)
    | .Err e => if retry e then search create retry s n (by omega)
                else Result.fail .panic

/-- Exact descending search plus its successful find/create projection. -/
def findCreateRelation {S K E : Type}
    (find : S → Result (K × U8))
    (create : S → U8 → Result (core.result.Result K E))
    (retry : E → Bool) : Prop :=
  (∀ s k b, find s = .ok (k,b) → create s b = .ok (.Ok k)) ∧
  (∀ s, find s = search create retry s 255 (by decide))

/-- A returning satisfier: the first attempted bump, 255, succeeds. -/
theorem unit_satisfier : findCreateRelation
    (fun (_ : Unit) => Result.ok ((), 255#u8))
    (fun (_ : Unit) (_ : U8) => Result.ok
      (core.result.Result.Ok () : core.result.Result Unit Unit))
    (fun _ => true) := by
  constructor
  · intro s k b h
    cases k
    rfl
  · intro s
    rw [search]
    simp only [bind_ok]
    rfl

/-- Find-success/create-Err cannot satisfy the contract. -/
theorem unit_violator : ¬ findCreateRelation
    (fun (_ : Unit) => Result.ok ((), 255#u8))
    (fun (_ : Unit) (_ : U8) => Result.ok
      (core.result.Result.Err () : core.result.Result Unit Unit))
    (fun _ => true) := by
  intro h
  have bad := h.1 () () (255#u8) rfl
  have impossible := Result.ok_injective bad
  cases impossible

#print axioms unit_satisfier
#print axioms unit_violator
end AspisContracts.SdkAddressDerivation

namespace AspisX2
open Aeneas Aeneas.Std

/-- Exact canonical search recreates the same address with its successful bump.
The pair of seeds and program are independent inputs, not a selected plan. -/
def _root_.AspisContracts.SdkAddressDerivation.poolFindCreate : Prop :=
  AspisContracts.SdkAddressDerivation.findCreateRelation
    (fun (input : (Slice U8 × Slice U8) × solana_pubkey.Pubkey) =>
      solana_pubkey.Pubkey.find_program_address
        (Array.to_slice (Array.make 2#usize [input.1.1, input.1.2])) input.2)
    (fun input bump => solana_pubkey.Pubkey.create_program_address
      (Array.to_slice (Array.make 3#usize
        [input.1.1, input.1.2, Array.to_slice (Array.make 1#usize [bump])])) input.2)
    (fun e => match e with
      | solana_pubkey.PubkeyError.InvalidSeeds => true
      | _ => false)

#print axioms AspisContracts.SdkAddressDerivation.poolFindCreate
end AspisX2
