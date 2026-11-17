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

This is only the successful find/create consistency projection for the two
seeds used by Pool authority derivation. It does not assert existence of a
successful bump, canonical maximality, SHA-256 fidelity, or syscall refinement.
The adopted row is instantiated as a hypothesis, never as an axiom. -/
namespace AspisContracts.SdkAddressDerivation
open Aeneas Aeneas.Std

/-- Carrier-independent consistency, allowing explicit interpretations. -/
def findCreateRelation {S K B E : Type}
    (find : S → Result (K × B))
    (create : S → B → Result (core.result.Result K E)) : Prop :=
  ∀ s k b, find s = .ok (k,b) → create s b = .ok (.Ok k)

/-- A returning satisfier, rather than a vacuous always-failing finder. -/
theorem unit_satisfier : findCreateRelation
    (fun (_ : Unit) => Result.ok ((), 0#u8))
    (fun (_ : Unit) (_ : U8) => Result.ok
      (core.result.Result.Ok () : core.result.Result Unit Unit)) := by
  intro s k b h
  cases k
  rfl

/-- Round-2 Unit interpretation: find returns, create returns Err. -/
theorem unit_violator : ¬ findCreateRelation
    (fun (_ : Unit) => Result.ok ((), 0#u8))
    (fun (_ : Unit) (_ : U8) => Result.ok
      (core.result.Result.Err () : core.result.Result Unit Unit)) := by
  intro h
  have bad := h () () (0#u8) rfl
  have impossible := Result.ok_injective bad
  cases impossible

#print axioms unit_satisfier
#print axioms unit_violator
end AspisContracts.SdkAddressDerivation

namespace AspisX2
open Aeneas Aeneas.Std

/-- Successful canonical derivation recreates the same address with its bump.
The pair of seeds and program are independent inputs, not a selected plan. -/
def _root_.AspisContracts.SdkAddressDerivation.poolFindCreate : Prop :=
  AspisContracts.SdkAddressDerivation.findCreateRelation
    (fun (input : (Slice U8 × Slice U8) × solana_pubkey.Pubkey) =>
      solana_pubkey.Pubkey.find_program_address
        (Array.to_slice (Array.make 2#usize [input.1.1, input.1.2])) input.2)
    (fun input bump => solana_pubkey.Pubkey.create_program_address
      (Array.to_slice (Array.make 3#usize
        [input.1.1, input.1.2, Array.to_slice (Array.make 1#usize [bump])])) input.2)

#print axioms AspisContracts.SdkAddressDerivation.poolFindCreate
end AspisX2
