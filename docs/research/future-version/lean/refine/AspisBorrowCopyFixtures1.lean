import contracts.RuntimeCpi_S2TrustedSdkBorrow_copyOneStateAt
import contracts.RuntimeCpi_S2TrustedSdkBorrow_copyTwoDataAt
import contracts.RuntimeCpi_S2TrustedSdkBorrow_ownerCopyStateAt
import contracts.EntryData
import contracts.EntryLamports

/-! Nonempty occurrence-interface fixtures. These construct read-back semantics,
not an implementation of the opaque emitted SDK, runtime, or Pool handlers.
The real changing-data joint source satisfier remains a separate obligation. -/
noncomputable section
namespace AspisRefine.BorrowFix1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisContracts.RuntimeCpi_S2TrustedSdkBorrow

/-- Uniform states allow any passed slice, including duplicate keys. -/
def fixtureState (v : account_write.AccountCopyV1) : PhysicalAccountState := fun _ => v

def fixtureCall (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (b a : account_write.AccountCopyV1) : Execution21 :=
  .call ix infos [] (fixtureState b) (fixtureState a) true
    (.atom (fixtureState b) (fixtureState a))

def fixtureOne (v : Nat → account_write.AccountCopyV1) : Nat → SignedCopyOneSemantics :=
  fun n _ _ _ _ => .ok (.Ok (v (n+1)))
def fixtureTwo (v : Nat → account_write.AccountCopyV1) : Nat → SignedCopyTwoSemantics :=
  fun n _ _ _ _ _ => .ok (.Ok (v (n+1),v (n+1)))
def fixtureOwner (v : Nat → account_write.AccountCopyV1) : Nat → OwnerCopySemantics1 :=
  fun n _ _ _ _ _ => .ok (.Ok ((v (n+1)).copied_owner,v (n+1)))

/-- All three successful copy contracts hold at an actual selected occurrence. -/
theorem copy_satisfiers (v : Nat → account_write.AccountCopyV1)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (first second : Usize)
    (calls : List Execution21) (n : Nat) :
    copyOneStateAt (fixtureOne v) calls n ix infos seeds first
      (fixtureCall ix infos (v n) (v (n+1))) ∧
    copyTwoDataAt (fixtureTwo v) calls n ix infos seeds first second
      (fixtureCall ix infos (v n) (v (n+1))) ∧
    ownerCopyStateAt (fixtureOwner v) calls n ix infos seeds first second
      (fixtureCall ix infos (v n) (v (n+1))) := by
  constructor
  · intro _ copy account result _
    have equal := core.result.Result.Ok.inj (Result.ok_injective result)
    cases equal
    rfl
  constructor
  · intro _ a b c d result _ _
    have equal := core.result.Result.Ok.inj (Result.ok_injective result)
    have ea := congrArg Prod.fst equal
    have eb := congrArg Prod.snd equal
    cases ea
    cases eb
    exact ⟨rfl,rfl⟩
  · intro _ owner copy account result _
    have equal := congrArg Prod.snd (core.result.Result.Ok.inj (Result.ok_injective result))
    cases equal
    rfl

/-- A wrong returned full copy violates C1 at a reached successful call. -/
theorem copy_one_violator
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (i : Usize)
    (a : solana_account_info.AccountInfo) (member : Slice.index_usize infos i = .ok a)
    (before good bad : account_write.AccountCopyV1) (different : good ≠ bad) :
    ¬ copyOneStateAt (fun _ _ _ _ _ => .ok (.Ok bad))
      [fixtureCall ix infos before good] 0 ix infos seeds i
      (fixtureCall ix infos before good) := by
  intro h
  have eq := h ⟨rfl,[],fixtureState before,fixtureState good,
    .atom (fixtureState before) (fixtureState good),rfl⟩ bad a rfl member
  exact different eq

/-- Wrong data violates C2, even though owner and lamports are unobserved. -/
theorem copy_two_violator
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (i : Usize)
    (a : solana_account_info.AccountInfo) (member : Slice.index_usize infos i = .ok a)
    (before good bad : account_write.AccountCopyV1)
    (different : bad.copied_data.deref ≠ good.copied_data.deref) :
    ¬ copyTwoDataAt (fun _ _ _ _ _ _ => .ok (.Ok (bad,bad)))
      [fixtureCall ix infos before good] 0 ix infos seeds i i
      (fixtureCall ix infos before good) := by
  intro h
  exact different (h ⟨rfl,[],fixtureState before,fixtureState good,
    .atom (fixtureState before) (fixtureState good),rfl⟩ bad bad a a rfl member member).1

/-- CO observes the full copy; the separately returned owner is not linked. -/
theorem owner_copy_violator
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (i : Usize)
    (a : solana_account_info.AccountInfo) (member : Slice.index_usize infos i = .ok a)
    (before good bad : account_write.AccountCopyV1) (different : good ≠ bad) :
    ¬ ownerCopyStateAt (fun _ _ _ _ _ _ => .ok (.Ok (bad.copied_owner,bad)))
      [fixtureCall ix infos before good] 0 ix infos seeds i i
      (fixtureCall ix infos before good) := by
  intro h
  have eq := h ⟨rfl,[],fixtureState before,fixtureState good,
    .atom (fixtureState before) (fixtureState good),rfl⟩ bad.copied_owner bad a rfl member
  exact different eq

def fixtureCalls (v : Nat → account_write.AccountCopyV1)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo) :=
  [fixtureCall ix infos (v 0) (v 1),fixtureCall ix infos (v 1) (v 2)]

/-- Two reached calls, threaded at the middle state, with entry reconstruction
and all three corrected copy contracts. Snapshot interpretations are explicitly
indexed by occurrence; no globally fixed cell is silently treated as a clock. -/
theorem two_occurrence_satisfier (v : Nat → account_write.AccountCopyV1)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (first second : Usize) :
    SuccessiveCalls (fixtureCalls v ix infos) ∧
    ∀ n, n < 2 →
      let root := fixtureCall ix infos (v n) (v (n+1))
      ReachedCall (fixtureCalls v ix infos) n ix infos root ∧
      AspisContracts.EntryData (fun _ => (v n).copied_data.deref) infos root ∧
      AspisContracts.EntryLamports (fun _ => (v n).copied_lamports) infos root ∧
      copyOneStateAt (fixtureOne v) (fixtureCalls v ix infos) n ix infos seeds first root ∧
      copyTwoDataAt (fixtureTwo v) (fixtureCalls v ix infos) n ix infos seeds first second root ∧
      ownerCopyStateAt (fixtureOwner v) (fixtureCalls v ix infos) n ix infos seeds first second root := by
  constructor
  · intro n a b ha hb
    cases n with
    | zero => simp [fixtureCalls] at ha hb; subst a; subst b; rfl
    | succ n => cases n <;> simp [fixtureCalls] at hb
  · intro n hn
    have reached : ReachedCall (fixtureCalls v ix infos) n ix infos
        (fixtureCall ix infos (v n) (v (n+1))) := by
      constructor
      · have : n = 0 ∨ n = 1 := by omega
        rcases this with rfl | rfl <;> rfl
      · exact ⟨[],fixtureState (v n),fixtureState (v (n+1)),
          .atom (fixtureState (v n)) (fixtureState (v (n+1))),rfl⟩
    exact ⟨reached,(fun _ _ _ => rfl),(fun _ _ _ => rfl),
      copy_satisfiers v ix infos seeds first second _ n⟩

#print axioms copy_satisfiers
#print axioms copy_one_violator
#print axioms copy_two_violator
#print axioms owner_copy_violator
#print axioms two_occurrence_satisfier
end AspisRefine.BorrowFix1
