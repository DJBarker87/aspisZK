import AspisBorrowCopyFixtures1
import AspisBorrowCarriedRead1
import contracts.S2TrustedSdkBorrow_poolTryBorrowDataBytes

/-! Relative interface satisfier: actual opaque SDK successes are explicit source
preconditions, never fabricated. The adopted carried row reconstructs two entry
snapshots. Copy semantics are supplied models, not emitted CPI realizations.
This is not a deposit/transfer/withdrawal source execution. -/
noncomputable section
namespace AspisRefine.BorrowFix1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisContracts.RuntimeCpi_S2TrustedSdkBorrow

def laneImage (header : Array U8 88#usize) (counter : U8)
    (tail : Array U8 679#usize) : Slice U8 :=
  Slice.from (header.val ++ counter :: tail.val) (by
    have h := header.length_eq; have t := tail.length_eq
    simp only [List.length_append,List.length_cons] at *
    scalar_tac)

theorem lane_image_changes (header : Array U8 88#usize)
    (oldTail newTail : Array U8 679#usize) :
    laneImage header 0#u8 oldTail ≠ laneImage header 1#u8 newTail := by
  intro eq
  have lists := congrArg (fun s : Slice U8 => s.val) eq
  simp only [laneImage,Slice.from_val] at lists
  have head := (List.cons.inj (List.append_cancel_left lists)).1
  have values := congrArg (fun b : U8 => b.val) head
  simp only [UScalar.ofNatCore_val_eq] at values
  omega

theorem lane_image_width (header : Array U8 88#usize) (counter : U8)
    (tail : Array U8 679#usize) : (laneImage header counter tail).val.length = 768 := by
  simp only [laneImage,Slice.from_val]
  simp only [List.length_append,List.length_cons,header.length_eq,tail.length_eq]
  rfl

def singletonInfo (a : solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Array.to_slice (Array.make 1#usize [a])

theorem singleton_member (a : solana_account_info.AccountInfo) :
    Slice.index_usize (singletonInfo a) 0#usize = .ok a := by
  simp [singletonInfo,Slice.index_usize,Array.to_slice,Array.make]

private theorem singleton_selected (a b : solana_account_info.AccountInfo) (i : Usize)
    (h : Slice.index_usize (singletonInfo a) i = .ok b) : b = a := by
  have hb := Slice.index_usize_spec (singletonInfo a) i
  have inBounds : i.val < (singletonInfo a).val.length := by
    by_contra hn
    simp [Slice.index_usize,not_lt.mp hn] at h
  have values : (singletonInfo a).val = [a] := by
    simp [singletonInfo,Array.to_slice,Array.make]
  have hi : i.val = 0 := by simpa [values] using inBounds
  simp [singletonInfo,Slice.index_usize,Array.to_slice,Array.make,hi] at h
  exact h.symm

def dataCopy (base : account_write.AccountCopyV1) (bytes : Slice U8) : account_write.AccountCopyV1 :=
  {base with copied_data := ⟨bytes⟩}

/-- Given two successful source reads and the adopted carried-cell row, build
physical entry states, a threaded two-call list, and successful C1/C2/CO models.
The 0-to-1 lane images make the OLD pair of global snapshot rows impossible.
No EntryData, physical read equation, copied-state conclusion, or sequence
security theorem is assumed. Fresh occurrence handles/provenance remain explicit. -/
theorem changing_interface_satisfier
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (a0 a1 : solana_account_info.AccountInfo)
    (guard0 release0 guard1 release1)
    (header : Array U8 88#usize) (oldTail newTail : Array U8 679#usize)
    (borrow0 : solana_account_info.AccountInfo.try_borrow_data a0 = .ok (.Ok guard0,release0))
    (read0 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard0 = .ok (laneImage header 0#u8 oldTail))
    (borrow1 : solana_account_info.AccountInfo.try_borrow_data a1 = .ok (.Ok guard1,release1))
    (read1 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard1 = .ok (laneImage header 1#u8 newTail))
    (base : account_write.AccountCopyV1) (ix : solana_instruction.Instruction)
    (seeds : Slice (Slice (Slice U8))) :
    ∃ (s0 s1 : PhysicalAccountState) (r0 r1 : Execution21)
      (one : Nat → SignedCopyOneSemantics) (two : Nat → SignedCopyTwoSemantics)
      (owner : Nat → OwnerCopySemantics1),
      r0.pre = s0 ∧ r0.post = s1 ∧ r1.pre = s1 ∧
      ReachedCall [r0,r1] 0 ix (singletonInfo a0) r0 ∧
      ReachedCall [r0,r1] 1 ix (singletonInfo a1) r1 ∧
      SuccessiveCalls [r0,r1] ∧
      AspisContracts.EntryData cellBytes (singletonInfo a0) r0 ∧
      AspisContracts.EntryData cellBytes (singletonInfo a1) r1 ∧
      AspisContracts.EntryLamports (fun _ => base.copied_lamports) (singletonInfo a0) r0 ∧
      AspisContracts.EntryLamports (fun _ => base.copied_lamports) (singletonInfo a1) r1 ∧
      (∀ n root infos, (n = 0 ∧ root = r0 ∧ infos = singletonInfo a0) ∨
        (n = 1 ∧ root = r1 ∧ infos = singletonInfo a1) →
        copyOneStateAt one [r0,r1] n ix infos seeds 0#usize root ∧
        copyTwoDataAt two [r0,r1] n ix infos seeds 0#usize 0#usize root ∧
        ownerCopyStateAt owner [r0,r1] n ix infos seeds 0#usize 0#usize root) ∧
      (s0 a0.key).copied_data.deref ≠ (s1 a0.key).copied_data.deref ∧
      ¬ (AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
          (fun k => (s0 k).copied_data.deref) ∧
        AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
          (fun k => (s1 k).copied_data.deref)) := by
  let c0 := dataCopy base (laneImage header 0#u8 oldTail)
  let c1 := dataCopy base (laneImage header 1#u8 newTail)
  let v : Nat → account_write.AccountCopyV1 := fun n => if n = 0 then c0 else c1
  let r0 := fixtureCall ix (singletonInfo a0) (v 0) (v 1)
  let r1 := fixtureCall ix (singletonInfo a1) (v 1) (v 2)
  have changed : c0.copied_data.deref ≠ c1.copied_data.deref := by
    simpa [c0,c1,dataCopy,alloc.vec.Vec.deref,alloc.vec.Vec.val] using lane_image_changes header oldTail newTail
  refine ⟨fixtureState c0,fixtureState c1,r0,r1,fixtureOne v,fixtureTwo v,fixtureOwner v,
    rfl,rfl,rfl,?_,?_,?_,?_,?_,(fun _ _ _ => rfl),(fun _ _ _ => rfl),?_,changed,?_⟩
  · exact ⟨rfl,[],fixtureState (v 0),fixtureState (v 1),
      .atom (fixtureState (v 0)) (fixtureState (v 1)),rfl⟩
  · exact ⟨rfl,[],fixtureState (v 1),fixtureState (v 2),
      .atom (fixtureState (v 1)) (fixtureState (v 2)),rfl⟩
  · intro n a b ha hb
    cases n with
    | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at ha
              simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at hb
              subst a; subst b; rfl
    | succ n => cases n <;> simp at hb
  · intro i a member
    have eq := singleton_selected a0 a i member
    subst a
    simpa [r0,fixtureCall,Execution21.pre,fixtureState,v,c0,dataCopy,
      alloc.vec.Vec.deref,alloc.vec.Vec.val] using (carried a0 guard0 release0 _ borrow0 read0).symm
  · intro i a member
    have eq := singleton_selected a1 a i member
    subst a
    simpa [r1,fixtureCall,Execution21.pre,fixtureState,v,c1,dataCopy,
      alloc.vec.Vec.deref,alloc.vec.Vec.val] using (carried a1 guard1 release1 _ borrow1 read1).symm
  · intro n root infos cases
    rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact copy_satisfiers v ix (singletonInfo a0) seeds 0#usize 0#usize [r0,r1] 0
    · exact copy_satisfiers v ix (singletonInfo a1) seeds 0#usize 0#usize [r0,r1] 1
  · rintro ⟨old0,old1⟩
    exact changed ((old0 a0 guard0 release0 _ borrow0 read0).symm.trans
      (old1 a0 guard0 release0 _ borrow0 read0))

#print axioms lane_image_changes
#print axioms lane_image_width
#print axioms singleton_member
#print axioms singleton_selected
#print axioms changing_interface_satisfier
end AspisRefine.BorrowFix1
