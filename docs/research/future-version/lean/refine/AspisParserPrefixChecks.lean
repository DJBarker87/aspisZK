import AspisParserPrefixChain
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft

def wireFrame (bytes : Slice U8) (row : U8) : Slice U8 :=
  byteSlice bytes (semanticDst row.val) (5+(rowShape row.val).2)

def wireRowCheck (bytes : Slice U8) (row : U8) : Prop :=
  (modelBytes (wireFrame bytes row)).take 5 =
      (⟨(rowShape row.val).1%256,Nat.mod_lt _ (by decide)⟩ :: le32 (rowShape row.val).2) ∧
  (14 ≤ row.val → r1_wire.validate_record_fields row
    (byteSlice (wireFrame bytes row) 5 (rowShape row.val).2) = .ok (.Ok ()))

def wireFrames (bytes : Slice U8) : Nat → U8 → List (Slice U8)
  | 0, _ => []
  | fuel+1,row => wireFrame bytes row :: wireFrames bytes fuel (U8.wrapping_add row 1#u8)

def wireChecks (bytes : Slice U8) : Nat → U8 → Prop
  | 0, _ => True
  | fuel+1,row => wireRowCheck bytes row ∧ wireChecks bytes fuel (U8.wrapping_add row 1#u8)

theorem prefix_eq_iff (p q : r1_wire.Prefix) :
    p = q ↔ p.c1_root = q.c1_root ∧ p.records.val = q.records.val := by
  constructor
  · intro h; subst q; exact ⟨rfl,rfl⟩
  · cases p with | mk a b =>
      cases q with | mk c d =>
        rintro ⟨rfl,h⟩
        have hb : b = d := by apply Aeneas.Std.Array.ext; exact h
        subst d
        rfl

/-- The source chain at its derived logical offsets. All successful record
values, root bytes, row checks and the terminal offset are accounted for. -/
theorem prefixChain_result (bytes : Slice U8) (root : Array U8 32#usize)
    (parsed : r1_wire.Prefix) (fuel : Nat) (row : U8) (offset : Usize)
    (acc : List (Slice U8)) (hacc : acc.length+fuel=27)
    (hrow : row.val+fuel=27) (hl : bytes.val.length=13831)
    (hoff : offset.val=semanticDst row.val) :
    prefixChain bytes root fuel row offset acc = .ok (.Ok parsed) ↔
      parsed.c1_root=root ∧ parsed.records.val=acc++wireFrames bytes fuel row ∧
      wireChecks bytes fuel row := by
  induction fuel generalizing row offset acc with
  | zero =>
    have hr : row.val=27 := by omega
    have heq : offset=Slice.len bytes := by
      apply UScalar.val_eq_imp
      simpa [hoff,hr,semanticDst,hl]
    have ha : acc.length=27 := by omega
    simp [prefixChain,heq,ha,prefix_eq_iff,wireFrames,wireChecks,eq_comm]
  | succ fuel ih =>
    have hr : row.val<27 := by omega
    obtain ⟨hs,hd,hse,hde,h32⟩ := semantic_offsets_step row.val hr
    obtain ⟨next,hn,hparse⟩ := parse_record_at_result bytes row offset hr (by omega) (by omega)
    have hstep : (U8.wrapping_add row 1#u8).val=row.val+1 := by
      rw [U8.wrapping_add_val_eq]
      apply Nat.mod_eq_of_lt
      have hh : 27 < UScalar.size UScalarTy.U8 := UScalar.hSize 27#u8
      simp only [show (1#u8).val=1 by rfl]
      omega
    have hnext : next.val=semanticDst (U8.wrapping_add row 1#u8).val := by rw [hstep,hd]; omega
    have hrecord : byteSlice bytes offset.val (5+(rowShape row.val).2)=wireFrame bytes row := by rw [hoff]; rfl
    rw [prefixChain,bind_eq_ok_iff]
    constructor
    · rintro ⟨r,hrun,hk⟩
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hk
      | Ok p =>
        rcases p with ⟨framed,off⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at hk
        obtain ⟨hf,ho,hh,hv⟩ := (hparse framed off).mp hrun
        rw [hrecord] at hf
        subst framed
        subst off
        obtain ⟨hp,hrs,hchecks⟩ := (ih _ _ _ (by simp; omega) (by omega) hnext).mp hk
        refine ⟨hp,?_,⟨⟨hh,hv⟩,hchecks⟩⟩
        simpa [wireFrames,List.append_assoc] using hrs
    · rintro ⟨hp,hrs,hchecks⟩
      obtain ⟨⟨hh,hv⟩,htail⟩ := hchecks
      have hrun := (hparse (wireFrame bytes row) next).mpr ⟨hrecord.symm,rfl,hh,hv⟩
      refine ⟨.Ok (wireFrame bytes row,next),hrun,?_⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      apply (ih _ _ _ (by simp; omega) (by omega) hnext).mpr
      refine ⟨hp,?_,htail⟩
      simpa [wireFrames,List.append_assoc] using hrs

#print axioms prefix_eq_iff
#print axioms prefixChain_result
end AspisRefine.Parser
