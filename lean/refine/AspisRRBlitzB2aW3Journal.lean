import AspisRRBlitzB2aW2Final

/-! Ordered transport to the actual coupled run. No provider premise. -/
set_option autoImplicit false
namespace AspisRR.BlitzB2aW3
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealAssemble AspisRR.BlitzB2aW2
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}

/-- Unpatched reads occur in order, including duplicates. Replayed verifier
reads may add copies; hence sublist, rather than equality. -/
theorem raw_cjour_sublist
    (M : List (Entry Public Request Publication Q A Ctx × Option Nat)) :
    ∀ h cur, (pfTable M).Sublist (ctable (cjour emitC M h cur).1) := by
  induction M with
  | nil => intro h cur; exact List.nil_sublist _
  | cons x M ih =>
    intro h cur
    obtain ⟨e,k⟩ := x
    cases e with
    | read o q a =>
      cases k with
      | none => exact List.Sublist.cons_cons (q,a) (ih h (pushVer o q a cur))
      | some k => exact ih (addHit o h) cur
    | event ev =>
      rw [pfTable_cons_event]
      change (pfTable M).Sublist (ctable ((cpEv emitC ev h cur).1 ++ _))
      rw [ctable_append]
      exact (ih h (cpEv emitC ev h cur).2).trans (List.sublist_append_right _ _)

/-- Prefix execution is a literal prefix of full coupled execution, even when
this submission is suppressed because its verifier touched a patch. -/
theorem cjour_take_prefix
    (M : List (Entry Public Request Publication Q A Ctx × Option Nat)) (n : Nat)
    (h : List Nat) (cur : List (Q × A)) :
    (cjour emitC (M.take n) h cur).1.IsPrefix (cjour emitC M h cur).1 := by
  refine ⟨(cjour emitC (M.drop n) (cjour emitC (M.take n) h cur).2.1
    (cjour emitC (M.take n) h cur).2.2).1, ?_⟩
  have e := congrArg Prod.fst (cjour_append (emitC (Publication := Publication)) (M.take n) (M.drop n) h cur)
  simpa only [List.take_append_drop] using e.symm

/-- The extractor's `cTbl` is a prefix of the full raw coupled table. -/
theorem cTbl_prefix [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) (n : Nat) :
    (cTbl (simJournal RP E ctx C d) n).IsPrefix
      (ctable ((coupledOf RP E ctx C d).run E.verify d.oracle)) := by
  rw [coupled_log]
  obtain ⟨tail,ht⟩ := cjour_take_prefix (marked (simJournal RP E ctx C d)) n [] []
  refine ⟨ctable tail, ?_⟩
  rw [cTbl,← ctable_append,ht]

/-- Ordered transport, for every prefix and every campaign, to the actual
coupled run. Truncating the *KS campaign* still needs its submission budget. -/
theorem raw_prefix_coupled [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) (n : Nat) :
    (pfTable ((marked (simJournal RP E ctx C d)).take n)).Sublist
      (ctable ((coupledOf RP E ctx C d).run E.verify d.oracle)) :=
  (raw_cjour_sublist _ [] []).trans (cTbl_prefix RP E ctx C d n).sublist

end AspisRR.BlitzB2aW3
#check AspisRR.BlitzB2aW3.raw_cjour_sublist
#print axioms AspisRR.BlitzB2aW3.raw_cjour_sublist
#check AspisRR.BlitzB2aW3.cjour_take_prefix
#print axioms AspisRR.BlitzB2aW3.cjour_take_prefix
#check AspisRR.BlitzB2aW3.cTbl_prefix
#print axioms AspisRR.BlitzB2aW3.cTbl_prefix
#check AspisRR.BlitzB2aW3.raw_prefix_coupled
#print axioms AspisRR.BlitzB2aW3.raw_prefix_coupled
