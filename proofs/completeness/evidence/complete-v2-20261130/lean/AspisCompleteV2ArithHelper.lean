import R0P.LaneMap
import R0P.LogUpChain
import R0P.SemAssembly
import LateRows

/-! COMPLETENESS row 12, part 6 (30 November 2026): the three honest-trace facts of
`AspisCompleteV2ArithTerminal.originalTotal_zero`, proved structurally from named properties of
the honest trace. Status: target not yet established.

WHERE THE HONEST TRACE IS. No Lean definition maps a witness `(x, w)` to an `R0P.Trace`. The
compiler is emitted (Aeneas) and `I1.i1_target` gives canonical 16x1024 banks from a successful
compile, with no residual or copy equality (I3 RESULT.md, chain step 1); the privacy lane's
`PTOP.LateRows` models the hiding/padding columns. So the honest trace `t` is a parameter here,
read at the run's `lam`, `chi` (its column 26 is built after them), and the properties below are
its named attachments.

Paper source: evidence/pv-i3-20261118/RESULT.md (branch commit 717c8f80e3f), "Inactive/padding
rows" paragraph and chain steps 2, 3, 5, 6. Lemma-to-step map:
* (a) `inactive_H1_zero`: step 5 "H padding is supported where A=0 and has sum 0" with step 3
  "baseline H=0 on inactive rows". Realised with the LateRows balancing map
  (`PTOP.LateRows.balanced`, `inactive_balanced`), reindexed from Boolean rows to source rows.
* (b) `active_H1_zero`, `total_H1_zero`: step 2 "I2's 136 gated tuple equalities imply sum H=0
  off poles; helper definition implies active CopyCleared=0". Realised as the converse of the
  soundness lemmas `R0P.logupL1` / `logupL2`: per active row the helper is the reciprocal row sum
  (`logupL1`), every link endpoint is on an active row (`copyLinks_endpoints_active`), and
  per-link equality (`CopyLinkBalance`) cancels producer against consumer.
* (c) `lanes_zero`: step 3 "zero active composition" and the class table. Realised by
  `R0P.lanes_zero_iff_holds` from `ProductionHolds` (seven residual families plus the copy family).
Named compiler properties left open (exact propositions in the statements): `hbase`, `hpad`
(column 26 = baseline + LateRows padding), `hzero` (row 0 is copy-inactive), `hbal`
(`CopyLinkBalance`, the I2 registry pairing), `hprod` (`ProductionHolds` at the run's challenges),
and the off-pole condition `chi ≠ 0`, `chi ∉ poleSet t lam` (the refusal event, row 15). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.CompleteV2.Arith
open R0P R0P.Sumcheck
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K]

/-- The zero Boolean row. -/
abbrev zeroRow : Fin 10 → Bool := fun _ => false

/-- Boolean coordinates of the copy-inactive rows other than row zero (LateRows' `inactive`). -/
def inactiveB : Finset (Fin 10 → Bool) :=
  Finset.univ.filter (fun b => ¬ CopyActiveRow (rowOf b) ∧ b ≠ zeroRow)

theorem sum_inactive_rows (f : Fin 1024 → K) :
    (∑ r ∈ copyInactiveRows, f r) =
      ∑ b ∈ Finset.univ.filter (fun b : Fin 10 → Bool => ¬ CopyActiveRow (rowOf b)), f (rowOf b) := by
  rw [copyInactiveRows, Finset.sum_filter, Finset.sum_filter]
  exact (Fintype.sum_bijective rowOf rowOf_bijective _ _ (fun _ => rfl)).symm

/-- (a) The inactive helper sum vanishes when column 26 is a baseline that is zero on inactive
rows plus the LateRows balanced padding of any mask column `C`. -/
theorem inactive_H1_zero (t : Trace K) (base : Fin 1024 → K) (C : PTOP.EarlyRows.Column K 10)
    (hpad : ∀ r, t 26 r = base r + PTOP.LateRows.balanced inactiveB C (rowBits r))
    (hbase : ∀ r ∈ copyInactiveRows, base r = 0)
    (hzero : ¬ CopyActiveRow (rowOf zeroRow)) :
    bsumB 10 (fun b =>
      (1 - copyActiveLiteral (copySelectors (rowSel (rowOf b)))) * t 26 (rowOf b)) = 0 := by
  rw [lane_inactive_sum]
  have hsplit : (∑ r ∈ copyInactiveRows, t 26 r) =
      (∑ r ∈ copyInactiveRows, base r) +
        ∑ r ∈ copyInactiveRows, PTOP.LateRows.balanced inactiveB C (rowBits r) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun r _ => hpad r)
  rw [hsplit, Finset.sum_eq_zero hbase, zero_add, sum_inactive_rows]
  simp only [rowBits_rowOf]
  have hset : Finset.univ.filter (fun b : Fin 10 → Bool => ¬ CopyActiveRow (rowOf b)) =
      insert zeroRow inactiveB := by
    ext b
    simp only [inactiveB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hb : b = zeroRow
    · subst hb; simp [hzero]
    · simp [hb]
  have hnot : zeroRow ∉ inactiveB := by simp [inactiveB]
  rw [hset, Finset.sum_insert hnot]
  have h := PTOP.LateRows.inactive_balanced inactiveB hnot C
  simpa only [PTOP.LateRows.inactiveL, LinearMap.coe_mk, AddHom.coe_mk] using h

/-- Regroup a list sum by a key covering a finite set (copy of the private
`R0P.logup2_sum_fibers`). -/
theorem sum_fibers {α β : Type} [DecidableEq β] (xs : List α)
    (key : α → β) (f : α → K) (s : Finset β) (hkey : ∀ a ∈ xs, key a ∈ s) :
    (∑ b ∈ s, ((xs.filter (fun a => key a = b)).map f).sum) = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      have ha : key a ∈ s := hkey a List.mem_cons_self
      have hxs : ∀ x ∈ xs, key x ∈ s := fun x hx => hkey x (List.mem_cons_of_mem a hx)
      have hterm (b : β) :
          (((a :: xs).filter (fun x => key x = b)).map f).sum =
            (if key a = b then f a else 0) + ((xs.filter (fun x => key x = b)).map f).sum := by
        by_cases h : key a = b <;> simp [h]
      have hone : (∑ b ∈ s, if key a = b then f a else 0) = f a := by
        rw [Finset.sum_eq_single (key a)]
        · exact if_pos rfl
        · intro b _ hba
          exact if_neg (Ne.symm hba)
        · intro hnot
          exact False.elim (hnot ha)
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, hone, ih hxs]
      rfl

theorem foldr_sum {α : Type} (xs : List α) (f : α → K) :
    xs.foldr (fun a acc => acc + f a) 0 = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]
      exact add_comm _ _

/-- (b), active part: off poles, with the copy equations and per-link balance, the helper sums
to zero over the active rows. Converse of `logupL2`. -/
theorem active_H1_zero (pub : Public K) (t : Trace K) (lam chi : K)
    (hchi : chi ≠ 0) (hpole : chi ∉ poleSet t lam)
    (hcopy : CHolds copyFamily pub lam chi t) (hbal : CopyLinkBalance pub t) :
    (∑ b ∈ Finset.univ.filter CopyActiveRow, t 26 b) = 0 := by
  let active : Finset (Fin 1024) := Finset.univ.filter CopyActiveRow
  have hrows := logupL1 pub t lam chi hchi hpole hcopy
  have hp : ∀ l ∈ enabledLinks pub, l.producer.row ∈ active := by
    intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (copyLinks_endpoints_active l (List.mem_filter.mp hl).1).1⟩
  have hc : ∀ l ∈ enabledLinks pub, l.consumer.row ∈ active := by
    intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (copyLinks_endpoints_active l (List.mem_filter.mp hl).1).2⟩
  have hsum : (∑ b ∈ active, t 26 b) =
      (∑ b ∈ active, (((enabledLinks pub).filter (fun l => l.producer.row = b)).map
        (fun l => 1 / (chi - prodVal t lam l))).sum) -
      (∑ b ∈ active, (((enabledLinks pub).filter (fun l => l.consumer.row = b)).map
        (fun l => 1 / (chi - consVal t lam l))).sum) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    rw [hrows b (Finset.mem_filter.mp hb).2, foldr_sum, foldr_sum]
  rw [sum_fibers (enabledLinks pub) (fun l : CopyLink => l.producer.row)
      (fun l => 1 / (chi - prodVal t lam l)) active hp,
    sum_fibers (enabledLinks pub) (fun l : CopyLink => l.consumer.row)
      (fun l => 1 / (chi - consVal t lam l)) active hc] at hsum
  have heq : (enabledLinks pub).map (fun l => 1 / (chi - prodVal t lam l)) =
      (enabledLinks pub).map (fun l => 1 / (chi - consVal t lam l)) := by
    apply List.map_congr_left
    intro l hl
    have hm := List.mem_filter.mp hl
    have hw : copyLinkWeight (K := K) l pub.nextPairIndex pub.variant ≠ 0 := by
      have h2 := hm.2
      simp only [copyLinkEnabled, decide_eq_true_eq] at h2
      exact h2
    simp only [prodVal, consVal, hbal l hm.1 hw]
  change (∑ b ∈ active, t 26 b) = 0
  rw [hsum, heq, sub_self]

/-- (b) The helper column sums to zero over all 1024 rows. -/
theorem total_H1_zero (pub : Public K) (t : Trace K) (lam chi : K)
    (hchi : chi ≠ 0) (hpole : chi ∉ poleSet t lam)
    (hcopy : CHolds copyFamily pub lam chi t) (hbal : CopyLinkBalance pub t)
    (hinactive : bsumB 10 (fun b =>
      (1 - copyActiveLiteral (copySelectors (rowSel (rowOf b)))) * t 26 (rowOf b)) = 0) :
    bsumB 10 (fun b => t 26 (rowOf b)) = 0 := by
  rw [lane_inactive_sum] at hinactive
  rw [lane_h1_sum]
  have hsplit : (∑ b ∈ Finset.univ.filter CopyActiveRow, t 26 b) +
      (∑ b ∈ copyInactiveRows, t 26 b) = ∑ b : Fin 1024, t 26 b := by
    simp only [copyInactiveRows, Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : CopyActiveRow b <;> simp [h]
  rw [← hsplit, active_H1_zero pub t lam chi hchi hpole hcopy hbal, hinactive, add_zero]

/-- (c) Every production lane vanishes at every Boolean row, from the production families at
the run's challenges (`lanes_zero_iff_holds`, right to left). -/
theorem lanes_zero (F : Subfield K) (B : PackBasis F) (pub : Public K) (lam chi : K)
    (t : Trace K) (hA : BaseTyped F t) (hpub : PublicBase F pub)
    (hprod : ProductionHolds pub lam chi t) :
    ∀ (b : Fin 10 → Bool) (i : Fin 29), laneOf t pub lam chi B i b = 0 := by
  intro b i
  exact (lanes_zero_iff_holds F B pub lam chi t hA hpub).mpr hprod i b

#print axioms sum_inactive_rows
#print axioms inactive_H1_zero
#print axioms active_H1_zero
#print axioms total_H1_zero
#print axioms lanes_zero
end AspisRefine.CompleteV2.Arith
end
