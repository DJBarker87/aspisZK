import AspisRR206Leaf

/-! Round 206, item 4: the stage failure at each stage `j < n` and the non-fresh chain bound,
with the alias term `ALterm` as the one open premise.

* `ALterm`: the mass over the independent tree cells of "an address occurs twice in the tree log"
  (round 205's `ALe`), the third summand of `sfail_le_events`.
* `sfail_le_terms`: `SFail` is at most `NHterm + LFterm + ALterm`.
* `stage_bound`: for good tape and injective salts, with the budget premise `Q` and a bound
  `epsAL` on the `ALterm` average, the `SFail` average at stage `m` is at most
  `(Q + Q 262142)/2^256 + Q 262143/2^256` (`nhe_mass`) `+ (Q + Q 262142)/2^256 + 2 Q/2^256`
  (`lf_mass`) `+ epsAL`.
* `stage_lazy_bound`: round 205's `stage_lift` applied with that bound for every background oracle.
* `nonfresh_chain_mass`: the average of the non-fresh chain of round 203's `staged_fb_le_split`
  is at most the sum over the stages of the stage bounds (round 204's `union_stage` and the
  stage bound at every `j < n`).
The premise `hAL` (the mass of `ALterm`) is NOT discharged here. No restriction on what the
adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round206
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199
open AspisRR.Round201 AspisRR.Round202 AspisRR.Round204 AspisRR.Round205
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

theorem mean_finset_sum {X ι : Type} [Fintype X] [Nonempty X] (s : Finset ι) (f : ι → X → ℚ) :
    mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mean_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [mean_add', ih]

section Stage
variable {n : Nat} (C : CampN n) (τ : Fin n → Coord) (H : Bytes → State) (m : Fin n)

/-- The alias term of the stage failure at stage `m`. -/
def ALterm (labels : Fin (Bc n) → State) : ℚ :=
  mean (fun s : PartialTree.Samples
      (addrY (tapeOf τ) (eval (Kst τ labels H) (PRE C (tapeOf τ) m.val)).2.1
        (eval (Kst τ labels H) (PRE C (tapeOf τ) m.val)).2.2) (stagedTau τ labels) TT =>
    if ALe (addrY (tapeOf τ) (eval (Kst τ labels H) (PRE C (tapeOf τ) m.val)).2.1
        (eval (Kst τ labels H) (PRE C (tapeOf τ) m.val)).2.2) (stagedTau τ labels) s
      then (1 : ℚ) else 0)

theorem sfail_le_terms (labels : Fin (Bc n) → State) :
    SFail C τ labels H m.val ≤
      NHterm C τ H m labels + LFterm C τ H m labels + ALterm C τ H m labels := by
  rw [NHterm_eq]
  exact sfail_le_events C τ labels H m.val

theorem stage_bound (D : LiteralByteProtocol.Decoder) (Q : Nat)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State), (viewN t H' C m.val).1.length ≤ Q)
    (epsAL : ℚ)
    (hAL : mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State => ALterm C τ H m labels) else 0) ≤ epsAL) :
    mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State => SFail C τ labels H m.val) else 0) ≤
      (((Q : ℚ) + (Q : ℚ) * 262142) / (2 : ℚ)^256 + (Q : ℚ) * 262143 / (2 : ℚ)^256) +
      (((Q : ℚ) + (Q : ℚ) * 262142) / (2 : ℚ)^256 + (Q : ℚ) * 2 / (2 : ℚ)^256) + epsAL := by
  have pt : ∀ τ : Fin n → Coord,
      (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State => SFail C τ labels H m.val) else 0) ≤
      (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State => NHterm C τ H m labels) else 0) +
      (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State => LFterm C τ H m labels) else 0) +
      (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State => ALterm C τ H m labels) else 0) := by
    intro τ
    by_cases gi : GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2
    · simp only [if_pos gi]
      rw [← mean_add', ← mean_add']
      exact FS.mean_mono (fun labels => sfail_le_terms C τ H m labels)
    · simp only [if_neg gi]
      norm_num
  refine le_trans (FS.mean_mono pt) ?_
  rw [mean_add', mean_add']
  exact add_le_add (add_le_add (nhe_mass C H m D Q budget) (lf_mass C H m D Q budget)) hAL

end Stage

/-- The lazy stage failure at stage `j < n`, averaged: the bound of `stage_bound`, through
round 205's `stage_lift`. -/
theorem stage_lazy_bound {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder) (Q : Nat)
    (m : Fin n)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State), (viewN t H' C m.val).1.length ≤ Q)
    (epsAL : ℚ)
    (hAL : ∀ H : Bytes → State, mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State => ALterm C τ H m labels) else 0) ≤ epsAL) :
    mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State =>
          lazyH TT (stagedTau τ labels) 0 (midY (tapeOf τ)) (addrY (tapeOf τ)) updY m.val
            (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)
            (nfL TT (stagedTau τ labels) (midY (tapeOf τ)) (addrY (tapeOf τ)))) else 0) ≤
      (((Q : ℚ) + (Q : ℚ) * 262142) / (2 : ℚ)^256 + (Q : ℚ) * 262143 / (2 : ℚ)^256) +
      (((Q : ℚ) + (Q : ℚ) * 262142) / (2 : ℚ)^256 + (Q : ℚ) * 2 / (2 : ℚ)^256) + epsAL :=
  stage_lift C m.val _ (fun H => stage_bound C H m D Q budget epsAL (hAL H))

/-- The non-fresh chain of round 203's `staged_fb_le_split`, averaged over the tape-and-salt
coordinates and the labels: at most the sum over the `n` stages of the stage bounds. -/
theorem nonfresh_chain_mass {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (Qv : Nat → Nat)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Qv m)
    (epsAL : Nat → ℚ)
    (hAL : ∀ (m : Fin n) (H : Bytes → State), mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State => ALterm C τ H m labels) else 0) ≤ epsAL m.val) :
    mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State =>
          lazyH TT (stagedTau τ labels) 1 (midY (tapeOf τ)) (addrY (tapeOf τ)) updY n
            (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)
            (fun _ _ => 0)) else 0) ≤
      ∑ j ∈ Finset.range n,
        ((((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 262143 / (2 : ℚ)^256) +
        (((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 2 / (2 : ℚ)^256) +
          epsAL j) := by
  have pt : ∀ τ : Fin n → Coord,
      (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State =>
          lazyH TT (stagedTau τ labels) 1 (midY (tapeOf τ)) (addrY (tapeOf τ)) updY n
            (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)
            (fun _ _ => 0)) else 0) ≤
      ∑ j ∈ Finset.range n,
        (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
          mean (fun labels : Fin (Bc n) → State =>
            lazyH TT (stagedTau τ labels) 0 (midY (tapeOf τ)) (addrY (tapeOf τ)) updY j
              (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)
              (nfL TT (stagedTau τ labels) (midY (tapeOf τ)) (addrY (tapeOf τ)))) else 0) := by
    intro τ
    by_cases gi : GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2
    · simp only [if_pos gi]
      rw [← mean_finset_sum]
      exact FS.mean_mono (fun labels =>
        union_stage TT (stagedTau τ labels) (midY (tapeOf τ)) (addrY (tapeOf τ)) updY n
          (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels))
    · simp only [if_neg gi]
      simp
  refine le_trans (FS.mean_mono pt) ?_
  rw [mean_finset_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hjn : j < n := Finset.mem_range.mp hj
  exact stage_lazy_bound C D (Qv j) ⟨j, hjn⟩ (fun H' t => budget H' t j hjn) (epsAL j)
    (fun H => hAL ⟨j, hjn⟩ H)

#print axioms mean_finset_sum
#print axioms sfail_le_terms
#print axioms stage_bound
#print axioms stage_lazy_bound
#print axioms nonfresh_chain_mass
end AspisRR.Round206
end
