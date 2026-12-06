import AspisRR339Arms

/-! Round 339 (L1), part 6: the per-call coupling bound and its sum over the calls.
Generic in the node grammar. The only premise is a bound `Q` on the prefix log length
on tapes with distinct seeds, for every oracle. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round339
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round324 AspisRR.Round331 AspisRR.Round50
attribute [local instance] Classical.propDecidable

theorem arm_bound (node : NodeAddress) {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) (m : Fin n) (Q : Nat)
    (budget : ∀ (H' : Bytes → State) (τ : Fin n → Round196.Coord),
      Round196.GoodTape n (Round196.tapeOf τ) →
      (preLog (Round196.sampleN (Round196.tapeOf τ)) (callCodeN node (Round196.tapeOf τ))
        Round155.tape Round155.tape D d H' m.val C 0 Round168.Fixed.initial).length ≤ Q) :
    mean (fun τ : Fin n → Round196.Coord =>
      if Round196.GoodTape n (Round196.tapeOf τ) ∧ ∃ pos : Fin Round196.KK,
          Round196.LA ((τ m).2 pos) ∈
            (preLog (Round196.sampleN (Round196.tapeOf τ)) (callCodeN node (Round196.tapeOf τ))
              Round155.tape Round155.tape D d (Round196.Ktau H τ) m.val C 0
              Round168.Fixed.initial).map Prod.fst
        then (1 : ℚ) else 0) ≤
      ((Q : ℚ) + (Round196.KK : ℚ) * Q) / (2 : ℚ)^256 := by
  let V : (Fin n → Round196.Coord) → List (Bytes × State) := fun τ =>
    if Round196.GoodTape n (Round196.tapeOf (Round196.tauRef τ m)) then
      Wm node C D d H (Round196.tauRef τ m) m.val else []
  have inv : ∀ (τ : Fin n → Round196.Coord) (c : Round196.Coord),
      V (Function.update τ m c) = V τ := by
    intro τ c
    simp only [V, Round196.tauRef_update]
  have ref : ∀ τ : Fin n → Round196.Coord,
      (if Round196.GoodTape n (Round196.tapeOf τ) ∧ ∃ pos : Fin Round196.KK,
          Round196.LA ((τ m).2 pos) ∈
            (preLog (Round196.sampleN (Round196.tapeOf τ)) (callCodeN node (Round196.tapeOf τ))
              Round155.tape Round155.tape D d (Round196.Ktau H τ) m.val C 0
              Round168.Fixed.initial).map Prod.fst
        then (1 : ℚ) else 0) ≤ GG m.val (V τ) (τ m) := by
    intro τ
    by_cases hgd : Round196.GoodTape n (Round196.tapeOf τ)
    · have hgr := Round196.good_tauRef τ m hgd
      have eV : V τ = Wm node C D d H τ m.val := by
        show (if Round196.GoodTape n (Round196.tapeOf (Round196.tauRef τ m)) then
          Wm node C D d H (Round196.tauRef τ m) m.val else []) = _
        rw [if_pos hgr]
        exact Wm_update node C D d H τ m _ hgd hgr
      by_cases hev : ∃ pos : Fin Round196.KK,
          Round196.LA ((τ m).2 pos) ∈
            (preLog (Round196.sampleN (Round196.tapeOf τ)) (callCodeN node (Round196.tapeOf τ))
              Round155.tape Round155.tape D d (Round196.Ktau H τ) m.val C 0
              Round168.Fixed.initial).map Prod.fst
      · rw [if_pos ⟨hgd, hev⟩, eV]
        have hit : (∃ e ∈ Wm node C D d H τ m.val, ∃ i : Fin Round196.KK,
            e.1 = Round196.deriveN (fun _ => (τ m).1) m.val i) ∨
            ∃ pos : Fin Round196.KK, Round196.LA ((τ m).2 pos) ∈
              (Wm node C D d H τ m.val).map Prod.fst := by
          by_cases hA : ∃ e ∈ Wm node C D d H τ m.val, Round196.inD τ m.val e.1
          · obtain ⟨e, mem, i, ei⟩ := hA
            left
            refine ⟨e, mem, i, ?_⟩
            rw [ei]
            exact Round196.deriveN_congr _ _ m.val (Round196.tapeOf_apply τ m) i
          · right
            have nh : ∀ e ∈ Wm node C D d H τ m.val, ¬ Round196.inD τ m.val e.1 :=
              fun e he hin => hA ⟨e, he, hin⟩
            rw [← preLog_ktau node C D d H τ m.val nh]
            exact hev
        unfold GG
        rw [if_pos hit]
      · rw [if_neg (fun h => hev h.2)]
        exact GG_nonneg _ _ _
    · rw [if_neg (fun h => hgd h.1)]
      exact GG_nonneg _ _ _
  refine le_trans (FS.mean_mono ref) ?_
  rw [Round196.mean_split_coord (A := Round196.Coord) m V inv (fun W c => GG m.val W c)]
  have inner : ∀ τ : Fin n → Round196.Coord,
      mean (fun c : Round196.Coord => GG m.val (V τ) c) ≤
        ((Q : ℚ) + (Round196.KK : ℚ) * Q) / (2 : ℚ)^256 := by
    intro τ
    apply inner_bound m.val (V τ) Q
    show (if Round196.GoodTape n (Round196.tapeOf (Round196.tauRef τ m)) then
      Wm node C D d H (Round196.tauRef τ m) m.val else []).length ≤ Q
    split_ifs with hgr
    · exact budget (Round196.Hh H (Round196.tauRef τ m) m.val) (Round196.tauRef τ m) hgr
    · simp
  calc _ ≤ mean (fun _ : Fin n → Round196.Coord =>
        ((Q : ℚ) + (Round196.KK : ℚ) * Q) / (2 : ℚ)^256) := FS.mean_mono inner
    _ = _ := mean_const _

/-- Sum over the calls: on tapes with distinct seeds, a `PrestartLeafRead` of the actual
block list under the pre-sampled oracle has mass at most `n * (Q + 262144 Q) / 2^256`. -/
theorem prestart_background_bound (node : NodeAddress) {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) (Q : Nat)
    (budget : ∀ (H' : Bytes → State) (τ : Fin n → Round196.Coord),
      Round196.GoodTape n (Round196.tapeOf τ) → ∀ m : Fin n,
      (preLog (Round196.sampleN (Round196.tapeOf τ)) (callCodeN node (Round196.tapeOf τ))
        Round155.tape Round155.tape D d H' m.val C 0 Round168.Fixed.initial).length ≤ Q) :
    mean (fun τ : Fin n → Round196.Coord =>
      if Round196.GoodTape n (Round196.tapeOf τ) ∧ Round338.PrestartLeafRead node 262144
        (blocksAt (Round196.sampleN (Round196.tapeOf τ)) (callCodeN node (Round196.tapeOf τ))
          Round155.tape Round155.tape D d (Round196.Ktau H τ) C 0 Round168.Fixed.initial)
        then (1 : ℚ) else 0) ≤
      (n : ℚ) * (((Q : ℚ) + (Round196.KK : ℚ) * Q) / (2 : ℚ)^256) := by
  have sub : ∀ τ : Fin n → Round196.Coord,
      (if Round196.GoodTape n (Round196.tapeOf τ) ∧ Round338.PrestartLeafRead node 262144
        (blocksAt (Round196.sampleN (Round196.tapeOf τ)) (callCodeN node (Round196.tapeOf τ))
          Round155.tape Round155.tape D d (Round196.Ktau H τ) C 0 Round168.Fixed.initial)
        then (1 : ℚ) else 0) ≤
      ∑ m : Fin n, (if Round196.GoodTape n (Round196.tapeOf τ) ∧ ∃ pos : Fin Round196.KK,
          Round196.LA ((τ m).2 pos) ∈
            (preLog (Round196.sampleN (Round196.tapeOf τ)) (callCodeN node (Round196.tapeOf τ))
              Round155.tape Round155.tape D d (Round196.Ktau H τ) m.val C 0
              Round168.Fixed.initial).map Prod.fst
        then (1 : ℚ) else 0) := by
    intro τ
    by_cases hh : Round196.GoodTape n (Round196.tapeOf τ) ∧ Round338.PrestartLeafRead node 262144
        (blocksAt (Round196.sampleN (Round196.tapeOf τ)) (callCodeN node (Round196.tapeOf τ))
          Round155.tape Round155.tape D d (Round196.Ktau H τ) C 0 Round168.Fixed.initial)
    · obtain ⟨hgd, ev⟩ := hh
      obtain ⟨m, pos, mem⟩ := prestart_reduce node τ hgd C D d H ev
      rw [if_pos ⟨hgd, ev⟩]
      have one := Finset.single_le_sum (f := fun m' : Fin n =>
        (if Round196.GoodTape n (Round196.tapeOf τ) ∧ ∃ pos : Fin Round196.KK,
          Round196.LA ((τ m').2 pos) ∈
            (preLog (Round196.sampleN (Round196.tapeOf τ)) (callCodeN node (Round196.tapeOf τ))
              Round155.tape Round155.tape D d (Round196.Ktau H τ) m'.val C 0
              Round168.Fixed.initial).map Prod.fst
        then (1 : ℚ) else 0))
        (fun _ _ => by split <;> norm_num) (Finset.mem_univ m)
      try simp only [] at one
      rw [if_pos ⟨hgd, pos, mem⟩] at one
      exact one
    · rw [if_neg hh]
      exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
  have msum : mean (fun τ : Fin n → Round196.Coord => ∑ m : Fin n,
      (if Round196.GoodTape n (Round196.tapeOf τ) ∧ ∃ pos : Fin Round196.KK,
          Round196.LA ((τ m).2 pos) ∈
            (preLog (Round196.sampleN (Round196.tapeOf τ)) (callCodeN node (Round196.tapeOf τ))
              Round155.tape Round155.tape D d (Round196.Ktau H τ) m.val C 0
              Round168.Fixed.initial).map Prod.fst
        then (1 : ℚ) else 0)) =
      ∑ m : Fin n, mean (fun τ : Fin n → Round196.Coord =>
        (if Round196.GoodTape n (Round196.tapeOf τ) ∧ ∃ pos : Fin Round196.KK,
          Round196.LA ((τ m).2 pos) ∈
            (preLog (Round196.sampleN (Round196.tapeOf τ)) (callCodeN node (Round196.tapeOf τ))
              Round155.tape Round155.tape D d (Round196.Ktau H τ) m.val C 0
              Round168.Fixed.initial).map Prod.fst
        then (1 : ℚ) else 0)) := by
    simp only [mean, Finset.sum_div]
    rw [Finset.sum_comm]
  calc _ ≤ _ := FS.mean_mono sub
    _ = _ := msum
    _ ≤ ∑ m : Fin n, ((Q : ℚ) + (Round196.KK : ℚ) * Q) / (2 : ℚ)^256 :=
        Finset.sum_le_sum (fun m _ => arm_bound node C D d H m Q (fun H' τ hg => budget H' τ hg m))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

#print axioms arm_bound
#print axioms prestart_background_bound
end AspisRR.Round339
end
