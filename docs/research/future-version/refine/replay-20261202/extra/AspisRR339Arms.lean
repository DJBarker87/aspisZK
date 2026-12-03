import AspisRR339Event
import AspisRR196_195End

/-! Round 339 (L1), part 5: the seed/salt coupling for the prefix before each call's
sampler, with every origin in the prefix. For a complete background oracle `H`, a
call `m` and a bound `Q` on the prefix log length (on tapes with distinct seeds), over
the uniform seed and pre-sampled answers of call `m` with every other coordinate fixed:
the event "a derivation address of call `m` is in the prefix, or a leaf address of one
of call `m`'s salts is in the prefix" has mass at most `(Q + 262144 * Q) / 2^256`.
Generic in the node grammar; no layout of the payment statement enters. -/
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

/-- The prefix log before call `m`'s sampler, under the oracle whose answers at call
`m`'s derivation addresses are reverted to the background oracle. -/
def Wm (node : NodeAddress) {n k : Nat} (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (H : Bytes → State) (τ : Fin n → Round196.Coord) (m : Nat) :
    List (Bytes × State) :=
  preLog (Round196.sampleN (Round196.tapeOf τ)) (callCodeN node (Round196.tapeOf τ))
    Round155.tape Round155.tape D d (Round196.Hh H τ m) m C 0 Round168.Fixed.initial

theorem Wm_update (node : NodeAddress) {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (τ : Fin n → Round196.Coord) (m : Fin n) (c : Round196.Coord)
    (hg : Round196.GoodTape n (Round196.tapeOf τ))
    (hg' : Round196.GoodTape n (Round196.tapeOf (Function.update τ m c))) :
    Wm node C D d H (Function.update τ m c) m.val = Wm node C D d H τ m.val := by
  unfold Wm
  rw [Round196.Hh_update H τ m c hg hg']
  exact preLog_congr node (Round196.tapeOf τ) (Round196.tapeOf (Function.update τ m c))
    (Round196.Hh H τ m.val) (Round196.Hh H τ m.val) D d m.val
    (fun j hj => (Round196.tapeOf_update_ne τ m c j (by omega)).symm) C 0
    Round168.Fixed.initial rfl (Nat.zero_le _)
    (fun e he => (preLog_consistent _ _ _ _ D d _ m.val C 0 _ e he).symm)

theorem preLog_ktau (node : NodeAddress) {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (τ : Fin n → Round196.Coord) (m : Nat)
    (nohit : ∀ e ∈ Wm node C D d H τ m, ¬ Round196.inD τ m e.1) :
    preLog (Round196.sampleN (Round196.tapeOf τ)) (callCodeN node (Round196.tapeOf τ))
      Round155.tape Round155.tape D d (Round196.Ktau H τ) m C 0 Round168.Fixed.initial =
    Wm node C D d H τ m := by
  unfold Wm
  refine preLog_congr node (Round196.tapeOf τ) (Round196.tapeOf τ) (Round196.Hh H τ m)
    (Round196.Ktau H τ) D d m (fun _ _ => rfl) C 0 Round168.Fixed.initial rfl (Nat.zero_le _) ?_
  intro e he
  have cons := preLog_consistent (Round196.sampleN (Round196.tapeOf τ))
    (callCodeN node (Round196.tapeOf τ)) Round155.tape Round155.tape D d (Round196.Hh H τ m)
    m C 0 Round168.Fixed.initial e he
  have h : Round196.Hh H τ m e.1 = Round196.Ktau H τ e.1 := by
    unfold Round196.Hh; rw [if_neg (nohit e he)]
  rw [← h, cons]

/-- The test of the coupling for one call. -/
def GG (m : Nat) (W : List (Bytes × State)) (c : Round196.Coord) : ℚ :=
  if (∃ e ∈ W, ∃ i : Fin Round196.KK, e.1 = Round196.deriveN (fun _ => c.1) m i) ∨
      ∃ pos : Fin Round196.KK, Round196.LA (c.2 pos) ∈ W.map Prod.fst then 1 else 0

theorem GG_nonneg (m : Nat) (W : List (Bytes × State)) (c : Round196.Coord) : 0 ≤ GG m W c := by
  unfold GG; split <;> norm_num

theorem inner_bound (m : Nat) (W : List (Bytes × State)) (Q : Nat) (hW : W.length ≤ Q) :
    mean (fun c : Round196.Coord => GG m W c) ≤
      ((Q : ℚ) + (Round196.KK : ℚ) * Q) / (2 : ℚ)^256 := by
  have hadv : (W.map Prod.fst).length ≤ Q := by rw [List.length_map]; exact hW
  have two : ∀ (s : State) (w : Fin Round196.KK → State), GG m W (s, w) ≤
      (if ∃ q ∈ W.map Prod.fst, bytes s = Round196.seedSlice q then (1 : ℚ) else 0) +
      (if ∃ attempt q, q ∈ W.map Prod.fst ∧
          bytes (w attempt) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0) := by
    intro s w
    unfold GG
    by_cases hA : ∃ e ∈ W, ∃ i : Fin Round196.KK, e.1 = Round196.deriveN (fun _ => (s, w).1) m i
    · obtain ⟨e, mem, i, ei⟩ := hA
      have : ∃ q ∈ W.map Prod.fst, bytes s = Round196.seedSlice q := by
        refine ⟨e.1, List.mem_map_of_mem mem, ?_⟩
        rw [ei, Round196.deriveN_slice]
      rw [if_pos (Or.inl ⟨e, mem, i, ei⟩), if_pos this]
      split <;> norm_num
    · by_cases hB : ∃ pos : Fin Round196.KK, Round196.LA ((s, w).2 pos) ∈ W.map Prod.fst
      · obtain ⟨pos, hp⟩ := hB
        have : ∃ attempt q, q ∈ W.map Prod.fst ∧
            bytes (w attempt) = AspisRR.Round123.seedSuffix q :=
          ⟨pos, Round196.LA (w pos), hp, (Round196.LA_suffix _).symm⟩
        rw [if_pos (Or.inr ⟨pos, hp⟩), if_pos this]
        split <;> norm_num
      · rw [if_neg (by intro h; rcases h with h | h; exact hA h; exact hB h)]
        have a0 : (0 : ℚ) ≤ (if ∃ q ∈ W.map Prod.fst, bytes s = Round196.seedSlice q then (1 : ℚ)
            else 0) := by split <;> norm_num
        have b0 : (0 : ℚ) ≤ (if ∃ attempt q, q ∈ W.map Prod.fst ∧
            bytes (w attempt) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0) := by
          split <;> norm_num
        linarith
  calc mean (fun c : Round196.Coord => GG m W c)
      = mean (fun s : State => mean (fun w : Fin Round196.KK → State => GG m W (s, w))) :=
        mean_prod (fun (s : State) (w : Fin Round196.KK → State) => GG m W (s, w))
    _ ≤ mean (fun s : State => mean (fun w : Fin Round196.KK → State =>
          (if ∃ q ∈ W.map Prod.fst, bytes s = Round196.seedSlice q then (1 : ℚ) else 0) +
          (if ∃ attempt q, q ∈ W.map Prod.fst ∧
            bytes (w attempt) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0))) :=
        FS.mean_mono (fun s => FS.mean_mono (fun w => two s w))
    _ = mean (fun s : State =>
          (if ∃ q ∈ W.map Prod.fst, bytes s = Round196.seedSlice q then (1 : ℚ) else 0)) +
        mean (fun w : Fin Round196.KK → State =>
          (if ∃ attempt q, q ∈ W.map Prod.fst ∧
            bytes (w attempt) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0)) := by
        have e1 : ∀ s : State, mean (fun w : Fin Round196.KK → State =>
            (if ∃ q ∈ W.map Prod.fst, bytes s = Round196.seedSlice q then (1 : ℚ) else 0) +
            (if ∃ attempt q, q ∈ W.map Prod.fst ∧
              bytes (w attempt) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0)) =
            (if ∃ q ∈ W.map Prod.fst, bytes s = Round196.seedSlice q then (1 : ℚ) else 0) +
            mean (fun w : Fin Round196.KK → State =>
              (if ∃ attempt q, q ∈ W.map Prod.fst ∧
                bytes (w attempt) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0)) := by
          intro s
          rw [Round196.mean_add', mean_const]
        simp_rw [e1]
        rw [Round196.mean_add', mean_const]
    _ ≤ ((Q : ℚ) / (2 : ℚ)^256) + (Q : ℚ) * Round196.KK / (2 : ℚ)^256 := by
        apply add_le_add
        · refine le_trans (Round196.slice_guess _) ?_
          rw [List.length_map]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hW) (by positivity)
        · refine le_trans (AspisRR.Round123.campaign_seed_guess (a := Round196.KK) (W.map Prod.fst)) ?_
          exact div_le_div_of_nonneg_right (by
            have : ((W.map Prod.fst).length : ℚ) ≤ Q := by exact_mod_cast hadv
            have h0 : (0 : ℚ) ≤ Round196.KK := by positivity
            nlinarith) (by positivity)
    _ = ((Q : ℚ) + (Round196.KK : ℚ) * Q) / (2 : ℚ)^256 := by ring

#print axioms Wm_update
#print axioms preLog_ktau
#print axioms inner_bound
end AspisRR.Round339
end
