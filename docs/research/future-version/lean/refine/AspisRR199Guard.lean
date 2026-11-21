import AspisRR199Touch

/-! Round 199, item 3 (salt and seed part): freshness of the coordinate of call `m` (its seed
and its `262144` salts, the guard inputs that are sampled oracle answers) and of its hidden
label block against the view before call `m`, the analogue of round 198's `fresh_labels`.

`Hit C tau H m lb` is the event that some entry of the view before call `m` (every origin)
has as its input a derivation address or a hidden-leaf address of call `m`.

* `view_ref_coord`: if the view has no such entry, it equals the reference view `Wst`,
  which depends neither on the coordinate `tau m` nor on the label block `lb m`.
* `fresh_coord`: for every `G >= 0`, the mean over the tape-and-salts coordinates of
  `G (view) (tau m)`, restricted to distinct seeds, injective salts and `not Hit`, is at most
  the mean of the mean over a fresh uniform coordinate `c` of `G (Wst) c`.
* `fresh_coord_labels`: the same jointly for the coordinate and the label block.
* `hit_to_ref`, `hit_mass`: `Hit` has the mass bound of `touch_mass`,
  `(Q + 262142 Q) / 2^256`, so the freshness events are charged by the same term.
The child values of the honest tree (the other half of the guard list) are NOT treated here:
they are background-oracle answers at tree-node addresses, not pre-sampled by the two-stage
law of round 198. No restriction on what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round199
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round196 AspisRR.Round198
attribute [local instance] Classical.propDecidable

section Guard
variable {n : Nat}

/-- Some entry of the view before call `m`, of any origin, is a derivation address or a
hidden-leaf address of call `m`. -/
def Hit (C : CampN n) (τ : Fin n → Coord) (H : Bytes → State) (m : Fin n)
    (lb : Fin n → Fin 262142 → State) : Prop :=
  ∃ e ∈ (viewN (tapeOf τ) (Kl τ H lb) C m.val).1, Dm τ m e.1 ∨ Hm τ m e.1

theorem touch_hit (C : CampN n) (τ : Fin n → Coord) (H : Bytes → State) (m : Fin n)
    (lb : Fin n → Fin 262142 → State) (t : TouchLab C τ H m lb) : Hit C τ H m lb := by
  obtain ⟨e, he, p, hp, ep⟩ := t
  exact ⟨e, he, Or.inr ⟨p, hp, ep⟩⟩

theorem Wst_update_lb (C : CampN n) (H : Bytes → State) (m : Fin n) (τ : Fin n → Coord)
    (lb : Fin n → Fin 262142 → State) (b : Fin 262142 → State) :
    Wst C H m τ (Function.update lb m b) = Wst C H m τ lb := by
  unfold Wst
  rw [Function.update_idem]

/-- Without a hit, the view before call `m` is the reference view. -/
theorem view_ref_coord (C : CampN n) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (m : Fin n) (τ : Fin n → Coord) (hg : GoodTape n (tapeOf τ))
    (inj : Function.Injective (tauEquiv n τ).2) (lb : Fin n → Fin 262142 → State)
    (nh : ¬ Hit C τ H m lb) :
    viewN (tapeOf τ) (Kl τ H lb) C m.val = Wst C H m τ lb := by
  have P0 : Pm τ m (τ m) := by
    unfold Pm
    rw [Function.update_eq_self]
    exact ⟨hg, inj⟩
  obtain ⟨hg', inj'⟩ := tauStar_spec τ m (τ m) P0
  have agree : ∀ j : Fin n, j ≠ m → tauStar τ m j = τ j := fun j hj => by
    unfold tauStar
    rw [Function.update_of_ne hj]
  have agl : ∀ j : Fin n, j ≠ m →
      (Function.update lb m (fun _ => (0 : State))) j = lb j :=
    fun j hj => Function.update_of_ne hj _ _
  have vv : viewN (tapeOf τ)
      (Rref (tauStar τ m) (Function.update lb m (fun _ => 0)) H m) C m.val =
      Wst C H m τ lb := by
    unfold Wst
    exact viewN_congr _ _ _ C m.val (fun j hj => by
      unfold tauStar
      exact (tapeOf_update_ne τ m _ j (by omega)).symm)
  have ag : ∀ e ∈ (viewN (tapeOf τ) (Kl τ H lb) C m.val).1,
      Rref (tauStar τ m) (Function.update lb m (fun _ => 0)) H m e.1 = e.2 := by
    intro e he
    have cons := view_consistent (tapeOf τ) C D (Kl τ H lb) m.val e he
    rw [cons]
    have nd : ¬ Dm τ m e.1 := fun h => nh ⟨e, he, Or.inl h⟩
    have nhm : ¬ Hm τ m e.1 := fun h => nh ⟨e, he, Or.inr h⟩
    exact (Kst_ref H m τ (tauStar τ m) hg inj hg' inj' agree lb _ agl e.1 nd nhm).symm
  rw [← vv]
  exact viewN_oracle (tapeOf τ) (tapeOf τ) (Kl τ H lb)
    (Rref (tauStar τ m) (Function.update lb m (fun _ => 0)) H m) C m.val (fun _ _ => rfl) ag

/-- A hit in the view forces a hit in the reference view. -/
theorem hit_to_ref (C : CampN n) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (m : Fin n) (τ : Fin n → Coord) (hg : GoodTape n (tapeOf τ))
    (inj : Function.Injective (tauEquiv n τ).2) (lb : Fin n → Fin 262142 → State)
    (hit : Hit C τ H m lb) :
    ∃ e ∈ (Wst C H m τ lb).1, Dm τ m e.1 ∨ Hm τ m e.1 := by
  by_contra hn
  push_neg at hn
  have P0 : Pm τ m (τ m) := by
    unfold Pm
    rw [Function.update_eq_self]
    exact ⟨hg, inj⟩
  obtain ⟨hg', inj'⟩ := tauStar_spec τ m (τ m) P0
  have agree : ∀ j : Fin n, j ≠ m → tauStar τ m j = τ j := fun j hj => by
    unfold tauStar
    rw [Function.update_of_ne hj]
  have agl : ∀ j : Fin n, j ≠ m →
      (Function.update lb m (fun _ => (0 : State))) j = lb j :=
    fun j hj => Function.update_of_ne hj _ _
  have vv : viewN (tapeOf τ)
      (Rref (tauStar τ m) (Function.update lb m (fun _ => 0)) H m) C m.val =
      Wst C H m τ lb := by
    unfold Wst
    exact viewN_congr _ _ _ C m.val (fun j hj => by
      unfold tauStar
      exact (tapeOf_update_ne τ m _ j (by omega)).symm)
  have ag : ∀ e ∈ (viewN (tapeOf τ)
      (Rref (tauStar τ m) (Function.update lb m (fun _ => 0)) H m) C m.val).1,
      Kl τ H lb e.1 = e.2 := by
    intro e he
    have cons := view_consistent (tapeOf τ) C D
      (Rref (tauStar τ m) (Function.update lb m (fun _ => 0)) H m) m.val e he
    rw [cons]
    rw [vv] at he
    exact Kst_ref H m τ (tauStar τ m) hg inj hg' inj' agree lb _ agl e.1
      (hn e he).1 (hn e he).2
  have veq := viewN_oracle (tapeOf τ) (tapeOf τ)
    (Rref (tauStar τ m) (Function.update lb m (fun _ => 0)) H m) (Kl τ H lb) C m.val
    (fun _ _ => rfl) ag
  obtain ⟨e, he, hh⟩ := hit
  rw [← veq, vv] at he
  rcases hh with h | h
  · exact (hn e he).1 h
  · exact (hn e he).2 h

/-- The mass of `Hit` over the coordinate of call `m`, for fixed labels. -/
theorem hit_fixed_lb (C : CampN n) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (m : Fin n) (Q : Nat)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State), (viewN t H' C m.val).1.length ≤ Q)
    (lb : Fin n → Fin 262142 → State) :
    mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
          Hit C τ H m lb then (1 : ℚ) else 0) ≤
      ((Q : ℚ) + (Q : ℚ) * 262142) / (2 : ℚ)^256 := by
  let G : (List (Bytes × State) × List VisitTrace.Origin) → Coord → ℚ := fun W c =>
    if (∃ e ∈ W.1, ∃ i : Fin KK, e.1 = deriveN (fun _ => c.1) m.val i) ∨
       (∃ e ∈ W.1, ∃ p : Fin KK, 2 ≤ p.val ∧ e.1 = LA (c.2 p)) then 1 else 0
  have pt : ∀ τ : Fin n → Coord,
      (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
          Hit C τ H m lb then (1 : ℚ) else 0) ≤ G (Wst C H m τ lb) (τ m) := by
    intro τ
    by_cases h : GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
        Hit C τ H m lb
    · rw [if_pos h]
      obtain ⟨e, he, hh⟩ := hit_to_ref C D H m τ h.1 h.2.1 lb h.2.2
      have tm : tapeOf τ m.val = (τ m).1 := tapeOf_apply τ m
      have dd : ∀ i : Nat, deriveN (tapeOf τ) m.val i = deriveN (fun _ => (τ m).1) m.val i :=
        fun i => deriveN_congr _ _ _ (by rw [tm]) i
      simp only [G]
      rw [if_pos]
      rcases hh with ⟨i, ei⟩ | ⟨p, hp, ep⟩
      · left
        exact ⟨e, he, i, by rw [ei, dd]⟩
      · right
        exact ⟨e, he, p, hp, ep⟩
    · rw [if_neg h]
      simp only [G]
      split <;> norm_num
  refine le_trans (FS.mean_mono pt) ?_
  rw [mean_split_coord (A := Coord) m (fun τ => Wst C H m τ lb)
    (fun τ c => Wst_update C H m τ lb c) G]
  have inner : ∀ τ : Fin n → Coord, mean (fun c : Coord => G (Wst C H m τ lb) c) ≤
      ((Q : ℚ) + (Q : ℚ) * 262142) / (2 : ℚ)^256 := by
    intro τ
    exact coord_guess (Wst C H m τ lb) m.val Q (by unfold Wst; exact budget _ _)
  calc _ ≤ mean (fun _ : Fin n → Coord => ((Q : ℚ) + (Q : ℚ) * 262142) / (2 : ℚ)^256) :=
        FS.mean_mono inner
    _ = _ := mean_const _

theorem hit_mass (C : CampN n) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (m : Fin n) (Q : Nat)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State), (viewN t H' C m.val).1.length ≤ Q) :
    mean (fun τ : Fin n → Coord => mean (fun lb : Fin n → Fin 262142 → State =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
          Hit C τ H m lb then (1 : ℚ) else 0)) ≤
      ((Q : ℚ) + (Q : ℚ) * 262142) / (2 : ℚ)^256 := by
  rw [mean_comm]
  calc _ ≤ mean (fun _ : Fin n → Fin 262142 → State =>
          ((Q : ℚ) + (Q : ℚ) * 262142) / (2 : ℚ)^256) :=
        FS.mean_mono (fun lb => hit_fixed_lb C D H m Q budget lb)
    _ = _ := mean_const _

/-- Freshness of the coordinate of call `m` (seed and salts) against the view before call
`m`, on distinct seeds, injective salts and no hit: given the view, the coordinate is
uniform and independent of it. -/
theorem fresh_coord (C : CampN n) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (m : Fin n) (lb : Fin n → Fin 262142 → State)
    (G : (List (Bytes × State) × List VisitTrace.Origin) → Coord → ℚ)
    (G0 : ∀ v c, 0 ≤ G v c) :
    mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧ ¬ Hit C τ H m lb then
        G (viewN (tapeOf τ) (Kl τ H lb) C m.val) (τ m) else 0) ≤
    mean (fun τ : Fin n → Coord => mean (fun c : Coord => G (Wst C H m τ lb) c)) := by
  have pt : ∀ τ : Fin n → Coord,
      (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧ ¬ Hit C τ H m lb then
        G (viewN (tapeOf τ) (Kl τ H lb) C m.val) (τ m) else 0) ≤
      G (Wst C H m τ lb) (τ m) := by
    intro τ
    by_cases h : GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
        ¬ Hit C τ H m lb
    · rw [if_pos h, view_ref_coord C D H m τ h.1 h.2.1 lb h.2.2]
    · rw [if_neg h]
      exact G0 _ _
  refine le_trans (FS.mean_mono pt) (le_of_eq ?_)
  exact mean_split_coord m (fun τ => Wst C H m τ lb)
    (fun τ c => Wst_update C H m τ lb c) G

/-- The same jointly for the coordinate and the label block of call `m`. -/
theorem fresh_coord_labels (C : CampN n) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (m : Fin n)
    (G : (List (Bytes × State) × List VisitTrace.Origin) → Coord → (Fin 262142 → State) → ℚ)
    (G0 : ∀ v c b, 0 ≤ G v c b) :
    mean (fun τ : Fin n → Coord => mean (fun lb : Fin n → Fin 262142 → State =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧ ¬ Hit C τ H m lb then
        G (viewN (tapeOf τ) (Kl τ H lb) C m.val) (τ m) (lb m) else 0)) ≤
    mean (fun τ : Fin n → Coord => mean (fun lb : Fin n → Fin 262142 → State =>
      mean (fun c : Coord => mean (fun b : Fin 262142 → State => G (Wst C H m τ lb) c b)))) := by
  have pt : ∀ (τ : Fin n → Coord) (lb : Fin n → Fin 262142 → State),
      (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧ ¬ Hit C τ H m lb then
        G (viewN (tapeOf τ) (Kl τ H lb) C m.val) (τ m) (lb m) else 0) ≤
      G (Wst C H m τ lb) (τ m) (lb m) := by
    intro τ lb
    by_cases h : GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
        ¬ Hit C τ H m lb
    · rw [if_pos h, view_ref_coord C D H m τ h.1 h.2.1 lb h.2.2]
    · rw [if_neg h]
      exact G0 _ _ _
  have step1 : ∀ τ : Fin n → Coord,
      mean (fun lb : Fin n → Fin 262142 → State => G (Wst C H m τ lb) (τ m) (lb m)) =
      mean (fun lb : Fin n → Fin 262142 → State =>
        mean (fun b : Fin 262142 → State => G (Wst C H m τ lb) (τ m) b)) := by
    intro τ
    exact mean_split_coord (A := Fin 262142 → State) m (fun lb => Wst C H m τ lb)
      (fun lb b => Wst_update_lb C H m τ lb b) (fun W b => G W (τ m) b)
  have step2 : ∀ lb : Fin n → Fin 262142 → State,
      mean (fun τ : Fin n → Coord =>
        mean (fun b : Fin 262142 → State => G (Wst C H m τ lb) (τ m) b)) =
      mean (fun τ : Fin n → Coord => mean (fun c : Coord =>
        mean (fun b : Fin 262142 → State => G (Wst C H m τ lb) c b))) := by
    intro lb
    exact mean_split_coord (A := Coord) m (fun τ => Wst C H m τ lb)
      (fun τ c => Wst_update C H m τ lb c)
      (fun W c => mean (fun b : Fin 262142 → State => G W c b))
  calc _ ≤ mean (fun τ : Fin n → Coord => mean (fun lb : Fin n → Fin 262142 → State =>
          G (Wst C H m τ lb) (τ m) (lb m))) :=
        FS.mean_mono (fun τ => FS.mean_mono (fun lb => pt τ lb))
    _ = mean (fun τ : Fin n → Coord => mean (fun lb : Fin n → Fin 262142 → State =>
          mean (fun b : Fin 262142 → State => G (Wst C H m τ lb) (τ m) b))) :=
        mean_congr step1
    _ = mean (fun lb : Fin n → Fin 262142 → State => mean (fun τ : Fin n → Coord =>
          mean (fun b : Fin 262142 → State => G (Wst C H m τ lb) (τ m) b))) := mean_comm _
    _ = mean (fun lb : Fin n → Fin 262142 → State => mean (fun τ : Fin n → Coord =>
          mean (fun c : Coord => mean (fun b : Fin 262142 → State =>
            G (Wst C H m τ lb) c b)))) := mean_congr step2
    _ = _ := (mean_comm _).symm

end Guard

#print axioms touch_hit
#print axioms Wst_update_lb
#print axioms view_ref_coord
#print axioms hit_to_ref
#print axioms hit_fixed_lb
#print axioms hit_mass
#print axioms fresh_coord
#print axioms fresh_coord_labels

end AspisRR.Round199
end
