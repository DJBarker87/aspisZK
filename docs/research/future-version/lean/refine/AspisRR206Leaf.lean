import AspisRR206Node
import AspisRR199Guard

/-! Round 206, item 2: `LFe` on the complete staged oracle `Kst`.

`LFe` is the event that a non-installed leaf address of the tree (positions `0` and `1`, whose
address `LA ((tau m).2 p)` the staged table does not hold) is a key of the log of
`PRE C (tapeOf tau) m`. The direct route is round 199's reference view `Wst` (`fresh_coord`):
on distinct seeds, injective salts and no `Hit`, the view before call `m` is the reference view,
which does not depend on the coordinate `tau m`; the coordinate is then uniform and independent
of it.

* `lf_guess`: for a view `W` of at most `Q` entries, the mass over a uniform salt vector of
  "some key of `W` is `LA (w p)` with `p < 2`" is at most `2 Q / 2^256`.
* `lf_pointwise`: for good tape and injective salts, `LFterm` at the labels of `lb` is at most the
  indicator of "the view before call `m` has a key `LA ((tau m).2 p)`, `p < 2`".
* `lf_mass`: the bound over the tape-and-salt average and the label average:
  `(Q + Q * 262142) / 2^256` (round 199's `hit_mass`, the mass of `Hit`) `+ 2 Q / 2^256`.
No restriction on what the adversary submits or queries. -/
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

theorem stepP_len2 (tape : Nat → State) (K : Bytes → State) (a : Nat) :
    ∀ e ∈ (stepP tape K a).1, e.1.length ≠ 514 := by
  intro e he
  unfold stepP at he
  rw [sampleN_eval] at he
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
  rcases he with ⟨z, hz, rfl⟩ | rfl
  · unfold inputsN at hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    simp only [deriveN_length]
    omega
  · simp

/-- A uniform salt vector makes a position `p < 2` leaf address equal a key of a fixed list. -/
theorem lf_guess_salts (qs : List Bytes) :
    mean (fun w : Fin KK → State =>
      if ∃ q ∈ qs, ∃ p : Fin KK, p.val < 2 ∧ q = LA (w p) then (1 : ℚ) else 0) ≤
      (qs.length : ℚ) * 2 / (2 : ℚ)^256 := by
  let pos : Fin 2 → Fin KK := fun j => ⟨j.val, by
    have := j.isLt
    show _ < 262144
    omega⟩
  have sub : ∀ w : Fin KK → State,
      (if ∃ q ∈ qs, ∃ p : Fin KK, p.val < 2 ∧ q = LA (w p) then (1 : ℚ) else 0) ≤
      (if ∃ j : Fin 2, ∃ q ∈ qs,
          bytes (w (pos j)) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0) := by
    intro w
    by_cases h : ∃ q ∈ qs, ∃ p : Fin KK, p.val < 2 ∧ q = LA (w p)
    · obtain ⟨q, hq, p, hp, e⟩ := h
      have hpos : pos ⟨p.val, hp⟩ = p := Fin.ext rfl
      have : ∃ j : Fin 2, ∃ q ∈ qs, bytes (w (pos j)) = AspisRR.Round123.seedSuffix q := by
        refine ⟨⟨p.val, hp⟩, q, hq, ?_⟩
        rw [hpos, e, LA_suffix]
      rw [if_pos ⟨q, hq, p, hp, e⟩, if_pos this]
    · rw [if_neg h]
      split <;> norm_num
  have pw : ∀ w : Fin KK → State,
      (if ∃ j : Fin 2, ∃ q ∈ qs, bytes (w (pos j)) = AspisRR.Round123.seedSuffix q
        then (1 : ℚ) else 0) ≤
      ∑ j : Fin 2, (if ∃ q ∈ qs, bytes (w (pos j)) = AspisRR.Round123.seedSuffix q
        then (1 : ℚ) else 0) := by
    intro w
    by_cases h : ∃ j : Fin 2, ∃ q ∈ qs, bytes (w (pos j)) = AspisRR.Round123.seedSuffix q
    · obtain ⟨j, hj⟩ := h
      rw [if_pos ⟨j, hj⟩]
      have one := Finset.single_le_sum (f := fun j : Fin 2 =>
        (if ∃ q ∈ qs, bytes (w (pos j)) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0))
        (fun _ _ => by split <;> norm_num) (Finset.mem_univ j)
      rw [if_pos hj] at one
      exact one
    · rw [if_neg h]
      exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
  have swap : mean (fun w : Fin KK → State => ∑ j : Fin 2,
        (if ∃ q ∈ qs, bytes (w (pos j)) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0)) =
      ∑ j : Fin 2, mean (fun w : Fin KK → State =>
        (if ∃ q ∈ qs, bytes (w (pos j)) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0)) := by
    simp only [mean, Finset.sum_div]
    rw [Finset.sum_comm]
  calc _ ≤ mean (fun w : Fin KK → State =>
          if ∃ j : Fin 2, ∃ q ∈ qs,
            bytes (w (pos j)) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0) :=
        FS.mean_mono sub
    _ ≤ mean (fun w : Fin KK → State => ∑ j : Fin 2,
          (if ∃ q ∈ qs, bytes (w (pos j)) = AspisRR.Round123.seedSuffix q then (1 : ℚ)
          else 0)) := FS.mean_mono pw
    _ = ∑ j : Fin 2, mean (fun w : Fin KK → State =>
          if ∃ q ∈ qs, bytes (w (pos j)) = AspisRR.Round123.seedSuffix q then (1 : ℚ)
          else 0) := swap
    _ = ∑ _j : Fin 2, mean (fun s : State =>
          if ∃ q ∈ qs, bytes s = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        exact AspisRR.Round123.mean_coordinate (pos j) (fun s : State =>
          if ∃ q ∈ qs, bytes s = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0)
    _ ≤ ∑ _j : Fin 2, (qs.length : ℚ) / (2 : ℚ)^256 :=
        Finset.sum_le_sum (fun _ _ => AspisRR.Round123.list_seed_guess qs)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- The coordinate version, for a view `W` of at most `Q` entries. -/
theorem lf_guess (W : List (Bytes × State) × List VisitTrace.Origin) (Q : Nat)
    (hlen : W.1.length ≤ Q) :
    mean (fun c : Coord =>
      if ∃ e ∈ W.1, ∃ p : Fin KK, p.val < 2 ∧ e.1 = LA (c.2 p) then (1 : ℚ) else 0) ≤
      (Q : ℚ) * 2 / (2 : ℚ)^256 := by
  let F : (Fin KK → State) → ℚ := fun w =>
    if ∃ q ∈ W.1.map Prod.fst, ∃ p : Fin KK, p.val < 2 ∧ q = LA (w p) then (1 : ℚ) else 0
  have e1 : mean (fun c : Coord =>
      if ∃ e ∈ W.1, ∃ p : Fin KK, p.val < 2 ∧ e.1 = LA (c.2 p) then (1 : ℚ) else 0) =
      mean (fun c : Coord => F c.2) := by
    apply mean_congr
    intro c
    have iff : (∃ e ∈ W.1, ∃ p : Fin KK, p.val < 2 ∧ e.1 = LA (c.2 p)) ↔
        (∃ q ∈ W.1.map Prod.fst, ∃ p : Fin KK, p.val < 2 ∧ q = LA (c.2 p)) :=
      ⟨fun ⟨e, he, p, hp, ep⟩ => ⟨e.1, List.mem_map_of_mem he, p, hp, ep⟩,
       fun ⟨q, hq, p, hp, ep⟩ => by
         obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
         exact ⟨e, he, p, hp, ep⟩⟩
    exact if_congr iff rfl rfl
  have e2 : mean (fun c : Coord => F c.2) = mean F := by
    have := mean_prod (fun (_ : State) (w : Fin KK → State) => F w)
    rw [this]
    exact mean_const _
  rw [e1, e2]
  refine le_trans (lf_guess_salts (W.1.map Prod.fst)) ?_
  rw [List.length_map]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by norm_num)) (by positivity)

section Leaf
variable {n : Nat} (C : CampN n) (τ : Fin n → Coord) (H : Bytes → State) (m : Fin n)

/-- The non-installed-leaf term of the stage failure at stage `m`. -/
def LFterm (labels : Fin (Bc n) → State) : ℚ :=
  if LFe (addrY (tapeOf τ) (eval (Kst τ labels H) (PRE C (tapeOf τ) m.val)).2.1
      (eval (Kst τ labels H) (PRE C (tapeOf τ) m.val)).2.2) (stagedTau τ labels)
      (eval (Kst τ labels H) (PRE C (tapeOf τ) m.val)).1 then (1 : ℚ) else 0

/-- The indicator that the view before call `m` has a key `LA ((tau m).2 p)`, `p < 2`. -/
def Gc (W : List (Bytes × State) × List VisitTrace.Origin) (c : Coord) : ℚ :=
  if ∃ e ∈ W.1, ∃ p : Fin KK, p.val < 2 ∧ e.1 = LA (c.2 p) then (1 : ℚ) else 0

theorem lf_pointwise (hg : GoodTape n (tapeOf τ)) (inj : Function.Injective (tauEquiv n τ).2)
    (lb : Fin n → Fin 262142 → State) :
    LFterm C τ H m (labsOf lb) ≤ Gc (viewN (tapeOf τ) (Kl τ H lb) C m.val) (τ m) := by
  unfold LFterm
  by_cases h : LFe (addrY (tapeOf τ) (eval (Kst τ (labsOf lb) H) (PRE C (tapeOf τ) m.val)).2.1
      (eval (Kst τ (labsOf lb) H) (PRE C (tapeOf τ) m.val)).2.2) (stagedTau τ (labsOf lb))
      (eval (Kst τ (labsOf lb) H) (PRE C (tapeOf τ) m.val)).1
  · rw [if_pos h]
    have hl : (eval (Kst τ (labsOf lb) H) (PRE C (tapeOf τ) m.val)).1 =
        (viewN (tapeOf τ) (Kl τ H lb) C m.val).1 ++ (stepP (tapeOf τ) (Kl τ H lb) m.val).1 :=
      chain_prefix_log (tapeOf τ) (Kl τ H lb) C m.val m.isLt
    obtain ⟨x, hx, p, hp, hn, rfl⟩ := h
    have hlt : p < 262144 := AspisRR.Round186.perfect18_leaves p hp
    have ha := addr_ready C τ hg inj (labsOf lb) H m ⟨p, hlt⟩
    simp only at ha
    rw [ha] at hn hx
    have hp2 : p < 2 := by
      by_contra h2
      rw [lookup_hidden τ inj _ m ⟨p, hlt⟩ (by show 2 ≤ p; omega)] at hn
      exact Option.some_ne_none _ hn
    rw [hl, List.map_append, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨e, he, ee⟩ := List.mem_map.mp hx
      unfold Gc
      rw [if_pos ⟨e, he, ⟨p, hlt⟩, hp2, ee⟩]
    · obtain ⟨e, he, ee⟩ := List.mem_map.mp hx
      have l1 := stepP_len2 (tapeOf τ) (Kl τ H lb) m.val e he
      rw [ee, LA_length] at l1
      exact absurd rfl l1
  · rw [if_neg h]
    unfold Gc
    split <;> norm_num

theorem Gc_nonneg (W : List (Bytes × State) × List VisitTrace.Origin) (c : Coord) :
    0 ≤ Gc W c := by
  unfold Gc
  split <;> norm_num

/-- The tape-and-salt average of the label average of the non-installed-leaf term of stage
`m`. -/
theorem lf_mass (D : LiteralByteProtocol.Decoder) (Q : Nat)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State), (viewN t H' C m.val).1.length ≤ Q) :
    mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State => LFterm C τ H m labels) else 0) ≤
      ((Q : ℚ) + (Q : ℚ) * 262142) / (2 : ℚ)^256 + (Q : ℚ) * 2 / (2 : ℚ)^256 := by
  let I1 : (Fin n → Coord) → (Fin n → Fin 262142 → State) → ℚ := fun τ lb =>
    if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧ Hit C τ H m lb
      then (1 : ℚ) else 0
  let I2 : (Fin n → Coord) → (Fin n → Fin 262142 → State) → ℚ := fun τ lb =>
    if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧ ¬ Hit C τ H m lb
      then Gc (viewN (tapeOf τ) (Kl τ H lb) C m.val) (τ m) else 0
  have I1_nonneg : ∀ τ lb, 0 ≤ I1 τ lb := fun τ lb => by
    simp only [I1]; split <;> norm_num
  have I2_nonneg : ∀ τ lb, 0 ≤ I2 τ lb := fun τ lb => by
    simp only [I2]; split
    · exact Gc_nonneg _ _
    · exact le_rfl
  have pt : ∀ τ : Fin n → Coord,
      (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State => LFterm C τ H m labels) else 0) ≤
      mean (fun lb => I1 τ lb) + mean (fun lb => I2 τ lb) := by
    intro τ
    have n1 : 0 ≤ mean (fun lb => I1 τ lb) := by
      have h : mean (fun _ : Fin n → Fin 262142 → State => (0 : ℚ)) ≤ mean (fun lb => I1 τ lb) :=
        FS.mean_mono (fun lb => I1_nonneg τ lb)
      rwa [mean_const] at h
    have n2 : 0 ≤ mean (fun lb => I2 τ lb) := by
      have h : mean (fun _ : Fin n → Fin 262142 → State => (0 : ℚ)) ≤ mean (fun lb => I2 τ lb) :=
        FS.mean_mono (fun lb => I2_nonneg τ lb)
      rwa [mean_const] at h
    by_cases gi : GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2
    · rw [if_pos gi]
      rw [← mean_equiv (labEquiv n) (fun labels : Fin (Bc n) → State => LFterm C τ H m labels)]
      rw [← mean_add']
      apply FS.mean_mono
      intro lb
      have l1 : LFterm C τ H m (labEquiv n lb) ≤ 1 := by
        unfold LFterm; split <;> norm_num
      have l2 := lf_pointwise C τ H m gi.1 gi.2 lb
      show LFterm C τ H m (labsOf lb) ≤ I1 τ lb + I2 τ lb
      by_cases hh : Hit C τ H m lb
      · simp only [I1, I2, if_pos (And.intro gi.1 (And.intro gi.2 hh)),
          if_neg (fun h : GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧ ¬ Hit C τ H m lb => h.2.2 hh)]
        have : LFterm C τ H m (labsOf lb) ≤ 1 := l1
        linarith
      · simp only [I1, I2, if_neg (fun h : GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧ Hit C τ H m lb => hh h.2.2),
          if_pos (And.intro gi.1 (And.intro gi.2 hh))]
        linarith
    · rw [if_neg gi]
      linarith
  refine le_trans (FS.mean_mono pt) ?_
  rw [mean_add']
  refine add_le_add (hit_mass C D H m Q budget) ?_
  rw [mean_comm]
  calc mean (fun lb => mean (fun τ => I2 τ lb)) ≤
        mean (fun _ : Fin n → Fin 262142 → State => (Q : ℚ) * 2 / (2 : ℚ)^256) := by
        apply FS.mean_mono
        intro lb
        refine le_trans (fresh_coord C D H m lb Gc (fun v c => Gc_nonneg v c)) ?_
        calc mean (fun τ : Fin n → Coord => mean (fun c : Coord => Gc (Wst C H m τ lb) c)) ≤
              mean (fun _ : Fin n → Coord => (Q : ℚ) * 2 / (2 : ℚ)^256) := by
              apply FS.mean_mono
              intro τ
              exact lf_guess (Wst C H m τ lb) Q (by unfold Wst; exact budget _ _)
          _ = _ := mean_const _
    _ = _ := mean_const _

#print axioms stepP_len2
#print axioms lf_guess_salts
#print axioms lf_guess
#print axioms lf_pointwise
#print axioms lf_mass
end Leaf
end AspisRR.Round206
end
