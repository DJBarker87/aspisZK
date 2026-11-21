import AspisRR198Fresh
import AspisRR196_195End
import AspisRR123SeedGuessBound

/-! Round 199, item 1: the mass of `TouchLab`.

`TouchLab C tau H m lb` (round 198) is the event that some entry of the view before
call `m`, of ANY origin, has as its input a hidden leaf address `LA ((tau m).2 p)`,
`2 <= p`, of call `m`, on the staged oracle `Kl tau H lb` (derivation answers and hidden
labels pre-sampled). This module bounds its mass over the uniform coordinate `tau m`
of call `m`, for every campaign, decoder, background oracle and every value of the other
coordinates and of all label blocks.

* `Rref`, `Wst`: the reference view. The coordinate `tauStar tau m` of call `m` is chosen
  (Hilbert choice on a predicate of the OTHER coordinates only) so that the tape and salts
  stay distinct; the reference oracle reverts the derivation and hidden-leaf addresses
  of call `m` to the background oracle and carries zero labels in block `m`. `Wst`
  does not depend on `tau m` (`Wst_update`).
* `Kst_ref`: on every address that is not a derivation or hidden-leaf address of call
  `m`, the staged oracle equals the reference oracle (tapes and salts distinct).
* `touch_to_ref`: on distinct seeds and injective salts, `TouchLab` implies that the
  reference view `Wst` contains a derivation or hidden-leaf address of call `m`.
* `hid_guess`, `coord_guess`: for a fixed list `W` of at most `Q` entries, the uniform
  coordinate `(s, w)` of call `m` makes some entry a derivation address (seed guess)
  or a hidden-leaf address `LA (w p)`, `p >= 2` (262142 positions) with mass at most
  `(Q + 262142 Q) / 2^256`.
* `touch_mass`, `touch_any`, `touch_any_flat`: the resulting bounds, averaged over the
  coordinates and the labels; the flat form is over round 197's label carrier.
The bound uses no restriction on what the adversary submits or queries; the only
budget is the number `Q` of log entries before call `m`, the same premise as
round 195's `arms_bound`. -/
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

/-! ### The hidden-leaf guess -/

/-- A uniform vector of salts makes the hidden-leaf address of some position `p >= 2` equal
to an address of a fixed list `qs` with mass at most `|qs| * 262142 / 2^256`. -/
theorem hid_guess (qs : List Bytes) :
    mean (fun w : Fin KK → State =>
      if ∃ q ∈ qs, ∃ p : Fin KK, 2 ≤ p.val ∧ q = LA (w p) then (1 : ℚ) else 0) ≤
      (qs.length : ℚ) * 262142 / (2 : ℚ)^256 := by
  let pos : Fin 262142 → Fin KK := fun j => ⟨j.val + 2, by
    have := j.isLt
    show _ < 262144
    omega⟩
  have sub : ∀ w : Fin KK → State,
      (if ∃ q ∈ qs, ∃ p : Fin KK, 2 ≤ p.val ∧ q = LA (w p) then (1 : ℚ) else 0) ≤
      (if ∃ j : Fin 262142, ∃ q ∈ qs,
          bytes (w (pos j)) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0) := by
    intro w
    by_cases h : ∃ q ∈ qs, ∃ p : Fin KK, 2 ≤ p.val ∧ q = LA (w p)
    · obtain ⟨q, hq, p, hp, e⟩ := h
      have hj : p.val - 2 < 262142 := by
        have : p.val < 262144 := p.isLt
        omega
      have hpos : pos ⟨p.val - 2, hj⟩ = p := Fin.ext (by
        show p.val - 2 + 2 = p.val
        omega)
      have : ∃ j : Fin 262142, ∃ q ∈ qs,
          bytes (w (pos j)) = AspisRR.Round123.seedSuffix q := by
        refine ⟨⟨p.val - 2, hj⟩, q, hq, ?_⟩
        rw [hpos, e, LA_suffix]
      rw [if_pos ⟨q, hq, p, hp, e⟩, if_pos this]
    · rw [if_neg h]
      split <;> norm_num
  have pw : ∀ w : Fin KK → State,
      (if ∃ j : Fin 262142, ∃ q ∈ qs,
          bytes (w (pos j)) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0) ≤
      ∑ j : Fin 262142, (if ∃ q ∈ qs, bytes (w (pos j)) = AspisRR.Round123.seedSuffix q
        then (1 : ℚ) else 0) := by
    intro w
    by_cases h : ∃ j : Fin 262142, ∃ q ∈ qs, bytes (w (pos j)) = AspisRR.Round123.seedSuffix q
    · obtain ⟨j, hj⟩ := h
      rw [if_pos ⟨j, hj⟩]
      have one := Finset.single_le_sum (f := fun j : Fin 262142 =>
        (if ∃ q ∈ qs, bytes (w (pos j)) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0))
        (fun _ _ => by split <;> norm_num) (Finset.mem_univ j)
      rw [if_pos hj] at one
      exact one
    · rw [if_neg h]
      exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
  have swap : mean (fun w : Fin KK → State => ∑ j : Fin 262142,
        (if ∃ q ∈ qs, bytes (w (pos j)) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0)) =
      ∑ j : Fin 262142, mean (fun w : Fin KK → State =>
        (if ∃ q ∈ qs, bytes (w (pos j)) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0)) := by
    simp only [mean, Finset.sum_div]
    rw [Finset.sum_comm]
  calc _ ≤ mean (fun w : Fin KK → State =>
          if ∃ j : Fin 262142, ∃ q ∈ qs,
            bytes (w (pos j)) = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0) :=
        FS.mean_mono sub
    _ ≤ mean (fun w : Fin KK → State => ∑ j : Fin 262142,
          (if ∃ q ∈ qs, bytes (w (pos j)) = AspisRR.Round123.seedSuffix q then (1 : ℚ)
          else 0)) := FS.mean_mono pw
    _ = ∑ j : Fin 262142, mean (fun w : Fin KK → State =>
          if ∃ q ∈ qs, bytes (w (pos j)) = AspisRR.Round123.seedSuffix q then (1 : ℚ)
          else 0) := swap
    _ = ∑ _j : Fin 262142, mean (fun s : State =>
          if ∃ q ∈ qs, bytes s = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        exact AspisRR.Round123.mean_coordinate (pos j) (fun s : State =>
          if ∃ q ∈ qs, bytes s = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0)
    _ ≤ ∑ _j : Fin 262142, (qs.length : ℚ) / (2 : ℚ)^256 :=
        Finset.sum_le_sum (fun _ _ => AspisRR.Round123.list_seed_guess qs)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- The uniform coordinate `(s, w)` of call `m` (seed and salts) makes some entry of a
fixed list `W` of at most `Q` entries a derivation address of the call (seed guess) or a
hidden-leaf address `LA (w p)`, `p >= 2`, with mass at most `(Q + 262142 Q) / 2^256`. -/
theorem coord_guess (W : List (Bytes × State) × List VisitTrace.Origin) (m : Nat) (Q : Nat)
    (hlen : W.1.length ≤ Q) :
    mean (fun c : Coord =>
      if (∃ e ∈ W.1, ∃ i : Fin KK, e.1 = deriveN (fun _ => c.1) m i) ∨
         (∃ e ∈ W.1, ∃ p : Fin KK, 2 ≤ p.val ∧ e.1 = LA (c.2 p)) then (1 : ℚ) else 0) ≤
      ((Q : ℚ) + (Q : ℚ) * 262142) / (2 : ℚ)^256 := by
  have two : ∀ (s : State) (w : Fin KK → State),
      (if (∃ e ∈ W.1, ∃ i : Fin KK, e.1 = deriveN (fun _ => s) m i) ∨
         (∃ e ∈ W.1, ∃ p : Fin KK, 2 ≤ p.val ∧ e.1 = LA (w p)) then (1 : ℚ) else 0) ≤
      (if ∃ q ∈ W.1.map Prod.fst, bytes s = seedSlice q then (1 : ℚ) else 0) +
      (if ∃ q ∈ W.1.map Prod.fst, ∃ p : Fin KK, 2 ≤ p.val ∧ q = LA (w p) then (1 : ℚ)
        else 0) := by
    intro s w
    have a0 : (0 : ℚ) ≤ (if ∃ q ∈ W.1.map Prod.fst, bytes s = seedSlice q then (1 : ℚ)
        else 0) := by split <;> norm_num
    have b0 : (0 : ℚ) ≤ (if ∃ q ∈ W.1.map Prod.fst, ∃ p : Fin KK, 2 ≤ p.val ∧ q = LA (w p)
        then (1 : ℚ) else 0) := by split <;> norm_num
    by_cases hA : ∃ e ∈ W.1, ∃ i : Fin KK, e.1 = deriveN (fun _ => s) m i
    · obtain ⟨e, mem, i, ei⟩ := hA
      have : ∃ q ∈ W.1.map Prod.fst, bytes s = seedSlice q := by
        refine ⟨e.1, List.mem_map_of_mem mem, ?_⟩
        rw [ei, deriveN_slice]
      rw [if_pos (Or.inl ⟨e, mem, i, ei⟩), if_pos this]
      linarith
    · by_cases hB : ∃ e ∈ W.1, ∃ p : Fin KK, 2 ≤ p.val ∧ e.1 = LA (w p)
      · obtain ⟨e, mem, p, hp, ep⟩ := hB
        have : ∃ q ∈ W.1.map Prod.fst, ∃ p : Fin KK, 2 ≤ p.val ∧ q = LA (w p) :=
          ⟨e.1, List.mem_map_of_mem mem, p, hp, ep⟩
        rw [if_pos (Or.inr ⟨e, mem, p, hp, ep⟩), if_pos this]
        linarith
      · rw [if_neg (by intro h; rcases h with h | h; exact hA h; exact hB h)]
        linarith
  calc mean (fun c : Coord =>
        if (∃ e ∈ W.1, ∃ i : Fin KK, e.1 = deriveN (fun _ => c.1) m i) ∨
           (∃ e ∈ W.1, ∃ p : Fin KK, 2 ≤ p.val ∧ e.1 = LA (c.2 p)) then (1 : ℚ) else 0)
      = mean (fun s : State => mean (fun w : Fin KK → State =>
          if (∃ e ∈ W.1, ∃ i : Fin KK, e.1 = deriveN (fun _ => s) m i) ∨
             (∃ e ∈ W.1, ∃ p : Fin KK, 2 ≤ p.val ∧ e.1 = LA (w p)) then (1 : ℚ) else 0)) :=
        mean_prod (fun (s : State) (w : Fin KK → State) =>
          if (∃ e ∈ W.1, ∃ i : Fin KK, e.1 = deriveN (fun _ => s) m i) ∨
             (∃ e ∈ W.1, ∃ p : Fin KK, 2 ≤ p.val ∧ e.1 = LA (w p)) then (1 : ℚ) else 0)
    _ ≤ mean (fun s : State => mean (fun w : Fin KK → State =>
          (if ∃ q ∈ W.1.map Prod.fst, bytes s = seedSlice q then (1 : ℚ) else 0) +
          (if ∃ q ∈ W.1.map Prod.fst, ∃ p : Fin KK, 2 ≤ p.val ∧ q = LA (w p) then (1 : ℚ)
            else 0))) :=
        FS.mean_mono (fun s => FS.mean_mono (fun w => two s w))
    _ = mean (fun s : State =>
          (if ∃ q ∈ W.1.map Prod.fst, bytes s = seedSlice q then (1 : ℚ) else 0)) +
        mean (fun w : Fin KK → State =>
          (if ∃ q ∈ W.1.map Prod.fst, ∃ p : Fin KK, 2 ≤ p.val ∧ q = LA (w p) then (1 : ℚ)
            else 0)) := by
        have e1 : ∀ s : State, mean (fun w : Fin KK → State =>
            (if ∃ q ∈ W.1.map Prod.fst, bytes s = seedSlice q then (1 : ℚ) else 0) +
            (if ∃ q ∈ W.1.map Prod.fst, ∃ p : Fin KK, 2 ≤ p.val ∧ q = LA (w p) then (1 : ℚ)
              else 0)) =
            (if ∃ q ∈ W.1.map Prod.fst, bytes s = seedSlice q then (1 : ℚ) else 0) +
            mean (fun w : Fin KK → State =>
              (if ∃ q ∈ W.1.map Prod.fst, ∃ p : Fin KK, 2 ≤ p.val ∧ q = LA (w p) then (1 : ℚ)
                else 0)) := by
          intro s
          rw [mean_add', mean_const]
        simp_rw [e1]
        rw [mean_add', mean_const]
    _ ≤ ((Q : ℚ) / (2 : ℚ)^256) + ((Q : ℚ) * 262142) / (2 : ℚ)^256 := by
        apply add_le_add
        · refine le_trans (slice_guess _) ?_
          rw [List.length_map]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
        · refine le_trans (hid_guess _) ?_
          rw [List.length_map]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by norm_num)) (by positivity)
    _ = _ := by ring

/-! ### The reference coordinate and the reference view -/

section Ref
variable {n : Nat}

/-- Derivation addresses of call `m` on the tape of `tau`. -/
def Dm (τ : Fin n → Coord) (m : Fin n) (x : Bytes) : Prop :=
  ∃ i : Fin KK, x = deriveN (tapeOf τ) m i

/-- Hidden-leaf addresses (positions `p >= 2`) of call `m`. -/
def Hm (τ : Fin n → Coord) (m : Fin n) (x : Bytes) : Prop :=
  ∃ p : Fin KK, 2 ≤ p.val ∧ x = LA ((τ m).2 p)

/-- Derivation addresses of any call. -/
def InD (τ : Fin n → Coord) (x : Bytes) : Prop :=
  ∃ (a : Fin n) (i : Fin KK), x = deriveN (tapeOf τ) a i

/-- Hidden-leaf addresses of any call. -/
def InH (τ : Fin n → Coord) (x : Bytes) : Prop :=
  ∃ (a : Fin n) (p : Fin KK), 2 ≤ p.val ∧ x = LA ((τ a).2 p)

/-- The replacement of coordinate `m` keeps the tape distinct and the salts injective. -/
def Pm (τ : Fin n → Coord) (m : Fin n) (c : Coord) : Prop :=
  GoodTape n (tapeOf (Function.update τ m c)) ∧
    Function.Injective (tauEquiv n (Function.update τ m c)).2

/-- A replacement coordinate for call `m`, chosen from the other coordinates only. -/
def cstar (τ : Fin n → Coord) (m : Fin n) : Coord := Classical.epsilon (Pm τ m)

theorem Pm_update (τ : Fin n → Coord) (m : Fin n) (c' : Coord) :
    Pm (Function.update τ m c') m = Pm τ m := by
  funext c
  apply propext
  unfold Pm
  rw [Function.update_idem]

theorem cstar_update (τ : Fin n → Coord) (m : Fin n) (c : Coord) :
    cstar (Function.update τ m c) m = cstar τ m := by
  unfold cstar
  rw [Pm_update]

def tauStar (τ : Fin n → Coord) (m : Fin n) : Fin n → Coord :=
  Function.update τ m (cstar τ m)

theorem tauStar_update (τ : Fin n → Coord) (m : Fin n) (c : Coord) :
    tauStar (Function.update τ m c) m = tauStar τ m := by
  unfold tauStar
  rw [cstar_update, Function.update_idem]

theorem tauStar_spec (τ : Fin n → Coord) (m : Fin n) (c0 : Coord) (h : Pm τ m c0) :
    GoodTape n (tapeOf (tauStar τ m)) ∧ Function.Injective (tauEquiv n (tauStar τ m)).2 :=
  Classical.epsilon_spec (p := Pm τ m) ⟨c0, h⟩

/-- The reference oracle of call `m`: the derivation and hidden-leaf addresses of call
`m` answer as the background oracle, every other address as the staged oracle. -/
def Rref (τ' : Fin n → Coord) (lb' : Fin n → Fin 262142 → State) (H : Bytes → State)
    (m : Fin n) : Bytes → State :=
  fun x => if Dm τ' m x ∨ Hm τ' m x then H x else Kl τ' H lb' x

/-- The reference view before call `m`. -/
def Wst (C : CampN n) (H : Bytes → State) (m : Fin n) (τ : Fin n → Coord)
    (lb : Fin n → Fin 262142 → State) : List (Bytes × State) × List VisitTrace.Origin :=
  viewN (tapeOf (tauStar τ m))
    (Rref (tauStar τ m) (Function.update lb m (fun _ => 0)) H m) C m.val

theorem Wst_update (C : CampN n) (H : Bytes → State) (m : Fin n) (τ : Fin n → Coord)
    (lb : Fin n → Fin 262142 → State) (c : Coord) :
    Wst C H m (Function.update τ m c) lb = Wst C H m τ lb := by
  unfold Wst
  rw [tauStar_update]

/-! ### The staged oracle off the addresses of call `m` -/

theorem hidAddr_eq (τ : Fin n → Coord) (j : Fin (Bc n)) :
    hidAddr n (tauEquiv n τ).2 j =
      LA ((τ ⟨j.val / 262142, by have : j.val < n * 262142 := j.isLt; omega⟩).2
        ⟨j.val % 262142 + 2, by show _ < 262144; omega⟩) := by
  unfold hidAddr hcN
  rw [vals_eq]

theorem Kst_off (τ : Fin n → Coord) (labels : Fin (Bc n) → State) (H : Bytes → State)
    (x : Bytes) (nd : ¬ InD τ x) (nh : ¬ InH τ x) : Kst τ labels H x = H x := by
  unfold Kst stagedTau stagedT
  have h2 : ∀ b : Fin (n * KK), addrFin (tapeOf τ) b ≠ x := fun b e =>
    nd ⟨(finProdFinEquiv.symm b).1, (finProdFinEquiv.symm b).2, e.symm⟩
  have h1 : ∀ j : Fin (Bc n), hidAddr n (tauEquiv n τ).2 j ≠ x := by
    intro j e
    rw [hidAddr_eq] at e
    exact nh ⟨_, _, by show 2 ≤ j.val % 262142 + 2; omega, e.symm⟩
  have t : Round102.install (hidAddr n (tauEquiv n τ).2) labels
      (Round102.install (addrFin (tapeOf τ)) (tauEquiv n τ).2 emptyTable) x = none :=
    ((Round102.install_outside _ _ _ x h1).trans
      (Round102.install_outside _ _ _ x h2)).trans rfl
  exact complete_missing _ H x t

theorem deriveN_tape_off (τ τ' : Fin n → Coord) (m : Fin n)
    (agree : ∀ j : Fin n, j ≠ m → τ' j = τ j) (a : Fin n) (ha : a ≠ m) (i : Nat) :
    deriveN (tapeOf τ') a i = deriveN (tapeOf τ) a i := by
  apply deriveN_congr
  rw [tapeOf_apply, tapeOf_apply, agree a ha]

/-- Off the derivation and hidden-leaf addresses of call `m`, the staged oracle of `tau`
is the reference oracle of any `tau'` that agrees with `tau` off `m`, both with distinct
seeds and injective salts, with labels agreeing off block `m`. -/
theorem Kst_ref (H : Bytes → State) (m : Fin n) (τ τ' : Fin n → Coord)
    (hg : GoodTape n (tapeOf τ)) (inj : Function.Injective (tauEquiv n τ).2)
    (hg' : GoodTape n (tapeOf τ')) (inj' : Function.Injective (tauEquiv n τ').2)
    (agree : ∀ j : Fin n, j ≠ m → τ' j = τ j)
    (lb lb' : Fin n → Fin 262142 → State) (agl : ∀ j : Fin n, j ≠ m → lb' j = lb j)
    (x : Bytes) (nD : ¬ Dm τ m x) (nH : ¬ Hm τ m x) :
    Kl τ H lb x = Rref τ' lb' H m x := by
  unfold Rref
  by_cases hc : Dm τ' m x ∨ Hm τ' m x
  · rw [if_pos hc]
    have nd : ¬ InD τ x := by
      rintro ⟨a, i, e⟩
      by_cases ha : a = m
      · subst ha
        exact nD ⟨i, e⟩
      · rcases hc with ⟨i', e'⟩ | ⟨q, hq, e'⟩
        · have e2 : deriveN (tapeOf τ) a i = deriveN (tapeOf τ') m i' := e.symm.trans e'
          rw [← deriveN_tape_off τ τ' m agree a ha] at e2
          have := deriveN_inj2 (tapeOf τ') (tapeOf τ') a m i i' i.isLt i'.isLt e2
          exact ha (hg' a m this.2)
        · have := congrArg List.length (e.symm.trans e')
          rw [deriveN_length, LA_length] at this
          omega
    have nh : ¬ InH τ x := by
      rintro ⟨a, p, hp, e⟩
      by_cases ha : a = m
      · subst ha
        exact nH ⟨p, hp, e⟩
      · rcases hc with ⟨i', e'⟩ | ⟨q, hq, e'⟩
        · have := congrArg List.length (e.symm.trans e')
          rw [LA_length, deriveN_length] at this
          omega
        · have e3 := LA_injective (e.symm.trans e')
          have v1 : (tauEquiv n τ').2 (finProdFinEquiv (a, p)) =
              (tauEquiv n τ').2 (finProdFinEquiv (m, q)) := by
            rw [vals_eq, vals_eq, agree a ha]
            exact e3
          have := congrArg Prod.fst (finProdFinEquiv.injective (inj' v1))
          exact ha this
    exact Kst_off τ (labsOf lb) H x nd nh
  · rw [if_neg hc]
    obtain ⟨nD', nH'⟩ := not_or.mp hc
    by_cases hd : InD τ x
    · obtain ⟨a, i, e⟩ := hd
      have ha : a ≠ m := fun h => nD (by subst h; exact ⟨i, e⟩)
      have lhs : Kl τ H lb x = (τ a).2 i := by
        show Kst τ (labsOf lb) H x = _
        rw [e]
        exact Kst_derivation τ hg inj _ H a i
      have e' : x = deriveN (tapeOf τ') a i := by
        rw [e, deriveN_tape_off τ τ' m agree a ha]
      have rhs : Kl τ' H lb' x = (τ' a).2 i := by
        show Kst τ' (labsOf lb') H x = _
        rw [e']
        exact Kst_derivation τ' hg' inj' _ H a i
      rw [lhs, rhs, agree a ha]
    · by_cases hh : InH τ x
      · obtain ⟨a, p, hp, e⟩ := hh
        have ha : a ≠ m := fun h => nH (by subst h; exact ⟨p, hp, e⟩)
        have lhs : Kl τ H lb x = lb a ⟨p.val - 2, by
            have : p.val < 262144 := p.isLt
            omega⟩ := by
          show Kst τ (labsOf lb) H x = _
          rw [e, leaf_label_staged τ hg inj (labsOf lb) H a p hp, labsOf_hidden]
        have e' : x = LA ((τ' a).2 p) := by
          rw [e, agree a ha]
        have rhs : Kl τ' H lb' x = lb' a ⟨p.val - 2, by
            have : p.val < 262144 := p.isLt
            omega⟩ := by
          show Kst τ' (labsOf lb') H x = _
          rw [e', leaf_label_staged τ' hg' inj' (labsOf lb') H a p hp, labsOf_hidden]
        rw [lhs, rhs, agl a ha]
      · have lhs := Kst_off τ (labsOf lb) H x hd hh
        have nd' : ¬ InD τ' x := by
          rintro ⟨a, i, e⟩
          by_cases ha : a = m
          · subst ha
            exact nD' ⟨i, e⟩
          · exact hd ⟨a, i, by rw [e, deriveN_tape_off τ τ' m agree a ha]⟩
        have nh' : ¬ InH τ' x := by
          rintro ⟨a, p, hp, e⟩
          by_cases ha : a = m
          · subst ha
            exact nH' ⟨p, hp, e⟩
          · exact hh ⟨a, p, hp, by rw [e, agree a ha]⟩
        exact lhs.trans (Kst_off τ' (labsOf lb') H x nd' nh').symm

/-- On distinct seeds and injective salts, `TouchLab` forces the reference view to contain
a derivation or hidden-leaf address of call `m`. -/
theorem touch_to_ref (C : CampN n) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (m : Fin n) (τ : Fin n → Coord) (hg : GoodTape n (tapeOf τ))
    (inj : Function.Injective (tauEquiv n τ).2) (lb : Fin n → Fin 262142 → State)
    (touch : TouchLab C τ H m lb) :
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
  obtain ⟨e, he, p, hp, ep⟩ := touch
  rw [← veq, vv] at he
  exact (hn e he).2 ⟨p, hp, ep⟩

end Ref

/-! ### The mass -/

section Mass
variable {n : Nat}

/-- For fixed labels and fixed other coordinates, `TouchLab` on distinct seeds and
injective salts has mass at most `(Q + 262142 Q) / 2^256` over the coordinate of call `m`. -/
theorem touch_fixed_lb (C : CampN n) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (m : Fin n) (Q : Nat)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State), (viewN t H' C m.val).1.length ≤ Q)
    (lb : Fin n → Fin 262142 → State) :
    mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
          TouchLab C τ H m lb then (1 : ℚ) else 0) ≤
      ((Q : ℚ) + (Q : ℚ) * 262142) / (2 : ℚ)^256 := by
  let G : (List (Bytes × State) × List VisitTrace.Origin) → Coord → ℚ := fun W c =>
    if (∃ e ∈ W.1, ∃ i : Fin KK, e.1 = deriveN (fun _ => c.1) m.val i) ∨
       (∃ e ∈ W.1, ∃ p : Fin KK, 2 ≤ p.val ∧ e.1 = LA (c.2 p)) then 1 else 0
  have pt : ∀ τ : Fin n → Coord,
      (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
          TouchLab C τ H m lb then (1 : ℚ) else 0) ≤ G (Wst C H m τ lb) (τ m) := by
    intro τ
    by_cases h : GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
        TouchLab C τ H m lb
    · rw [if_pos h]
      obtain ⟨e, he, hh⟩ := touch_to_ref C D H m τ h.1 h.2.1 lb h.2.2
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

/-- The charge of `TouchLab` for call `m`: averaged over the coordinates and the label
blocks, the mass of "distinct seeds, injective salts, and the view before call `m` reads a
hidden-leaf address of call `m`" is at most `(Q + 262142 Q) / 2^256`, where `Q` bounds the
number of log entries (every origin) before call `m`. -/
theorem touch_mass (C : CampN n) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (m : Fin n) (Q : Nat)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State), (viewN t H' C m.val).1.length ≤ Q) :
    mean (fun τ : Fin n → Coord => mean (fun lb : Fin n → Fin 262142 → State =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
          TouchLab C τ H m lb then (1 : ℚ) else 0)) ≤
      ((Q : ℚ) + (Q : ℚ) * 262142) / (2 : ℚ)^256 := by
  rw [mean_comm]
  calc _ ≤ mean (fun _ : Fin n → Fin 262142 → State =>
          ((Q : ℚ) + (Q : ℚ) * 262142) / (2 : ℚ)^256) :=
        FS.mean_mono (fun lb => touch_fixed_lb C D H m Q budget lb)
    _ = _ := mean_const _

/-- Summed over the calls with per-call budgets. -/
theorem touch_any (C : CampN n) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (Qv : Nat → Nat)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Qv m) :
    mean (fun τ : Fin n → Coord => mean (fun lb : Fin n → Fin 262142 → State =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
          (∃ m : Fin n, TouchLab C τ H m lb) then (1 : ℚ) else 0)) ≤
      ∑ m : Fin n, ((Qv m : ℚ) + (Qv m : ℚ) * 262142) / (2 : ℚ)^256 := by
  have sub : ∀ (τ : Fin n → Coord) (lb : Fin n → Fin 262142 → State),
      (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
          (∃ m : Fin n, TouchLab C τ H m lb) then (1 : ℚ) else 0) ≤
      ∑ m : Fin n, (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
          TouchLab C τ H m lb then (1 : ℚ) else 0) := by
    intro τ lb
    by_cases h : GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
        (∃ m : Fin n, TouchLab C τ H m lb)
    · obtain ⟨hg, hi, m, hm⟩ := h
      rw [if_pos ⟨hg, hi, m, hm⟩]
      have one : (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
          TouchLab C τ H m lb then (1 : ℚ) else 0) ≤
          ∑ m' : Fin n, (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
          TouchLab C τ H m' lb then (1 : ℚ) else 0) :=
        Finset.single_le_sum (f := fun m' : Fin n =>
          (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
            TouchLab C τ H m' lb then (1 : ℚ) else 0))
          (fun _ _ => by split <;> norm_num) (Finset.mem_univ m)
      rw [if_pos ⟨hg, hi, hm⟩] at one
      exact one
    · rw [if_neg h]
      exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
  have msum : ∀ τ : Fin n → Coord, mean (fun lb : Fin n → Fin 262142 → State =>
      ∑ m : Fin n, (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
          TouchLab C τ H m lb then (1 : ℚ) else 0)) =
      ∑ m : Fin n, mean (fun lb : Fin n → Fin 262142 → State =>
        (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
          TouchLab C τ H m lb then (1 : ℚ) else 0)) := by
    intro τ
    simp only [mean, Finset.sum_div]
    rw [Finset.sum_comm]
  have msum2 : mean (fun τ : Fin n → Coord => ∑ m : Fin n, mean (fun lb : Fin n → Fin 262142 → State =>
        (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
          TouchLab C τ H m lb then (1 : ℚ) else 0))) =
      ∑ m : Fin n, mean (fun τ : Fin n → Coord => mean (fun lb : Fin n → Fin 262142 → State =>
        (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
          TouchLab C τ H m lb then (1 : ℚ) else 0))) := by
    simp only [mean, Finset.sum_div]
    rw [Finset.sum_comm]
  calc _ ≤ mean (fun τ : Fin n → Coord => mean (fun lb : Fin n → Fin 262142 → State =>
          ∑ m : Fin n, (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
            TouchLab C τ H m lb then (1 : ℚ) else 0))) :=
        FS.mean_mono (fun τ => FS.mean_mono (fun lb => sub τ lb))
    _ = mean (fun τ : Fin n → Coord => ∑ m : Fin n, mean (fun lb : Fin n → Fin 262142 → State =>
          (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
            TouchLab C τ H m lb then (1 : ℚ) else 0))) := mean_congr msum
    _ = _ := msum2
    _ ≤ _ := Finset.sum_le_sum (fun m _ =>
        touch_mass C D H m (Qv m) (fun H' t => budget H' t m m.isLt))

/-- The same on round 197's flat label carrier. -/
theorem touch_any_flat (C : CampN n) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (Qv : Nat → Nat)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Qv m) :
    mean (fun τ : Fin n → Coord => mean (fun labels : Fin (Bc n) → State =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
          (∃ m : Fin n, ∃ e ∈ (viewN (tapeOf τ) (Kst τ labels H) C m.val).1,
            ∃ p : Fin KK, 2 ≤ p.val ∧ e.1 = LA ((τ m).2 p)) then (1 : ℚ) else 0)) ≤
      ∑ m : Fin n, ((Qv m : ℚ) + (Qv m : ℚ) * 262142) / (2 : ℚ)^256 := by
  refine le_trans (le_of_eq ?_) (touch_any C D H Qv budget)
  apply mean_congr
  intro τ
  rw [← mean_equiv (labEquiv n) (fun labels : Fin (Bc n) → State =>
    if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
        (∃ m : Fin n, ∃ e ∈ (viewN (tapeOf τ) (Kst τ labels H) C m.val).1,
          ∃ p : Fin KK, 2 ≤ p.val ∧ e.1 = LA ((τ m).2 p)) then (1 : ℚ) else 0)]
  apply mean_congr
  intro lb
  exact if_congr Iff.rfl rfl rfl

end Mass

#print axioms hid_guess
#print axioms coord_guess
#print axioms Pm_update
#print axioms cstar_update
#print axioms tauStar_update
#print axioms tauStar_spec
#print axioms Wst_update
#print axioms hidAddr_eq
#print axioms Kst_off
#print axioms Kst_ref
#print axioms touch_to_ref
#print axioms touch_fixed_lb
#print axioms touch_mass
#print axioms touch_any
#print axioms touch_any_flat
end AspisRR.Round199
end
