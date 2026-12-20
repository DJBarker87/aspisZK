import Reference
import P7.Spend
noncomputable section
namespace V2.Redirect
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
attribute [local irreducible] blockRowM partialRound full external

private theorem roundLow (r : ℕ) {s : State} {u : F} (hs : low s) (hu : u ∈ small) :
    low (partialRound r s u) := by
  choose f eq using (show ∀ i, ∃ x : M, algebraMap M F x = s i from hs)
  obtain ⟨v, rfl⟩ := hu
  rw [← show liftState f = s from funext eq]
  exact fun c => ⟨_, partialRoundM_map r f v c⟩

private theorem quadCells (r : ℕ) (z : State) (hz : low z) (ok : pack (quad r z).2 0 = 0) :
    ∀ i : Fin 4, (quad r z).2 i.val = 0 := by
  have u := roundLow r hz (hz 0)
  have v := roundLow (r+1) u (hz 24)
  have w := roundLow (r+2) v (hz 25)
  intro j
  simpa only [mul_zero, zero_add] using Payment.unpack _ 0 (by
    intro i
    fin_cases i
    · exact small.sub_mem (hz 24) (u 0)
    · exact small.sub_mem (hz 25) (v 0)
    · exact small.sub_mem (hz 26) (w 0)
    · exact small.zero_mem) ok j

private theorem quadSame (r : ℕ) {z y : State} (eq : ∀ i < 24, z i = y i)
    (az : ∀ i : Fin 4, (quad r z).2 i.val = 0)
    (ay : ∀ i : Fin 4, (quad r y).2 i.val = 0) :
    ∀ i < 24, (quad r z).1 i = (quad r y).1 i := by
  have u := pr_congr r eq (eq 0 (by decide))
  have a := (sub_eq_zero.mp (az 0)).trans ((u 0 (by decide)).trans (sub_eq_zero.mp (ay 0)).symm)
  have v := pr_congr (r+1) u a
  have b := (sub_eq_zero.mp (az 1)).trans ((v 0 (by decide)).trans (sub_eq_zero.mp (ay 1)).symm)
  have w := pr_congr (r+2) v b
  have c := (sub_eq_zero.mp (az 2)).trans ((w 0 (by decide)).trans (sub_eq_zero.mp (ay 2)).symm)
  exact pr_congr (r+3) w c

private theorem stepSame (r : ℕ) {z y x t : State} (hz : low z)
    (eq : ∀ i < 24, z i = y i) (flip : r = 0 → ∀ i < 14, x i = t i)
    (a : pack (step r z x).2 0 = 0) (b : ∀ i : Fin 4, (step r y t).2 i.val = 0) :
    ∀ i < 24, (step r z x).1 i = (step r y t).1 i := by
  unfold step at *
  split_ifs at * with h0 h1 h5 h8
  · refine fl_congr _ (fl_congr _ (ext_congr fun i hi => ?_))
    split
    · rw [eq _ hi, flip h0 _ (by assumption)]
    · exact eq i hi
  · exact fl_congr _ (fl_congr _ eq)
  · exact quadSame _ eq (quadCells _ z hz a) b
  · have u := pr_congr (16 + 2*(r-6)) eq (eq 0 (by decide))
    exact pr_congr _ u (u 0 (by decide))
  · exact fl_congr _ (fl_congr _ eq)

theorem unpackSame {z y : State} (hz : low z) (hy : low y)
    (eq : ∀ g < 6, pack z g = pack y g) : ∀ c < 24, z c = y c := by
  intro c hc
  let g := c / 4
  have zero : pack (fun i => z i - y i) g = 0 := by
    unfold pack
    simp only [mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (eq g (by unfold g; omega))
  have h := Payment.unpack _ _ (fun i => small.sub_mem (hz _) (hy _)) zero ⟨c%4, by omega⟩
  dsimp only at h
  rw [show 4*g + c%4 = c by unfold g; omega] at h
  exact sub_eq_zero.mp h

variable {s : Statement} {D : Geometry M F G} {a : Witness M}
local notation "v" => cell (ordered D a)

/-- On each active permutation the first 24 cells are determined by the
    initial state and the 14 absorbed words, including on the four rows
    with three intermediate fifth powers. -/
theorem block (h : Valid (relation s D) a) (b : ℕ) (hb : b < 57)
    (init msg : StateM) (hi : ∀ c < 24, v (16*b) c = liftState init c)
    (ha : ∀ c < 14, v ((16*b) ^^^ 12) c = liftState msg c) :
    ∀ j ≤ 11, ∀ c < 24, v (16*b+j) c = liftState (blockState init msg j) c := by
  intro j hj
  induction j with
  | zero => rw [blockState_zero]; exact hi
  | succ j ih =>
    let r := 16*b+j
    have hr : r < 1024 := by unfold r; omega
    have row (g : ℕ) (hg : g < 7) :
        (if g < 6 then pack (v (r+1)) g - pack (step j (v r) (v (r ^^^ 12))).1 g
          else pack (step j (v r) (v (r ^^^ 12))).2 0) = 0 := by
      have z := h.1 (number.symm ⟨r,hr⟩) ⟨g,hg.trans (by decide)⟩
      simp only [relation, lanes, Equiv.apply_symm_apply, ite_eq_left hg, poseidon,
        show r / 16 = b by unfold r; omega, show r % 16 = j by unfold r; omega,
        ite_eq_left (And.intro hb (show j < 11 by omega))] at z
      exact z
    obtain ⟨next, aux⟩ := reference init msg j (by omega)
    have eq := stepSame j (smallCells D a r)
      (fun c hc => (ih (by omega) c hc).trans (congrArg (algebraMap M F)
        (blockRowM_lt24 init msg j (by omega) c hc)).symm)
      (x := v (r ^^^ 12)) (t := liftState (blockRowM init msg (j ^^^ 12)))
      (by
        intro hj0 c hc
        subst j
        rw [show (0 : ℕ) ^^^ 12 = 12 by decide]
        exact (ha c hc).trans (by simp [liftState, blockRowM, show c < 24 by omega]))
      (row 6 (by decide)) aux
    apply unpackSame (smallCells D a (r+1)) (fun i => ⟨_,rfl⟩)
    intro g hg
    have z := row g (by omega)
    rw [ite_eq_left hg] at z
    refine (sub_eq_zero.mp z).trans ?_
    unfold pack
    exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·)
      ((eq (4*g+i.val) (by omega)).trans (next _ (by omega)))

#print axioms block
end V2.Redirect
