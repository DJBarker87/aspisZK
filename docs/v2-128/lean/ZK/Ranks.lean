import ZK.Uniform
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod

noncomputable section
namespace V2.ZK
open PMF LinearMap Module
open scoped Classical

abbrev V (K : Type) (n : ℕ) := Fin n → K

/-- The common 221 directions suffice simultaneously in all 27 columns.
    Other coins may be fixed and included in the offset. -/
theorem traces {M : Type} [Field M] [Fintype M]
    (A : Fin 27 → V M 221 →ₗ[M] V M 119)
    (rank119 : ∀ i, finrank M (range (A i)) = 119) (b : Fin 27 → V M 119) :
    (uniformOfFintype (Fin 27 → V M 221)).map (fun x i => A i (x i) + b i) =
      uniformOfFintype (Fin 27 → V M 119) := by
  let L := LinearMap.pi fun i => (A i).comp (LinearMap.proj i)
  have onto (i) : Function.Surjective (A i) := by
    apply range_eq_top.mp
    apply Submodule.eq_of_le_of_finrank_eq le_top
    simp [rank119, V]
  have h : Function.Surjective L := by
    intro y
    choose x hx using fun i => onto i (y i)
    exact ⟨x, funext hx⟩
  exact affine_uniform L h b

/-- The 45 independent equations define the allowed helper outputs. -/
theorem helper {G : Type} [Field G] (H : V G 817 →ₗ[G] V G 254)
    (allowed : Submodule G (V G 254)) (valid : range H ≤ allowed)
    (rank209 : finrank G (range H) = 209) (upper : finrank G allowed ≤ 209) :
    range H = allowed :=
  Submodule.eq_of_le_of_finrank_le valid (upper.trans_eq rank209.symm)

section
variable {F Y : Type} [Field F] [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]

/-- If the selected coordinates add at most one dimension and T detects
    that dimension, every change with T = 0 can be made on spares. -/
theorem cancel (S R : Submodule F Y) (T : Y →ₗ[F] F) (sub : S ≤ R)
    (zero : S ≤ ker T) (unit : ∃ y ∈ R, T y ≠ 0)
    (rank : finrank F R ≤ finrank F S + 1) : R ⊓ ker T = S := by
  obtain ⟨y, hy, ht⟩ := unit
  have strict : R ⊓ ker T < R :=
    lt_of_le_not_ge inf_le_left (fun h => ht (h hy).2)
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le (le_inf sub zero)
  have := Submodule.finrank_lt_finrank_of_lt strict
  omega

theorem spareD (D : V F 744 →ₗ[F] V F 416) (allD : V F 1024 →ₗ[F] V F 416)
    (T : V F 416 →ₗ[F] F) (sub : range D ≤ range allD) (zero : range D ≤ ker T)
    (unit : ∃ y ∈ range allD, T y ≠ 0)
    (rank319 : finrank F (range D) = 319) (upper : finrank F (range allD) ≤ 320) :
    range allD ⊓ ker T = range D :=
  cancel _ _ T sub zero unit (by omega)

end

/-- Columns of O in the order spare, selected, active. The ranks include
    the three inactive sums before restricting the coins to their kernel. -/
structure Blocks (F : Type) [Field F] where
  spare : V F 2378 →ₗ[F] V F 600
  selected : V F 280 →ₗ[F] V F 600
  active : V F 414 →ₗ[F] V F 600

namespace Blocks
variable {F : Type} [Field F] (O : Blocks F)

def random := O.spare.coprod O.selected
def whole := O.random.coprod O.active

def Pass : Prop :=
  finrank F (range O.random) = finrank F (range O.spare) + 1 ∧
  finrank F (range O.whole) = finrank F (range O.random)

theorem pass_of_ranks (s : finrank F (range O.spare) = 509)
    (r : finrank F (range O.random) = 510) (w : finrank F (range O.whole) = 510) :
    O.Pass := ⟨by rw [r, s], w.trans r.symm⟩

theorem cancellations (h : O.Pass) (T : V F 600 →ₗ[F] F)
    (zero : range O.spare ≤ ker T) (unit : ∃ y ∈ range O.random, T y ≠ 0) :
    range O.whole = range O.random ∧ range O.random ⊓ ker T = range O.spare := by
  constructor
  · exact (Submodule.eq_of_le_of_finrank_eq
      (show range O.random ≤ range O.whole by rw [whole, range_coprod]; exact le_sup_left)
      h.2.symm).symm
  · apply cancel _ _ T _ zero unit h.1.le
    rw [random, range_coprod]
    exact le_sup_left

def balanced (B : V F 600 →ₗ[F] V F 3) := ker (B.comp O.random)
def openings (B : V F 600 →ₗ[F] V F 3) := O.random.domRestrict (O.balanced B)

theorem absorb (h : O.Pass) (B : V F 600 →ₗ[F] V F 3)
    (b : V F 600) (hb : b ∈ range O.whole) (hz : B b = 0) :
    b ∈ range (O.openings B) := by
  have eq := Submodule.eq_of_le_of_finrank_eq
    (show range O.random ≤ range O.whole by rw [whole, range_coprod]; exact le_sup_left)
    h.2.symm
  rw [← eq] at hb
  obtain ⟨x, rfl⟩ := hb
  exact ⟨⟨x, hz⟩, rfl⟩

end Blocks

/-- Randomise the positive-degree coefficients while holding the openings
    fixed. The eventual terminal constraint can depend nonlinearly on both. -/
theorem simulate {F X Y C : Type} [Field F] [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] [AddCommGroup C] [Module F C] [Fintype X] [Fintype C]
    (A : X →ₗ[F] Y) (L : X →ₗ[F] C) (b : Y) (c : C)
    (hb : b ∈ range A) (free : ∀ z, ∃ x, A x = 0 ∧ L x = z) :
    (uniformOfFintype X).map (fun x => (A x + b, L x + c)) =
      (uniformOfFintype X).bind (fun x =>
        (uniformOfFintype C).map (fun z => (A x, z))) := by
  have each (z : C) :
      (uniformOfFintype X).map (fun x => (A x + b, L x + c)) =
      (uniformOfFintype X).map (fun x => (A x, z + L x)) := by
    obtain ⟨u, hu⟩ := hb
    obtain ⟨v, hv, hv'⟩ := free (c - z - L u)
    have mem : (b, c) - ((0 : Y), z) ∈ range (A.prod L) := by
      refine ⟨v + u, ?_⟩
      simp [map_add, hu, hv, hv']
    simpa [add_comm z] using shift (A.prod L) (b, c) (0, z) mem
  let f := fun (z : C) (x : X) => PMF.pure (A x, z + L x)
  rw [← bind_const (uniformOfFintype C)
    ((uniformOfFintype X).map (fun x => (A x + b, L x + c)))]
  have pair (x : X) : (uniformOfFintype C).bind (fun z => f z x) =
      (uniformOfFintype C).map (fun z => (A x, z)) := by
    have h := affine_uniform (LinearMap.id : C →ₗ[F] C) (fun z => ⟨z, rfl⟩) (L x)
    exact (map_comp _ _ (fun z => (A x, z))).symm.trans
      (congrArg (PMF.map (fun z => (A x, z))) h)
  exact (congrArg (PMF.bind (uniformOfFintype C)) (funext each)).trans
    ((bind_comm (uniformOfFintype C) (uniformOfFintype X) f).trans
      (congrArg (PMF.bind _) (funext pair)))

/-- A full-rank variation along 270 opening-preserving directions suffices.
    The simulator uses dummy balanced coins and fresh uniform coefficients.
    The public continuation may include independent salts and oracle labels. -/
theorem passing_view {F View : Type} [Field F] [Fintype F]
    (O : Blocks F) (h : O.Pass) (B : V F 600 →ₗ[F] V F 3)
    (b : V F 600) (hb : b ∈ range O.whole) (hz : B b = 0)
    (L : O.balanced B →ₗ[F] V F 270) (c : V F 270)
    (directions : V F 270 →ₗ[F] O.balanced B)
    (fixed : ∀ u, O.openings B (directions u) = 0)
    (rank270 : finrank F (range (L.comp directions)) = 270)
    (finish : V F 600 × V F 270 → PMF View) :
    ((uniformOfFintype (O.balanced B)).map
      (fun x => (O.openings B x + b, L x + c))).bind finish =
    ((uniformOfFintype (O.balanced B)).bind (fun x =>
      (uniformOfFintype (V F 270)).map (fun z => (O.openings B x, z)))).bind finish := by
  have onto : Function.Surjective (L.comp directions) := by
    apply range_eq_top.mp
    apply Submodule.eq_of_le_of_finrank_eq le_top
    simp [rank270, V]
  apply congrArg (fun p : PMF (V F 600 × V F 270) => p.bind finish)
  apply simulate _ _ _ _ (O.absorb h B b hb hz)
  intro z
  obtain ⟨u, hu⟩ := onto z
  exact ⟨directions u, fixed u, hu⟩

#print axioms traces
#print axioms helper
#print axioms cancel
#print axioms spareD
#print axioms Blocks.pass_of_ranks
#print axioms Blocks.cancellations
#print axioms Blocks.absorb
#print axioms simulate
#print axioms passing_view
end V2.ZK
