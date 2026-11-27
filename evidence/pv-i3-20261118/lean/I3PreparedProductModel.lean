import I3PreparedChannels
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase I3SumProducts
open scoped BigOperators

def preparedChannelDot (v : Nat → QM31Exact) (right : Array aspis_core.field.QM31 3#usize)
    (n r c : Nat) : M31Exact :=
  ∑ k ∈ Finset.range n, exactCMChannel (exactQMComponent (v k) r) c*exactInputChannel right[k]! r c

def PreparedOuterInvariant (sums : Array (Array U64 3#usize) 3#usize) (v : Nat → QM31Exact)
    (right : Array aspis_core.field.QM31 3#usize) (n : Nat) : Prop :=
  ∀ r, r < 3 → ∀ c, c < 3 → (matrixCell sums r c).val ≤ n*channelProductBound ∧
    ((matrixCell sums r c).val : M31Exact)=preparedChannelDot v right n r c

theorem preparedChannelDot_succ (v : Nat → QM31Exact) (right : Array aspis_core.field.QM31 3#usize)
    (n r c : Nat) : preparedChannelDot v right (n+1) r c=preparedChannelDot v right n r c+
      exactCMChannel (exactQMComponent (v n) r) c*exactInputChannel right[n]! r c :=
  Finset.sum_range_succ _ _

theorem reconstruct_channels_add (a b : Nat → Nat → M31Exact) :
    reconstructExactChannels (fun r c => a r c+b r c)=reconstructExactChannels a+reconstructExactChannels b := by
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
    simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add] <;>
    simp [reconstructExactChannels,qm31R] <;> ring

theorem reconstruct_channels_zero : reconstructExactChannels (fun _ _ => 0)=0 := by
  ext <;> simp [reconstructExactChannels,qm31R]

theorem reconstruct_channel_product (a b : QM31Exact) : reconstructExactChannels
    (fun r c => exactCMChannel (exactQMComponent a r) c*exactCMChannel (exactQMComponent b r) c)=a*b := by
  ext <;> simp [reconstructExactChannels,exactCMChannel,exactQMComponent,qm31R,
    QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> ring

theorem reconstruct_prepared_dot (v : Nat → QM31Exact) (right : Array aspis_core.field.QM31 3#usize)
    (n : Nat) : reconstructExactChannels (preparedChannelDot v right n)=
      ∑ k ∈ Finset.range n, v k*absQM31 right[k]! := by
  induction n with
  | zero =>
    have e : preparedChannelDot v right 0=(fun _ _ => 0) := by
      funext r c
      simp [preparedChannelDot]
    rw [e,reconstruct_channels_zero]
    simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    have en : preparedChannelDot v right (n+1)=fun r c => preparedChannelDot v right n r c+
      exactCMChannel (exactQMComponent (v n) r) c*exactInputChannel right[n]! r c := by
      funext r c
      exact preparedChannelDot_succ v right n r c
    rw [en,reconstruct_channels_add,ih]
    congr 1
    exact reconstruct_channel_product _ _

#print axioms reconstruct_channel_product
#print axioms reconstruct_prepared_dot
end I3
