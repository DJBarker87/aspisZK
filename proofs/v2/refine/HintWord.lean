import SourceNodes

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
set_option maxRecDepth 4096

open AspisV2.aspis_core.field

def hintCall (d : U32) (b : Slice U8) :=
  checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call
    () (d,b)

theorem folded_node (x : U32) (hx : CanonM31 x) :
    ∃ a b c, M31.mul x x = Result.ok a ∧ M31.double a = Result.ok b ∧
      M31.sub b M31.ONE = Result.ok c ∧ CanonM31 c ∧ absM31 c = 2 * absM31 x ^ 2 - 1 := by
  obtain ⟨a,ea,ca,va⟩ := m31_mul_refines x x hx hx
  obtain ⟨b,eb,cb,vb⟩ := m31_double_refines a ca
  obtain ⟨c,ec,cc,vc⟩ := m31_sub_refines b M31.ONE cb (by unfold CanonM31 M31.ONE; decide)
  have one : absM31 M31.ONE = 1 := by simp [absM31,M31.ONE]
  exact ⟨a,b,c,ea,eb,ec,cc,by rw [vc,vb,va,one,two_mul,pow_two]⟩

theorem limb_one {x : U32} (h : CanonM31 x) : x = M31.ONE ↔ absM31 x = 1 := by
  constructor
  · rintro rfl; simp [absM31,M31.ONE]
  · intro eq
    apply UScalar.eq_of_val_eq
    have val := congrArg ZMod.val eq
    rw [absM31,ZMod.val_natCast,Nat.mod_eq_of_lt h,ZMod.val_one] at val
    simpa [M31.ONE] using val

theorem hint_word (d : U32) (hd : CanonM31 d) (b : Slice U8) (len : b.val.length = 4) :
    let v := Payload.word (bytes b.val) 0
    (∃ u, hintCall d b = Result.ok (.Ok u)) ↔ v < V2.Sound.p ∧ (v : M) * absM31 d = 1 := by
  intro v
  let a : Array U8 4#usize := Array.from b.val (by simp [len])
  have arr : core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 b =
      Result.ok (.Ok a) := by simp [core.array.TryFromArrayCopySlice.try_from,Slice.length,len,a]
  let i := core.num.U32.from_le_bytes a
  have val : i.val = v := by rw [show i = _ from rfl,codec_u32_from_le_bytes]; simp [a,v]
  have run : hintCall d b = (do
      let r ← core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 b
      let r1 ← core.result.Result.map_err
        checked_geometry_f5.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError r ()
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue w =>
        let j ← lift (core.num.U32.from_le_bytes w)
        if j ≥ aspis_core.field.P then Result.ok (core.result.Result.Err verifier.Error.Query)
        else
          let z ← M31.mul j d
          let ne ← core.cmp.PartialEq.ne.trait_default M31.Insts.CoreCmpPartialEqM31 z M31.ONE
          if ne then Result.ok (core.result.Result.Err verifier.Error.Query) else Result.ok (.Ok j)
      | core.ops.control_flow.ControlFlow.Break res =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual M31
          (core.convert.FromSame verifier.Error) res) := rfl
  rw [run,arr]
  simp only [bind_ok,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    bind_lift,ge_iff_le,UScalar.le_equiv,emitted_P_val]
  change (∃ u, (if V2.Sound.p ≤ i.val then Result.ok (core.result.Result.Err verifier.Error.Query)
      else do
        let z ← M31.mul i d
        let ne ← core.cmp.PartialEq.ne.trait_default M31.Insts.CoreCmpPartialEqM31 z M31.ONE
        if ne then Result.ok (core.result.Result.Err verifier.Error.Query) else Result.ok (core.result.Result.Ok i)) =
        Result.ok (core.result.Result.Ok u)) ↔ _
  rw [val]
  by_cases small : v < V2.Sound.p
  · obtain ⟨z,ez,hz,eq⟩ := m31_mul_refines i d (by rwa [CanonM31,val]) hd
    have same : z = M31.ONE ↔ (v : M) * absM31 d = 1 := by rw [limb_one hz,eq,absM31,val]
    simp [small,not_le.mpr small,ez,core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default,M31.Insts.CoreCmpPartialEqM31.eq]
    rw [← same,UScalar.eq_equiv]
    split <;> rename_i hz' <;> simp [hz']
  · simp [small,le_of_not_gt small]

#print axioms folded_node
#print axioms limb_one
#print axioms hint_word
end
end V2.Refine.OnlineProof
