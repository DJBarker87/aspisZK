import I3ArrayMapLawS7
import R2LGuards2Transcript
import R2LFacts2Queries
import Pin3ConFieldTotal
import R2LInhab2Std
import I3StdMapPointwise

/-!
# Fix32RowDerivations — Deriving All Array-Map Rows From the Owner-Adopted `arrayMapProver`

The owner adopted `AspisContracts.CoreArraySliceOps.arrayMapProver` verbatim on 1 December 2026
(`evidence/v2carry-20261127/OWNER-ROWS-S7.md` Row S7-1, owner reply `"ys to tesxtsz"`,
`I3ArrayMapLawS7.lean:20-25`).

From that single adopted row, this module proves the array-map rows previously carried as
separate hypotheses in `Fix31Rel*` (eliminating `hmap`, `hmapQ`, and `mapRow` from the release
theorem statements):
1. `stdArrayMapTotal_of_arrayMapProver : arrayMapProver → Pin3Con.StdArrayMapTotal`
2. `stdArrayMapPointwise19_of_arrayMapProver : arrayMapProver → I3.StdArrayMapPointwise19`
3. `stdArrayMapPure_of_arrayMapProver : arrayMapProver → PTOP.R2L.Inhab2.StdArrayMapPure`
4. `arrayMapQueryWords8_of_arrayMapProver : arrayMapProver → PTOP.R2L.Facts.ArrayMapQueryWords8`

Also records the definitional equality `optionTryBranchSome_iff_stdOptionTryBranch` between
`PTOP.R2L.C.OptionTryBranchSome` and `PTOP.R2L.Inhab2.StdOptionTryBranch` (`StdRows3.optBranch`,
adopted 2 December 2026).

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section
namespace PTOP.R2L.Fix32

open Aeneas Aeneas.Std Result ProverAspis

/-! ## 1. `mapListProver` Induction Lemmas -/

private theorem mapListProver_of_total {T F U : Type} [Inhabited T] [Inhabited U]
    (inst : core.ops.function.FnMut F T U) (state : F) (f : T → Result U)
    (hpure : ∀ a, inst.call_mut state a = (do let b ← f a; ok (b, state))) :
    ∀ (l : List T), (∀ j : Fin l.length, ∃ y, f l[j.val]! = ok y) →
      ∃ ys : List U,
        AspisContracts.CoreArraySliceOps.mapListProver inst l state = ok (ys, state) ∧
        ys.length = l.length ∧
        ∀ j : Fin l.length, f l[j.val]! = ok ys[j.val]!
  | [], _ => ⟨[], rfl, rfl, fun j => absurd j.isLt (Nat.not_lt_zero _)⟩
  | a :: rest, htot => by
      obtain ⟨y, hy⟩ := htot ⟨0, Nat.zero_lt_succ _⟩
      have hy' : f a = ok y := by simpa using hy
      have htot_rest : ∀ j : Fin rest.length, ∃ y', f rest[j.val]! = ok y' := fun j => by
        simpa using htot ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      obtain ⟨ys, hys, hlen, hidx⟩ := mapListProver_of_total inst state f hpure rest htot_rest
      refine ⟨y :: ys, ?_, by simp [hlen], ?_⟩
      · simp only [AspisContracts.CoreArraySliceOps.mapListProver, hpure a, hy', Aeneas.Std.bind_ok]
        change (do let (ys, f'') ← AspisContracts.CoreArraySliceOps.mapListProver inst rest state
                   ok (y :: ys, f'')) = ok (y :: ys, state)
        rw [hys]; simp [Aeneas.Std.bind_ok]
      · intro j
        cases hj : j.val with
        | zero => simpa [hj] using hy'
        | succ k =>
          have hk : k < rest.length := by have := j.isLt; simp only [List.length_cons] at this; omega
          simpa [hj] using hidx ⟨k, hk⟩

private theorem mapListProver_pointwise {T F U : Type} [Inhabited T] [Inhabited U]
    (inst : core.ops.function.FnMut F T U) (state : F) (f : T → Result U)
    (hpure : ∀ a, inst.call_mut state a = (do let b ← f a; ok (b, state))) :
    ∀ (l : List T) (ys : List U) (st' : F),
      AspisContracts.CoreArraySliceOps.mapListProver inst l state = ok (ys, st') →
      ys.length = l.length ∧ ∀ j : Fin l.length, f l[j.val]! = ok ys[j.val]!
  | [], ys, st', h => by
      simp only [AspisContracts.CoreArraySliceOps.mapListProver] at h
      have hinj := Result.ok_injective h
      cases hinj
      exact ⟨rfl, fun j => absurd j.isLt (Nat.not_lt_zero _)⟩
  | a :: rest, ys, st', h => by
      simp only [AspisContracts.CoreArraySliceOps.mapListProver, hpure a] at h
      obtain ⟨⟨y, st1⟩, hcall, hrest⟩ := I1.bind_returns _ _ _ h
      obtain ⟨b, hb, hpair⟩ := I1.bind_returns _ _ _ hcall
      have hinj1 := Result.ok_injective hpair
      cases hinj1
      obtain ⟨⟨ys1, st2⟩, hml, hfinal⟩ := I1.bind_returns _ _ _ hrest
      have hinj2 := Result.ok_injective hfinal
      cases hinj2
      obtain ⟨hlen, hidx⟩ := mapListProver_pointwise inst state f hpure rest ys1 st' hml
      refine ⟨by simp [hlen], ?_⟩
      intro j
      cases hj : j.val with
      | zero => simpa [hj] using hb
      | succ k =>
        have hk : k < rest.length := by have := j.isLt; simp only [List.length_cons] at this; omega
        simpa [hj] using hidx ⟨k, hk⟩

/-! ## 2. Derived Array-Map Rows From Adopted `arrayMapProver` -/

/-- `Pin3Con.StdArrayMapTotal` proved directly from adopted `arrayMapProver`. -/
theorem stdArrayMapTotal_of_arrayMapProver
    (harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver) :
    Pin3Con.StdArrayMapTotal := by
  intro T F U _ _ n inst input state f hpure htot
  have htot' : ∀ j : Fin input.val.length, ∃ y, f input.val[j.val]! = ok y := fun j => by
    have hj : j.val < n.val := by rw [← input.property]; exact j.isLt
    simpa only [Array.getElem!_Nat_eq] using htot ⟨j.val, hj⟩
  obtain ⟨ys, hml, _, hidx⟩ := mapListProver_of_total inst state f hpure input.val htot'
  have hlaw := harrayMap inst input state
  rw [hml] at hlaw
  simp only [Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_ok] at hlaw
  obtain ⟨output, hout, hval⟩ := I1.bind_returns _ _ _ hlaw
  have hval_eq : output.val = ys := Result.ok_injective hval
  refine ⟨output, hout, ?_⟩
  intro i
  have hi : i.val < input.val.length := by rw [input.property]; exact i.isLt
  have h0 := hidx ⟨i.val, hi⟩
  simpa only [Array.getElem!_Nat_eq, hval_eq] using h0

/-- `I3.StdArrayMapPointwise19` proved directly from adopted `arrayMapProver`. -/
theorem stdArrayMapPointwise19_of_arrayMapProver
    (harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver) :
    I3.StdArrayMapPointwise19 := by
  intro T F U _ _ n inst input state f hpure output hout i
  have hlaw := harrayMap inst input state
  rw [hout] at hlaw
  simp only [Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_ok] at hlaw
  obtain ⟨⟨ys, st'⟩, hml, hval⟩ := I1.bind_returns _ _ _ hlaw.symm
  have hval_eq : ys = output.val := Result.ok_injective hval
  obtain ⟨_, hidx⟩ := mapListProver_pointwise inst state f hpure input.val ys st' hml
  have hi : i.val < input.val.length := by rw [input.property]; exact i.isLt
  have h0 := hidx ⟨i.val, hi⟩
  simpa only [Array.getElem!_Nat_eq, hval_eq] using h0

/-- `PTOP.R2L.Inhab2.StdArrayMapPure` (`StdRows3.arrayMap`) proved directly from `arrayMapProver`. -/
theorem stdArrayMapPure_of_arrayMapProver
    (harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver) :
    PTOP.R2L.Inhab2.StdArrayMapPure := by
  intro T F U _ _ n inst input state f hpure
  have htot := stdArrayMapTotal_of_arrayMapProver harrayMap inst input state (fun a => ok (f a))
    (fun a => by simp [hpure a, bind_ok])
    (fun i => ⟨f input[i.val]!, rfl⟩)
  obtain ⟨output, hout, helem⟩ := htot
  refine ⟨output, hout, ?_⟩
  intro i hi
  exact (Result.ok_injective (helem ⟨i, hi⟩)).symm

/-- `PTOP.R2L.Facts.ArrayMapQueryWords8` proved directly from adopted `arrayMapProver`. -/
theorem arrayMapQueryWords8_of_arrayMapProver
    (harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver) :
    PTOP.R2L.Facts.ArrayMapQueryWords8 := by
  intro a
  let f : U32 → U32 := fun x => x &&& Std.U32.wrapping_sub 262144#u32 1#u32
  have hf : ∀ x : U32,
      aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleU32U32.call_mut () x =
        ok (f x, ()) := by
    intro x
    unfold aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleU32U32.call_mut
    rw [PTOP.R2L.C.query_bound_val, bind_ok]
    simp only [lift, bind_ok, f]
  obtain ⟨out, hout, helem⟩ := stdArrayMapPure_of_arrayMapProver harrayMap
    aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleU32U32
    a () f hf
  refine ⟨out, hout, ?_⟩
  intro j hj
  have hj_eq := helem j hj
  simp only [Array.getElem!_Nat_eq] at hj_eq
  rw [hj_eq]
  change (a.val[j]! &&& Std.U32.wrapping_sub 262144#u32 1#u32).val = a.val[j]!.val % 2 ^ 18
  have hand : (a.val[j]! &&& Std.U32.wrapping_sub 262144#u32 1#u32).val =
      a.val[j]!.val &&& (Std.U32.wrapping_sub 262144#u32 1#u32).val :=
    BitVec.toNat_and _ _
  rw [hand]
  have hmask : (Std.U32.wrapping_sub 262144#u32 1#u32).val = 2 ^ 18 - 1 := by decide
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod]

/-- `PTOP.R2L.C.OptionTryBranchSome` is definitionally identical to `PTOP.R2L.Inhab2.StdOptionTryBranch`
(`StdRows3.optBranch`, adopted 2 December 2026). -/
theorem optionTryBranchSome_iff_stdOptionTryBranch :
    PTOP.R2L.C.OptionTryBranchSome ↔ PTOP.R2L.Inhab2.StdOptionTryBranch :=
  Iff.rfl

end PTOP.R2L.Fix32
end
