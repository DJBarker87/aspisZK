import AspisRelationBytes
import AspisFirstQueryView

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

noncomputable def firstRightValue (q : Slice U8) (s : Fin 4) : AspisWideTower.WideExact :=
  (AspisR1.FoldedLeafCodec.decodeWide
    (codecModelBytes (Relation.fieldChunk (Parser.byteSlice q 672 128) s.val))).getD 0

def FirstRightScan (q : Slice U8) : Prop :=
  ∀ s : Fin 4, ∃ v, AspisR1.FoldedLeafCodec.decodeWide
    (codecModelBytes (Relation.fieldChunk (Parser.byteSlice q 672 128) s.val)) = some v

/-- The actual second_fold decoder closure reads the 672..800 region and
returns the same byte-backed Wide value; every address is bounded. -/
theorem first_right_read (q : Slice U8) (hlen : 800 ≤ q.val.length) (scan : FirstRightScan q)
    (i : Usize) (hi : i.val < 4) :
    ∃ x, aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact.call_mut q i =
      Result.ok (x,q) ∧ CanonE x ∧ absE x = firstRightValue q ⟨i.val,hi⟩ := by
  obtain ⟨v,hv⟩ := scan ⟨i.val,hi⟩
  have lr : (Parser.byteSlice q 672 128).val.length = 128 :=
    Parser.byteSlice_length _ _ _ hlen
  obtain ⟨x,hx,cx,ex⟩ := Relation.field_read_refines (Parser.byteSlice q 672 128) i (by omega)
    (by rw [lr]; omega) v hv
  refine ⟨x,?_,cx,?_⟩
  · unfold aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact.call_mut
    rw [Parser.range_index q 672#usize 800#usize (by decide) hlen]
    simp only [UScalar.ofNatCore_val_eq,show 800-672 = 128 from rfl,hx,bind_ok]
  · simpa only [firstRightValue,hv,Option.getD_some] using ex

/-- Complete actual four-element from_fn. Decoder canonicality is obtained
from the checked byte decoder, and closure state is proved unchanged. -/
theorem first_right_array (q : Slice U8) (hlen : 800 ≤ q.val.length) (scan : FirstRightScan q) :
    ∃ out : Array aspis_core.field.wide_exact.WideExact 4#usize, core.array.from_fn 4#usize
      aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact q =
        Result.ok out ∧ ∀ s : Fin 4, CanonE (out.val[s.val]'(by simp)) ∧
          absE (out.val[s.val]'(by simp)) = firstRightValue q s := by
  have hs := core.array.from_fn.spec 4#usize
    aspis_r1_cost_probe.verifier.candidate.one_tx.second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact q
    (fun _ state => state=q)
    (fun j x => ∃ hj : j<4, CanonE x ∧ absE x = firstRightValue q ⟨j,hj⟩) rfl (by
      intro i state hi heq
      subst state
      obtain ⟨x,hx,cx,ex⟩ := first_right_read q hlen scan i hi
      simp only [hx,WP.spec_ok]
      exact ⟨⟨hi,cx,ex⟩,rfl⟩)
  obtain ⟨out,ho,hout⟩ := Parser.result_of_spec _ _ hs
  refine ⟨out,ho,?_⟩
  intro s
  obtain ⟨h4,cx,ex⟩ := hout s.val (by simp)
  exact ⟨cx,ex⟩

#print axioms first_right_read
#print axioms first_right_array
end AspisRefine
