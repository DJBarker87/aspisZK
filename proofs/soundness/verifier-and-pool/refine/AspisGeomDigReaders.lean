import AspisMerkleHmerkle
import AspisWeightsHweights
import AspisDigPreparedReaders
import AspisGeomSavedState
import AspisGeometryJoin

/-! GEOM's native caller projections, using the published DIG causal readers.
No consumer-defined reader proposition is retained. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Join
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open RecordedBinaryExperimentBin (SourceInputs)

/-- Decode success identifies every native coordinate, not just its bounds. -/
theorem decoded_query_values (qs : Array U32 22#usize) (q : Fin 22 → Fin 262144)
    (h : LiteralQueryRead.decode (qs.val.map UScalar.val) = some q) :
    ∀ j : Fin 22, (qs.val.getD j.val 0#u32).val = (q j).val := by
  intro j
  have he := (LiteralQueryRead.decode_success _ _ h).1
  have hj : j.val < qs.val.length := by simp
  have hem := congrArg (fun xs : List Nat => xs[j.val]?) he
  simpa only [List.getElem?_ofFn,dif_pos j.isLt,List.getElem?_map,
    List.getElem?_eq_getElem hj,Option.map_some,Option.some.injEq,
    List.getD,Option.getD_some] using hem.symm

/-- Canonicality of rho is a proved native producer fact. It is deliberately
excluded from the pending causal reader proposition above. -/
theorem context_rho_canonical
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : G)
    (q : Fin 22 → Fin 262144) (i : SourceInputs)
    (ctx : Context D X pub proof H mpub parsed p g q i) : CanonQM31 p.rho := by
  obtain ⟨v,sem,_,_,hp⟩ := weights_prepare_native pub proof H p g ctx.2.2.1
  exact Messages.prepared_new_rho_canonical H sem v _ g p hp

/-- Query geometry at the exact Context/FoldContext caller, using only DIG's
ordered query identification. -/
theorem context_geometry
    (queriesAligned : Merkle.DigFact_queryIdentity)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : G)
    (q : Fin 22 → Fin 262144) (i : SourceInputs)
    (ctx : Context D X pub proof H mpub parsed p g q i)
    (geometry : verifier.QueryGeometry) (openings : Slice U8)
    (fc : FoldContext proof p geometry openings) :
    ∀ (j : Usize) (hj : j.val < 22), ∃ a : Array aspis_core.field.M31 5#usize,
      geometry.for_query j = .ok a ∧ ∀ k : Fin 5,
        CanonM31 (a.val[k.val]'(by simp)) ∧
        absM31 (a.val[k.val]'(by simp)) = (modelGeometry (q ⟨j.val,hj⟩) k)⁻¹ := by
  have eq := decoded_query_values p.queries q
    (queriesAligned D X pub proof H mpub parsed p g q i ctx)
  have valid : ∀ v ∈ p.queries.val.slice 0 22, v.val < 262144 := by
    intro v hv
    have hm : v ∈ p.queries.val := List.mem_of_mem_take (by simpa [List.slice] using hv)
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hm
    have hj22 : j < 22 := by simpa using hj
    have he := eq ⟨j,hj22⟩
    have bound : (p.queries.val.getD j 0#u32).val < 262144 := by
      rw [he]
      exact (q ⟨j,hj22⟩).isLt
    simpa [List.getD,List.getElem?_eq_getElem hj] using bound
  obtain ⟨geom,hgeom,_,_,_,rows⟩ := geometry_for_range_model p.queries 0#usize 22#usize
    (by decide) (by decide) valid
  have eg : geom = geometry := core.result.Result.Ok.inj (Result.ok_injective (hgeom.symm.trans (by simpa only [compact.QUERIES] using fc.1)))
  subst geom
  intro j hj
  obtain ⟨a,u,eu,ha,hvalues,_,_⟩ := rows j ⟨by change 0 ≤ j.val; omega,by change j.val < 22; exact hj⟩
  have e : u = q ⟨j.val,hj⟩ := Fin.ext (eu.trans (eq ⟨j.val,hj⟩))
  exact ⟨a,ha,by simpa only [e] using hvalues⟩

#print axioms decoded_query_values
#print axioms context_rho_canonical
#print axioms context_geometry
end AspisRefine.Join
end
