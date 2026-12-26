import InitialRequest
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_types

set_option maxRecDepth 4096 in
theorem prepared_public {H : Bytes → Block} (h : SHA H) (pub : PairForestTerminalStatement24)
    (b : Slice U8) (s : SolanaDigest) (len : b.val.length = 65372)
    {g g' p ks} (run : Returns H (Observed.PreparedF5W24_from_proof_with_slices pub none b s g)
      (.Ok p,g') ks) : EncodedFirst pub (bytes b.val) ks := by
  have size : SEMANTIC_PREFIX_BYTES = Result.ok 8024#usize :=
    by simpa only [SEMANTIC_BYTES] using semantic_size
  obtain ⟨sem,es,sz,wire⟩ := region b 16#usize 8040#usize 8024 (by simp) (by simp; omega)
  simp only [Observed.PreparedF5W24_from_proof_with_slices,semantic_start,size,
    Aeneas.Std.lift,returns_ok,semantic_end,es] at run
  obtain ⟨state,_,er,run,e⟩ := (returns_bind h).mp run
  cases state with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,returns_ok] at run
    obtain ⟨v,hv,run⟩ := (returns_local h).mp run
    have eq := (returns_pure.mp run).1
    simp at eq
    simp [eq,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hv
  | Ok val =>
    rw [e]
    exact first_append (state_public h pub sem s _ sz wire ⟨er,rfl⟩) _

def Parsed (H : Bytes → Block) (pub : PairForestTerminalStatement24) (x claims : Bytes)
    (ks : List Bytes) :=
  ∃ v stops z, PairForestTerminalStatement24.encode_public_bytes pub = Result.ok (.Ok v) ∧
    (bytes v.val).length = 2037 ∧
    ∀ fields : Test → ℕ → Digest × Digest × List (Fin ks.reverse.length),
    ∃ j : Script ks.reverse.length, Positions stops j ∧
      (∀ t i, ((j t i).prev,(j t i).root,(j t i).path) = fields t i) ∧
      Pin3Wire.pin3ParseProof (history H ks) j x claims stops (bytes v.val) = some z

theorem full_parse {H pub x claims ks} (start : EncodedFirst pub x ks)
    (read : ReadsProof H x claims ks) : Parsed H pub x claims ks := by
  obtain ⟨v,enc,sz,first⟩ := start
  obtain ⟨s,z,_,r⟩ := read
  refine ⟨v,s,z,enc,sz,?_⟩
  intro fields
  obtain ⟨j,pos,eq,hit⟩ := r fields
  exact ⟨j,pos,eq,hit _ sz first⟩

#print axioms prepared_public
#print axioms full_parse
end
end V2.Refine
