import AcceptedReader
import ExplicitVerifier
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

variable (H : Bytes → Block) (h : SHA H)
  (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (slices : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)

local notation "sourceVerifier" => f5w24_one_tx.verify_unobserved_with_slices sha pub slices b s
local notation "execVerifier" => Explicit.verify_unobserved_with_slices pub slices b s

theorem explicit_handler (d : Handler) :
    (execVerifier).run d = f5w24_one_tx.verify_unobserved_with_slices (dispatch d) pub slices b s := by
  rw [Explicit.exact_verify_unobserved_with_slices,dispatch_verify_unobserved_with_slices]

include h in
theorem host_accepts :
    sourceVerifier = Result.ok (.Ok ()) ↔ ∃ ps, Executes execVerifier ps (.ok (.Ok ())) := by
  rw [Explicit.exact_verify_unobserved_with_slices]
  constructor
  · intro run
    have eq := (verifier_execution H h pub slices b s _ (.ok (.Ok ()))).mpr ⟨run,ok_not_div,rfl⟩
    obtain ⟨ps,ev,_⟩ := eq
    exact ⟨ps,ev⟩
  · rintro ⟨ps,ev⟩
    exact ((verifier_execution H h pub slices b s (ps.map keyBytes) _).mp ⟨ps,ev,rfl⟩).1

include h in
theorem host_reader (ok : sourceVerifier = Result.ok (.Ok ())) :
    ∃ ps p g msg claim rhs geo cert w root lines,
      let ks := ps.map keyBytes
      Executes execVerifier ps (.ok (.Ok ())) ∧
      PreparedCoins p g ∧ Sampled H ks b p.queries lines ∧
      Relations b p g msg claim rhs geo cert w root ∧
      merged_merkle_f5 sha b p root s = Result.ok (.Ok ()) ∧
      (CanonG p.claim → CanonG rhs →
        ReadsProof H (bytes b.val) (encPair claim ++ encPair rhs) ks) := by
  obtain ⟨ps,ev⟩ := (host_accepts H h pub slices b s).mp ok
  have run := ev
  rw [Explicit.exact_verify_unobserved_with_slices] at run
  obtain ⟨p,g,msg,claim,rhs,geo,cert,w,root,lines,body⟩ := accepted_reader H h pub slices b s ps run
  exact ⟨ps,p,g,msg,claim,rhs,geo,cert,w,root,lines,ev,body⟩

#print axioms explicit_handler
#print axioms host_accepts
#print axioms host_reader
end
end V2.Refine
