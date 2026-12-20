import FinalLog
import TwoFolds
import QueryJoin
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential

open V2.Sound.RO.Exchange.Strict
set_option maxRecDepth 4096

theorem accepted_log (H : Bytes → Block) (h : SHA H)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (slices : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)
    (ps : List Parts)
    (ev : Executes (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      pub slices b s) ps (.ok (.Ok ()))) :
    ∃ p g msg claim rhs geo cert w root lines pre mid,
      let trees := Observed.merged_merkle_f5 b p root s
      ps.map keyBytes = pre ++ mid ++ callsOf trees H ∧
      Returns H (Observed.PreparedF5W24_from_proof_with_slices pub slices b s
        (Array.repeat 30#usize Decic.ZERO)) (.Ok p,g) pre ∧
      Sampled H (ps.map keyBytes) b p.queries lines ∧
      Relations b p g msg claim rhs geo cert w root ∧
      trees.erase = Result.ok (.Ok ()) ∧
      bytes cert.val = slice (bytes b.val) 64472 480 ∧
      (CanonG p.claim → (∀ t ∈ p.alpha.val, CanonG t) → CanonG rhs →
        ∃ u v, p.alpha.val = [u,v] ∧
          absG claim = foldedClaim (bytes b.val) (absG p.claim) (absG u) (absG v) ∧
          FinalEvidence H p msg claim rhs geo cert s w mid) := by
  obtain ⟨run,_,log⟩ := (verifier_execution H h pub slices b s _ _).mp ⟨ps,ev,rfl⟩
  have valid := verifier_format pub slices b s run
  have len := valid.1.1
  rw [bytes_length] at len
  obtain ⟨p,g,msg,claim,rhs,geo,cert,w,root,rel,prep,fin,trees,order⟩ :=
    verifier_segments H h pub slices b s _ ⟨(Observed.back_verify_unobserved_with_slices _ _ _ _).trans run,log⟩
  have ce : bytes cert.val = slice (bytes b.val) 64472 480 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ec,_⟩ := rel
    obtain ⟨a,ea,va⟩ := leaf_slice b 64472#usize 64952#usize (by decide) (by simp [len])
    unfold sectionAt at ec
    rw [ec,Result.ok.injEq] at ea
    subst a
    exact va
  have size : cert.val.length = 480 := by
    have e := congrArg List.length ce
    simp only [slice,List.length_take,List.length_drop,bytes_length,len] at e
    exact e
  have ord := order.trans (List.append_assoc _ _ _)
  obtain ⟨lines,good⟩ : ∃ lines, Sampled H (ps.map keyBytes) b p.queries lines := by
    rw [ord]
    exact sampled H h pub slices b s _ _ p _ _ valid ⟨prep,rfl⟩
  refine ⟨p,g,msg,claim,rhs,geo,cert,w,root,lines,_,_,order,⟨prep,rfl⟩,good,rel,trees,ce,?_⟩
  intro cb ca cr
  obtain ⟨u,v,arr,cc,eq⟩ := two_folds valid rel cb ca
  exact ⟨u,v,arr,eq,final_evidence H h p msg claim rhs geo cert s w _ ⟨fin,rfl⟩ cc cr size⟩

#print axioms accepted_log
end
end V2.Refine
