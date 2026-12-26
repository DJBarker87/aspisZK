import RecordedParse
namespace V2.Refine
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
noncomputable section
open scoped Classical

variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

open Aeneas Aeneas.Std AspisV2 AspisV2.aspis_r1_cost_probe
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types

private theorem orderF_eq_p5' : orderF = p ^ 5 := by
  have h : (orderF : ℚ) = ((p ^ 5 : ℕ) : ℚ) := by
    rw [f_size]; push_cast; unfold base p; norm_num
  exact_mod_cast h

def sampleBasisOrderF : Fin orderF ≃ F :=
  (finCongr orderF_eq_p5').trans sampleBasis

theorem host_recorded {H : Bytes → Block} (h : SHA H) (pub : PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)
    (sizes : ∀ c, o = some c → SliceSizes c)
    (ok : verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())) :
    ∃ ps p g msg claim rhs geo cert w root lines data stops z, ∃ perm : Rows,
      let ks := ps.map keyBytes
      Executes (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) ∧
      OpeningMerges (history H ks) b p root lines perm ∧
      InputBytes pub o data ∧ data.length = 2037 ∧
      PreparedCoins p g ∧ Sampled H ks b p.queries lines ∧
      Relations b p g msg claim rhs geo cert w root ∧
      CanonG p.claim ∧ CanonG claim ∧ CanonG rhs ∧
      ∃ l : List (Fin ks.reverse.length), ∃ recd : Recorded (history H ks) sampleBasisOrderF l,
        l.length ≤ 91 ∧
        parseProof (history H ks) (script recd) (bytes b.val) (encPair claim ++ encPair rhs)
          stops data = some z := by
  obtain ⟨ps,p,g,msg,claim,rhs,geo,cert,w,root,lines,data,stops,z,perm,
    ev,merges,publicBytes,len,coins,sampled,rel,cp,cc,cr,read⟩ :=
      host_openings h pub o b s sizes ok
  obtain ⟨a,_,_,run⟩ := read (fun _ _ => (0,0,[]))
  obtain ⟨l,recd,sz,_,parsed⟩ := recorded_parse (e := sampleBasisOrderF) run
  exact ⟨ps,p,g,msg,claim,rhs,geo,cert,w,root,lines,data,stops,z,perm,
    ev,merges,publicBytes,len,coins,sampled,rel,cp,cc,cr,l,recd,sz,parsed⟩

#print axioms host_recorded
end
end V2.Refine
