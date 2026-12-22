import OpeningWindow
namespace V2.Refine
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
noncomputable section
open scoped Classical

variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

open Aeneas Aeneas.Std AspisV2 AspisV2.aspis_r1_cost_probe
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types

private theorem orderF_eq_p5_w : orderF = p ^ 5 := by
  have h : (orderF : ℚ) = ((p ^ 5 : ℕ) : ℚ) := by
    rw [f_size]; push_cast; unfold base p; norm_num
  exact_mod_cast h

private def sampleBasisOF : Fin orderF ≃ F :=
  (finCongr orderF_eq_p5_w).trans sampleBasis

theorem host_window {H : Bytes → Block} (h : SHA H) (pub : PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)
    (sizes : ∀ c, o = some c → SliceSizes c)
    (ok : verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())) :
    ∃ ps p g msg claim rhs geo cert w root lines data stops z prior, ∃ perm : Rows,
      let ks := ps.map keyBytes
      Executes (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) ∧
      prior <+: ks ∧ 186 ≤ prior.length ∧ prior.length ≤ 245 ∧
      ProbeWindow sampleBasisOF H ks prior ∧
      OpeningMerges (history H ks) b p root lines perm ∧
      InputBytes pub o data ∧ data.length = 2037 ∧
      PreparedCoins p g ∧ Sampled H ks b p.queries lines ∧
      Relations b p g msg claim rhs geo cert w root ∧
      CanonG p.claim ∧ CanonG claim ∧ CanonG rhs ∧
      ∃ l : List (Fin ks.reverse.length), ∃ recd : Recorded (history H ks) sampleBasisOF l,
        l.length ≤ 91 ∧
        parseProof (history H ks) (script recd) (bytes b.val) (encPair claim ++ encPair rhs)
          stops data = some z := by

  obtain ⟨ps,p,g,msg,claim,rhs,geo,cert,w,root,lines,prior,perm,slots,folded,xs,ys,pair,single,
    ev,coins,sampled,rel,order,rep,rep',merges,cp,cc,cr,lo,hi,read,init⟩ :=
    accepted_exact_log H h pub o b s ok
  have len := (verifier_format pub o b s ok).1.1
  rw [bytes_length] at len
  have window := probe_window (H := H) (e := sampleBasisOF) order
    (opening_window rep rep' b (by omega) perm)
  let ks := ps.map keyBytes
  have prefixEq : prior <+: ks := ⟨_,order.symm⟩
  have parseInput : ∃ data stops z, ∃ j : Script ks.reverse.length,
      InputBytes pub o data ∧ data.length = 2037 ∧
      parseProof (history H ks) j (bytes b.val) (encPair claim ++ encPair rhs) stops data =
        some z := by
    cases o with
    | none =>
      obtain ⟨v,stops,z,enc,sz,rest⟩ := init rfl
      obtain ⟨j,_,_,parsed⟩ := rest (fun _ _ => (0,0,[]))
      exact ⟨bytes v.val,stops,z,j,⟨v,enc,rfl⟩,sz,parsed⟩
    | some c =>
      have sz := sizes c rfl
      have head := supplied_request h pub b s sz ev
      obtain ⟨stops,z,_,rest⟩ := read
      obtain ⟨j,_,_,parsed⟩ := rest (fun _ _ => (0,0,[]))
      have size := supplied_length pub sz
      exact ⟨supplied pub c,stops,z,j,⟨sz,rfl⟩,size,parsed _ size head⟩
  obtain ⟨data,stops,z,j,inp,size,run⟩ := parseInput
  obtain ⟨l,recd,sz,_,parsed⟩ := recorded_parse (e := sampleBasisOF) run
  exact ⟨ps,p,g,msg,claim,rhs,geo,cert,w,root,lines,data,stops,z,prior,perm,
    ev,prefixEq,lo,hi,window,merges,inp,size,coins,sampled,rel,cp,cc,cr,l,recd,sz,parsed⟩

#print axioms host_window
end
end V2.Refine
