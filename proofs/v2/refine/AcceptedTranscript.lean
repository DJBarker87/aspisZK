import PrepPublic
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open V2.Sound.RO.Exchange.Strict.Run

set_option maxRecDepth 4096 in
theorem accepted_transcript (H : Bytes → Block) (h : SHA H)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (slices : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)
    (ok : verify_unobserved_with_slices sha pub slices b s = Result.ok (.Ok ())) :
    ∃ ps p g msg claim rhs geo cert w root lines prior, ∃ (perm : Rows), ∃ actualPair actualSingle modelPair modelSingle,
      let ks := ps.map keyBytes
      let requests := merkleCalls (leafA true b ∘ perm) (leafB b ∘ perm) (leafA false b ∘ perm)
      Executes (Explicit.verify_unobserved_with_slices pub slices b s) ps (.ok (.Ok ())) ∧
      PreparedCoins p g ∧ Sampled H ks b p.queries lines ∧
      Relations b p g msg claim rhs geo cert w root ∧
      ks = prior ++ requests actualPair actualSingle ∧
      PairCalls H s b (rootAt p 0) (rootAt p 1) actualPair ∧ SingleCalls H s b root actualSingle ∧
      OpeningMerges (history H (prior ++ requests modelPair modelSingle)) b p root lines perm ∧
      CanonG p.claim ∧ CanonG claim ∧ CanonG rhs ∧
      186 ≤ prior.length ∧ prior.length ≤ 245 ∧
      ReadsProof H (bytes b.val) (encPair claim ++ encPair rhs) ks ∧
      (slices = none → Parsed H pub (bytes b.val) (encPair claim ++ encPair rhs) ks) := by
  obtain ⟨ps,ev⟩ := (host_accepts H h pub slices b s).mp ok
  have valid := verifier_format pub slices b s ok
  have len := valid.1.1
  rw [bytes_length] at len
  have run := ev
  rw [Explicit.exact_verify_unobserved_with_slices] at run
  obtain ⟨p,g,msg,claim,rhs,geo,cert,w,root,lines,pre,mid,order,prep,sampled,rel,trees,ce,fin⟩ :=
    accepted_log H h pub slices b s ps run
  have phases := prep_phases H h pub slices b s _ g p pre len prep
  have coins := prepared_coins h phases len
  rw [Observed.back_merged_merkle_f5] at trees
  obtain ⟨perm,_,_,_,_,m,n,a,c,_,_,pair,single,eq,merges⟩ :=
    tracked_openings h s b (by omega) p root lines sampled.1 trees (pre ++ mid)
  refine ⟨ps,p,g,msg,claim,rhs,geo,cert,w,root,lines,pre ++ mid,perm,a,c,m,n,
    ev,coins,sampled,rel,order.trans (congrArg ((pre ++ mid) ++ ·) eq),pair,single,merges,?_⟩
  have cp := prepared_canonical H h pub slices b s _ g p pre valid coins.1 prep
  have cr := relation_canonical coins rel
  obtain ⟨_,_,_,_,final⟩ := fin cp coins.2.2.1 cr
  obtain ⟨_,_,_,cc,_⟩ := two_folds valid rel cp coins.2.2.1
  obtain ⟨_,z,rfl,_,_,_,finish⟩ := final_positions final cc cr _ ce _ _ _ order
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,nm,_⟩ := final
  have prepared := joined_rows h valid phases
  have read := read_verified valid order prepared nm finish
  obtain ⟨_,_,_,_,stops,_,_,_,_,np⟩ := prepared
  refine ⟨cp,cc,cr,?_,?_,read,?_⟩
  · rw [List.length_append,np,nm]
    exact (transcript_size stops).1
  · rw [List.length_append,np,nm]
    exact (transcript_size stops).2
  intro none
  rw [none] at prep
  apply full_parse _ read
  rw [order]
  exact first_append (first_append (prepared_public h pub b s len prep) mid) _

#print axioms accepted_transcript
end
end V2.Refine
