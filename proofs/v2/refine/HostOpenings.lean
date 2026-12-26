import ExactOpenings
import HostBytes
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open V2.Sound.RO.Exchange.Strict.Run


set_option maxRecDepth 4096 in
theorem accepted_exact_log (H : Bytes → Block) (h : SHA H)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (slices : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)
    (ok : verify_unobserved_with_slices sha pub slices b s = Result.ok (.Ok ())) :
    ∃ ps p g msg claim rhs geo cert w root lines prior, ∃ (perm : Rows), ∃ slots folded xs ys pair single,
      let ks := ps.map keyBytes
      let requests := merkleCalls (leafA true b ∘ perm) (leafB b ∘ perm) (leafA false b ∘ perm)
      Executes (Explicit.verify_unobserved_with_slices pub slices b s) ps (.ok (.Ok ())) ∧
      PreparedCoins p g ∧ Sampled H ks b p.queries lines ∧
      Relations b p g msg claim rhs geo cert w root ∧
      ks = prior ++ requests pair single ∧
      Report H true slots xs (rootAt p 0) (rootAt p 1) pair (.Ok ()) ∧
      Report H false folded ys root root single (.Ok ()) ∧
      OpeningMerges (history H ks) b p root lines perm ∧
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
  obtain ⟨perm,slots,folded,xs,ys,a,c,pair,single,eq,merges⟩ :=
    exact_openings h s b (by omega) p root lines sampled.1 trees (pre ++ mid)
  refine ⟨ps,p,g,msg,claim,rhs,geo,cert,w,root,lines,pre ++ mid,perm,slots,folded,xs,ys,a,c,
    ev,coins,sampled,rel,order.trans (congrArg ((pre ++ mid) ++ ·) eq),pair,single,?_,?_⟩
  · rw [order]; exact merges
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


open aspis_statement.pool_v1.f5w24_types

theorem host_openings {H : Bytes → Block} (h : SHA H) (pub : PairForestTerminalStatement24)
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
      ∀ fields : Test → ℕ → Digest × Digest × List (Fin ks.reverse.length),
      ∃ j : Script ks.reverse.length, Positions stops j ∧
        (∀ t i, ((j t i).prev,(j t i).root,(j t i).path) = fields t i) ∧
        parseProof (history H ks) j (bytes b.val) (encPair claim ++ encPair rhs) stops data =
          some z := by
  obtain ⟨ps,p,g,msg,claim,rhs,geo,cert,w,root,lines,_,perm,_,_,_,_,_,_,ev,coins,sampled,rel,
    _,_,_,merges,cp,cc,cr,_,_,read,init⟩ := accepted_exact_log H h pub o b s ok
  cases o with
  | none =>
    obtain ⟨v,stops,z,enc,sz,rest⟩ := init rfl
    exact ⟨ps,p,g,msg,claim,rhs,geo,cert,w,root,lines,bytes v.val,stops,z,perm,ev,merges,
      ⟨v,enc,rfl⟩,sz,coins,sampled,rel,cp,cc,cr,rest⟩
  | some c =>
    have sz := sizes c rfl
    have head := supplied_request h pub b s sz ev
    obtain ⟨stops,z,_,read⟩ := read
    have len := supplied_length pub sz
    refine ⟨ps,p,g,msg,claim,rhs,geo,cert,w,root,lines,supplied pub c,stops,z,perm,ev,merges,
      ⟨sz,rfl⟩,len,coins,sampled,rel,cp,cc,cr,?_⟩
    intro fields
    obtain ⟨j,pos,eq,hit⟩ := read fields
    exact ⟨j,pos,eq,hit _ len head⟩

#print axioms accepted_exact_log
#print axioms host_openings
end
end V2.Refine
