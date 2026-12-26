import PublicAgreement
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_types

def InputBytes (pub : PairForestTerminalStatement24) (o : Option CanonicalPublicSlices)
    (data : Bytes) :=
  match o with
  | none => ∃ v : alloc.vec.Vec U8, PairForestTerminalStatement24.encode_public_bytes pub = Result.ok (core.result.Result.Ok v) ∧
      data = bytes v.val
  | some c => SliceSizes c ∧ data = supplied pub c

theorem input_agreement {pub o data} (input : InputBytes pub o data)
    (consistent : ∀ c, o = some c → Components pub c)
    {v} (encode : PairForestTerminalStatement24.encode_public_bytes pub = Result.ok (.Ok v)) :
    data = bytes v.val := by
  cases o with
  | none =>
    obtain ⟨u,e,rfl⟩ := input
    rw [encode,Result.ok.injEq,core.result.Result.Ok.injEq] at e
    rw [e]
  | some c =>
    exact input.2.trans (public_agreement (consistent c rfl) encode).symm

theorem host_bytes {H : Bytes → Block} (h : SHA H) (pub : PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)
    (sizes : ∀ c, o = some c → SliceSizes c)
    (ok : verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())) :
    ∃ ps p g msg claim rhs geo cert w root lines data stops z,
      let ks := ps.map keyBytes
      Executes (Explicit.verify_unobserved_with_slices pub o b s) ps (.ok (.Ok ())) ∧
      InputBytes pub o data ∧ data.length = 2037 ∧
      PreparedCoins p g ∧ Sampled H ks b p.queries lines ∧
      Relations b p g msg claim rhs geo cert w root ∧
      CanonG p.claim ∧ CanonG claim ∧ CanonG rhs ∧
      ∀ fields : Test → ℕ → Digest × Digest × List (Fin ks.reverse.length),
      ∃ j : Script ks.reverse.length, Positions stops j ∧
        (∀ t i, ((j t i).prev,(j t i).root,(j t i).path) = fields t i) ∧
        parseProof (history H ks) j (bytes b.val) (encPair claim ++ encPair rhs) stops data =
          some z := by
  obtain ⟨ps,p,g,msg,claim,rhs,geo,cert,w,root,lines,_,_,_,_,_,_,ev,coins,sampled,rel,
    _,_,_,_,cp,cc,cr,_,_,read,init⟩ := accepted_transcript H h pub o b s ok
  cases o with
  | none =>
    obtain ⟨v,stops,z,enc,sz,rest⟩ := init rfl
    exact ⟨ps,p,g,msg,claim,rhs,geo,cert,w,root,lines,bytes v.val,stops,z,ev,
      ⟨v,enc,rfl⟩,sz,coins,sampled,rel,cp,cc,cr,rest⟩
  | some c =>
    have sz := sizes c rfl
    have head := supplied_request h pub b s sz ev
    obtain ⟨stops,z,_,read⟩ := read
    have len := supplied_length pub sz
    refine ⟨ps,p,g,msg,claim,rhs,geo,cert,w,root,lines,supplied pub c,stops,z,ev,
      ⟨sz,rfl⟩,len,coins,sampled,rel,cp,cc,cr,?_⟩
    intro fields
    obtain ⟨j,pos,eq,hit⟩ := read fields
    exact ⟨j,pos,eq,hit _ len head⟩

#print axioms input_agreement
#print axioms host_bytes
end
end V2.Refine
