import SourceRows

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
set_option maxRecDepth 4096

def PublicMatch (pub : PairForestTerminalStatement24) (o : Option CanonicalPublicSlices)
    (data : Bytes) : Prop :=
  match o with
  | none => ∀ v, PairForestTerminalStatement24.encode_public_bytes pub = Result.ok (.Ok v) →
      bytes v.val = data
  | some c => SliceSizes c ∧ supplied pub c = data

theorem initial_match {H : Bytes → Block} (h : SHA H) {pub o data b s g p ks}
    (matchPub : PublicMatch pub o data) (len : b.val.length = 65372)
    (prep : Returns H (Observed.PreparedF5W24_from_proof_with_slices pub o (b : Slice U8) s
      (Array.repeat 30#usize Decic.ZERO)) (.Ok p,g) ks) :
    data.length = 2037 ∧ ks.head? = some (Pin3Wire.pin3Header ++ data ++ slice (bytes b.val) 16 32) := by
  cases o with
  | none =>
    obtain ⟨v,ev,sz,head⟩ := prepared_public h pub b s len prep
    rw [← matchPub v ev]
    exact ⟨sz,head⟩
  | some c =>
    rw [← matchPub.2]
    exact ⟨supplied_length pub matchPub.1,prepared_supplied h pub b s len matchPub.1 prep⟩

structure Values where
  p : PreparedF5W24
  g : BatchValues
  msg : Slice U8
  claim : Decic
  rhs : Decic
  geo : QueryGeometryF5
  cert : Slice U8
  w : Weights
  root : Block
  lines : Fin 21 → Line₁
  u : Decic
  v : Decic

def Values.claims (r : Values) := encPair r.claim ++ encPair r.rhs

structure Source (H : Bytes → Block) (pub : PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest) (ks : List Bytes)
    (r : Values) : Prop where
  wire : wireChecks (bytes b.val)
  coins : PreparedCoins r.p r.g
  sample : Sampled H ks b r.p.queries r.lines
  rel : Relations b r.p r.g r.msg r.claim r.rhs r.geo r.cert r.w r.root
  canonical : CanonG r.p.claim ∧ CanonG r.claim ∧ CanonG r.rhs
  pair : r.p.alpha.val = [r.u,r.v]
  folds : absG r.claim = foldedClaim (bytes b.val) (absG r.p.claim) (absG r.u) (absG r.v)
  claims₀ : readG r.claims 0 = absG r.claim
  claims₁ : readG r.claims 1 = absG r.rhs
  phases : ∃ pre mid, let trees := Observed.merged_merkle_f5 b r.p r.root s
    ks = pre ++ mid ++ callsOf trees H ∧
    Returns H (Observed.PreparedF5W24_from_proof_with_slices pub o b s
      (Array.repeat 30#usize Decic.ZERO)) (.Ok r.p,r.g) pre ∧
    FinalEvidence H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid ∧
    trees.erase = Result.ok (.Ok ())

theorem source_log {H : Bytes → Block} (h : SHA H)
    {pub o b s data} (inputs : PublicMatch pub o data)
    (ok : verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())) :
    ∃ ps r, let ks := ps.map keyBytes
      Executes (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
        pub o b s) ps (.ok (.Ok ())) ∧
      ks = callsOf (Observed.verify_unobserved_with_slices pub o b s) H ∧
      Source H pub o b s ks r ∧
      ∃ l log, RecordOf H ks (bytes b.val) r.claims data r.p.queries l log := by
  obtain ⟨ps,ev,eq⟩ := (verifier_execution H h pub o b s _ (.ok (.Ok ()))).mpr
    ⟨ok,by simp,rfl⟩
  have valid := verifier_format pub o b s ok
  have len := valid.1.1
  rw [bytes_length] at len
  obtain ⟨p,g,msg,claim,rhs,geo,cert,w,root,lines,pre,mid,order,prep,sampled,rel,trees,ce,fin⟩ :=
    accepted_log H h pub o b s ps ev
  have phases := prep_phases H h pub o b s _ _ p _ len prep
  have coins := prepared_coins h phases len
  have cp := prepared_canonical H h pub o b s _ g p pre valid coins.1 prep
  have cr := relation_canonical coins rel
  obtain ⟨u,v,arr,folds,final⟩ := fin cp coins.2.2.1 cr
  obtain ⟨_,_,_,cc,_⟩ := two_folds valid rel cp coins.2.2.1
  obtain ⟨_,z,rfl,_,c₀,c₁,finish⟩ := final_positions final cc cr _ ce _ _ _ order
  refine ⟨ps,⟨p,g,msg,claim,rhs,geo,cert,w,root,lines,u,v⟩,ev,eq,
    ⟨valid,coins,sampled,rel,⟨cp,cc,cr⟩,arr,folds,c₀,c₁,pre,mid,order,prep,final,trees⟩,?_⟩
  obtain ⟨sz,head⟩ := initial_match h inputs len prep
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,nm,_⟩ := final
  exact source_rows valid order (prepare_at h valid phases) nm finish data sz
    (by rw [order]; simp [List.head?_append,head])

#print axioms initial_match
#print axioms source_log
end
end V2.Refine.OnlineProof
