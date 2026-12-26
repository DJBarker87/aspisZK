import ParseRows
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

def ReadsProof (H : Bytes → Block) (x claims : Bytes) (ks : List Bytes) :=
  ∃ stops z, preparedSize stops + 21 ≤ ks.length ∧
    ∀ fields : Test → ℕ → Digest × Digest × List (Fin ks.reverse.length),
    ∃ j : Script ks.reverse.length, Positions stops j ∧
      (∀ t i, ((j t i).prev,(j t i).root,(j t i).path) = fields t i) ∧
      ∀ pubBytes : Bytes, pubBytes.length = 2037 →
        ks.head? = some (Pin3Wire.pin3Header ++ pubBytes ++ slice x 16 32) →
        Pin3Wire.pin3ParseProof (history H ks) j x claims stops pubBytes = some z

theorem read_verified {H : Bytes → Block} {x claims : Bytes} {p : PreparedF5W24}
    {ks pre mid post : List Bytes} {z : Digest} (valid : wireChecks x)
    (order : ks = pre ++ mid ++ post) (prepared : PreparedRows H x p pre)
    (nm : mid.length = 21)
    (finish : ∀ (stops : Stops) (j : Script ks.reverse.length),
      (j .finalBatch 0).pos.val = pre.length →
      (∀ i < 6, (j .finalRounds i).pos.val = pre.length + 3 + 3*i) →
      (List.range' 49 7).foldlM (step (history H ks) j x claims stops)
        (value p.state) = some z) :
    ReadsProof H x claims ks := by
  obtain ⟨init,tagged,last,rest,s,eq,nt,chain,seg,np⟩ := prepared
  change pre.length = preparedSize s at np
  have size : preparedSize s + 21 ≤ ks.length := by
    rw [order,List.length_append,List.length_append,nm,np]; omega
  refine ⟨s,z,size,?_⟩
  intro fields
  obtain ⟨j,pos,other⟩ := make_positions s ks.reverse.length (by simpa using size) fields
  refine ⟨j,pos,other,?_⟩
  intro pubBytes len first
  obtain ⟨start,early,slots,f,r⟩ := pos
  have head : ks.head? = some init := by rw [order,eq]; rfl
  have rows₁ := chain.steps claims s ks [init] (rest ++ mid ++ post)
    (by simp [order,eq]) j (fun i _ hi => early i hi)
  have rows₂ := seg claims ks (init :: tagged) (mid ++ post) (by simp [order,eq]) j
    (by rw [List.length_cons,nt]; exact slots)
  rw [← np] at f r
  exact parse_rows H x claims ks s j init last p.state z valid head start rows₁ rows₂
    (finish s j f r) pubBytes len (Option.some.inj (head.symm.trans first))

set_option maxRecDepth 4096 in
theorem accepted_reader (H : Bytes → Block) (h : SHA H)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (slices : Option CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)
    (ps : List Parts)
    (ev : Executes (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      pub slices b s) ps (.ok (.Ok ()))) :
    let ks := ps.map keyBytes
    ∃ p g msg claim rhs geo cert w root lines,
      PreparedCoins p g ∧ Sampled H ks b p.queries lines ∧
      Relations b p g msg claim rhs geo cert w root ∧
      merged_merkle_f5 sha b p root s = Result.ok (.Ok ()) ∧
      (CanonG p.claim → CanonG rhs →
        ReadsProof H (bytes b.val) (encPair claim ++ encPair rhs) ks) := by
  intro ks
  obtain ⟨run,_,_⟩ := (verifier_execution H h pub slices b s _ _).mp ⟨ps,ev,rfl⟩
  have valid := verifier_format pub slices b s run
  obtain ⟨_,p,g,msg,claim,rhs,geo,cert,w,root,lines,pre,mid,_,_,order,phases,coins,
    sampled,rel,merkle,final⟩ := accepted_phases H h pub slices b s ps ev
  refine ⟨p,g,msg,claim,rhs,geo,cert,w,root,lines,coins,sampled,rel,merkle,?_⟩
  intro cp cr
  obtain ⟨fin,claims,z,rfl,_,_,_,finish⟩ := final cp cr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,nm,_⟩ := fin
  exact read_verified valid order (joined_rows h valid phases) nm finish

#print axioms read_verified
#print axioms accepted_reader
end
end V2.Refine
