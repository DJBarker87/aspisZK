import Back14
import Preserve14
namespace V2.Prover14
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP
open V2.Prover9 hiding recorded
open V2.Prover10 V2.Prover11 V2.Prover7 V2.Prover8.Witness V2.Compose
open V2.Prover7.Withdrawal (stmt recovered statement master)
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.ZK3.Campaign.Seeded.Online hiding body recorded
open V2.Prover12 aspis_core.field.decic f5w24_prover f5w24_one_tx alloc.vec
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
attribute [local irreducible] log proofVec body cert sha256Real Prover9.replayCall Prover9.sumCall
  AtSum V2.Prover12.recorded Opening.batch


namespace Back

theorem head_bytes : bytes (proofVec.val.take 64472) = body := by
  rw [bytes,List.map_take,← bytes,zero_tail.1,encode,recordedProof,List.append_assoc,← body_len,List.take_left]

theorem prefix_iff (lib : Pinned11) (h : Seeds.Interior) :
    (∃ ranks, @trial (real h) (old lib) = .ok (.Ok (proofVec,ranks))) ↔
    ∃ r, @Prover9.replayCall (real h) (old lib) = .ok (.Ok r) ∧ bytes r.buf.val = body := by
  letI := real h
  obtain ⟨u,_,helper,_,_,_,_,call⟩ := @first_tree (real h) (old lib) (counts lib)
  rw [Prover9.replayCall,helper,continueAt_ok]
  constructor
  · rintro ⟨ranks,run⟩
    obtain ⟨r,e,ok⟩ := replay_result alg () (lo (old lib)) (hi (old lib)) u proofVec ranks
      (call.symm.trans run)
    refine ⟨r,e,?_⟩
    have p := preserves _ _ _ _ ok
    rw [vec_deref_val_w] at p
    rw [← p,head_bytes]
  · rintro ⟨r,e,p⟩
    have same : r.buf = recorded.buf := by
      apply Vec.ext
      exact (Opening.equal_bytes _ _).mp (p.trans pre.symm)
    have ok := finish_recorded lib h
    rw [← same] at ok
    obtain ⟨ranks,run⟩ := from_replay alg () (lo (old lib)) (hi (old lib)) u r e proofVec ok
    exact ⟨ranks,call.trans run⟩

theorem replay_unique (lib : Pinned11) (h : Seeds.Interior) {r : ReplayIn}
    (p : bytes r.buf.val = body) {rel query : Decic}
    (rep : VerifierReplaySpec Opening.realHash stmt () (Vec.deref r.buf)
      r.alpha r.z r.kappa r.rho r.pair r.queries r.state rel query) : r = recorded := by
  have pad : paddedVec.val = (Vec.deref r.buf).val ++ List.replicate 900 0#u8 := by
    apply (Opening.equal_bytes _ _).mp
    rw [padded_bytes,V2.Prover8.Witness.padded,vec_deref_val_w,bytes,List.map_append,List.map_replicate,← bytes,p]
    rfl
  obtain ⟨w,_,run,q,b,a,t,z,k,s,_⟩ := rep.from_proof_ok paddedVec pad
  obtain ⟨v,hp,hq,hb,ha,ht,hz,hk,hs,_⟩ := prefix_checked lib h
  have eq : w = v := core.result.Result.Ok.inj
    (Prod.mk.inj (Result.ok_injective (run.symm.trans hp))).1
  subst w
  have same : r.buf = recorded.buf := by
    apply Vec.ext
    exact (Opening.equal_bytes _ _).mp (p.trans pre.symm)
  have ext : ∀ x y : ReplayIn, x.buf = y.buf → x.queries = y.queries → x.rho = y.rho →
      x.pair = y.pair → x.alpha = y.alpha → x.z = y.z → x.kappa = y.kappa →
      x.state = y.state → x = y := by
    intro x y
    cases x; cases y
    intro a b c d e f g h
    congr 1 <;> assumption
  exact ext r recorded same (q.symm.trans hq) (b.symm.trans hb) (a.symm.trans ha)
    (t.symm.trans ht) (z.symm.trans hz) (k.symm.trans hk) (s.symm.trans hs)

theorem iff_recorded (lib : Pinned11) (h : Seeds.Interior) :
    Fixture.Issued proofVec ↔ @Prover9.replayCall (real h) (old lib) = .ok (.Ok recorded) := by
  constructor
  · rintro ⟨c,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rep,ranks,ok⟩
    obtain ⟨r,e,p⟩ := (prefix_iff lib h).mp ⟨ranks,ok⟩
    have rr : ReplayAt Opening.realHash stmt () (@Prover9.replayCall (real h) (old lib)) := by
      unfold Prover9.replayCall
      exact rep
    obtain ⟨_,_,spec⟩ := rr.at_call e
    rw [replay_unique lib h p spec] at e
    exact e
  · intro reached
    exact (real_issuance lib h reached Opening.batch (prefix_checked lib h)
      coefficients.1 coefficients.2).2.1

#print axioms prefix_iff
#print axioms replay_unique
#print axioms iff_recorded
end Back
end
end V2.Prover14
