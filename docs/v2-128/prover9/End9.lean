import Certificate9

namespace V2.Prover9
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP
open V2.Prover7 V2.Prover7.Withdrawal V2.Prover8.Witness
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3.Campaign.Seeded.Online hiding body
open aspis_core.field.decic f5w24_prover alloc.vec
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
attribute [local irreducible] log recordedProof body padded cert inverse atLine proofVec
variable [t : Tape]

def trial (lib : PinnedAt Tape.O) :=
  prove_f5w24_attempt alg stmt (trace recovered) (lo lib) (hi lib) () master

theorem execution (lib : PinnedAt Tape.O) (counts : Fill.Counts) {r : ReplayIn}
    (reached : replayCall lib = Result.ok (.Ok r)) (pre : bytes r.buf.val = body)
    (ord : Ordered r.queries) (can : Canonical r) {rel query : Decic} (arith : Arithmetic r rel query) :
    ∃ proof ranks, trial lib = .ok (.Ok (proof,ranks)) ∧
      prove_f5w24_with_master_seed stmt (trace recovered) .S2 master =
        .ok (.Ok (proof,ranks,0#u8)) ∧
      bytes proof.val = body ++ rounds r rel query ++ inverse := by
  obtain ⟨u,_,helper,_,_,_,_,call⟩ := first_tree lib counts
  rw [replayCall,helper,continueAt_ok] at reached
  obtain ⟨out,ok,eq⟩ := certificate lib pre ord can arith
  obtain ⟨ranks,run⟩ := from_replay alg () (lo lib) (hi lib) u r reached out ok
  exact ⟨out,ranks,call.trans run,driver_success lib (call.trans run),eq⟩

theorem encoder_iff (lib : PinnedAt Tape.O) (counts : Fill.Counts) {r : ReplayIn}
    (reached : replayCall lib = Result.ok (.Ok r)) (pre : bytes r.buf.val = body)
    (ord : Ordered r.queries) (can : Canonical r) {rel query : Decic} (arith : Arithmetic r rel query)
    {proof ranks} (success : trial lib = .ok (.Ok (proof,ranks))) :
    bytes proof.val = Wire.encode log 0 ↔ rounds r rel query = cert := by
  obtain ⟨p,k,ok,_,eq⟩ := execution lib counts reached pre ord can arith
  have e := (Prod.mk.inj (core.result.Result.Ok.inj
    (Result.ok_injective (success.symm.trans ok)))).1
  subst p
  rw [eq,encode,recordedProof,List.append_cancel_right_eq,List.append_cancel_left_eq]

theorem withdrawal (lib : PinnedAt Tape.O) (counts : Fill.Counts) {r : ReplayIn}
    (reached : replayCall lib = Result.ok (.Ok r)) (pre : bytes r.buf.val = body)
    (ord : Ordered r.queries) (can : Canonical r) {rel query : Decic} (arith : Arithmetic r rel query)
    (six : rounds r rel query = cert) :
    V2.Compose.ProverRefinesModel5 ∧ bytes proofVec.val = Wire.encode log 0 ∧
      ∃ ranks, trial lib = .ok (.Ok (proofVec,ranks)) ∧
        prove_f5w24_with_master_seed stmt (trace recovered) .S2 master =
          .ok (.Ok (proofVec,ranks,0#u8)) := by
  obtain ⟨p,k,ok,driver,eq⟩ := execution lib counts reached pre ord can arith
  rw [six] at eq
  have ep : p = proofVec := by
    unfold proofVec
    apply V2.Prover8.Witness.unique recorded_len.le
    unfold recordedProof
    exact eq
  subst p
  exact ⟨V2.Compose.prover_checked,zero_tail.1,k,ok,driver⟩

theorem wire_layout (lib : PinnedAt Tape.O) (counts : Fill.Counts) {r : ReplayIn}
    (reached : replayCall lib = Result.ok (.Ok r)) (pre : bytes r.buf.val = body)
    (ord : Ordered r.queries) (can : Canonical r) {rel query : Decic} (arith : Arithmetic r rel query)
    (a : SumIn) (atSum : sumCall lib = .ok (.Ok a))
    (rows : ∀ i j, Payment.Pin3.rows statement (copyCoins (wideOf a)) (fromCols a.cols) i j = 0)
    (sums : ∀ j, Payment.Pin3.sums (fromCols a.cols) j = 0) :
    ∃ proof ranks, trial lib = .ok (.Ok (proof,ranks)) ∧ layout proof ∧ proof.val.length = 65372 := by
  obtain ⟨p,k,ok,_⟩ := execution lib counts reached pre ord can arith
  have rep : ReplayAt alg stmt () (replayCall lib) := by
    rw [reached]
    exact ⟨rel,query,replay lib pre ord arith⟩
  obtain ⟨res,eq,h⟩ := alternative lib counts a atSum rows sums rep
  unfold trial at ok
  rw [ok] at eq
  have e := Result.ok_injective eq
  subst res
  rcases h with hr | ht | ⟨p',k',same,hl⟩
  · cases hr
  · cases ht
  · exact ⟨p',k',ok.trans (congrArg Result.ok same),hl,size hl⟩

#print axioms execution
#print axioms encoder_iff
#print axioms withdrawal
#print axioms wire_layout
#print axioms V2.Compose.prover_checked
end
end V2.Prover9
