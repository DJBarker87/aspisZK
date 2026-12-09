import AspisHonestComposeW9

/-! Causal semantic payload rules for W6's Rust transcription. Row j uses only
challenges before that row. This discharges the model payload premises for these
rules; it does not discharge the emitted interpolate/prove_sumcheck loop refinement
or the Rust transcript-to-model sampler correspondence. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PayloadW10
open FS FS2 FS2.Duplex AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
open HonestTranscriptW5 HonestFinalRowsW5 HonestSemanticReadW5 ComposeW8 IdentifyW6
attribute [local instance] Classical.propDecidable

/-- Decode a low-field challenge; unused/malformed prefix cells default to zero. -/
def unlift (z : WideExact) : QM31Exact :=
  if h : ∃ q, IdentifyW6.lift q = z then Classical.choose h else 0

theorem unlift_lift (q : QM31Exact) : unlift (IdentifyW6.lift q) = q := by
  unfold unlift
  rw [dite_eq_left ⟨q,rfl⟩]
  exact IdentifyW6.lift.injective (Classical.choose_spec (show ∃ x, IdentifyW6.lift x = IdentifyW6.lift q from ⟨q,rfl⟩))

def prefixQ (P : LiteralTranscript.Prefix) (i : Fin 25) : QM31Exact := unlift (readChal P i.val)
def withQ (r : RustSem) (ch : Fin 25 → QM31Exact) : RustSem := {r with chQ := ch}

def payloads (r : RustSem) (root2 : State) : SemanticPrefixCodec.Full := fun i =>
  if h2 : i.val = 2 then ⟨.c2Root root2,h2⟩
  else if h14 : i.val = 14 then ⟨.maskSum (lowOf r.maskSum),h14⟩
  else if hpoly : 15 ≤ i.val then
    ⟨.polynomial (fun k => lowOf ((r.round ⟨i.val-15,by omega⟩).coeff k.val)),hpoly⟩
  else ⟨.empty,by change i.val < 2 ∨ (3 ≤ i.val ∧ i.val < 14); omega⟩

def semRule (r : RustSem) (root2 : State) (P : LiteralTranscript.Prefix) : SemanticPrefixCodec.Full :=
  payloads (withQ r (prefixQ P)) root2

theorem payload_claim (r : RustSem) (root2 : State) :
    SemanticPayloadView.claimAt14 (payloads r root2) = IdentifyW6.lift r.maskSum := by
  simp [SemanticPayloadView.claimAt14,SemanticPayloadView.claimPayloadAt14,payloads,lowOf]

theorem payload_coeff (r : RustSem) (root2 : State) (j : Fin 10) :
    SemanticPayloadView.coeffAt (payloads r root2) j =
      fun k => lowOf ((r.round j).coeff k.val) := by
  have hj := j.isLt
  simp [SemanticPayloadView.coeffAt,payloads,show 15+j.val ≠ 2 by omega,
    show 15+j.val ≠ 14 by omega]

/-- The sample sum reads only already-issued alpha coordinates. -/
theorem sample_causal (O : (Fin 10 → QM31Exact) → QM31Exact)
    (a b : Fin 10 → QM31Exact) (j : Nat) (s : QM31Exact)
    (h : ∀ k, k.val < j → a k = b k) :
    RustSumcheckW6.sampleSum O a j s = RustSumcheckW6.sampleSum O b j s := by
  unfold RustSumcheckW6.sampleSum
  apply Finset.sum_congr rfl
  intro assignment _
  congr 1
  funext k
  unfold RustSumcheckW6.rustPoint
  by_cases hk : k.val < j
  · rw [if_pos hk,if_pos hk,h k hk]
  · rw [if_neg hk,if_neg hk]

theorem oracle_causal (r : RustSem) (a b : Fin 25 → QM31Exact)
    (heta : a 14 = b 14) : (withQ r a).oracle = (withQ r b).oracle := by
  funext v
  have he : a ⟨14,by omega⟩ = b ⟨14,by omega⟩ := heta
  simp only [RustSem.oracle,RustSem.eta,withQ,he]

/-- No current or future alpha is read by the polynomial for round j. -/
theorem round_causal (r : RustSem) (a b : Fin 25 → QM31Exact) (j : Fin 10)
    (heta : a 14 = b 14)
    (hprev : ∀ k : Fin 10, k.val < j.val → a ⟨15+k.val,by omega⟩ = b ⟨15+k.val,by omega⟩) :
    (withQ r a).round j = (withQ r b).round j := by
  apply congrArg RustSumcheckW6.interp
  funext sample
  exact (congrArg (fun O => RustSumcheckW6.sampleSum O ((withQ r a).alpha) j.val (RustSumcheckW6.node sample))
    (oracle_causal r a b heta)).trans (sample_causal _ _ _ _ _ hprev)

theorem claim_semAt (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (step : Step) (rule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) :
    SemanticPayloadView.claimAt14 (semAt stored H pub step rule) =
      SemanticPayloadView.claimAt14 (rule (prefixOf stored H pub step 14)) := rfl

theorem coeff_semAt (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (step : Step) (rule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (j : Fin 10) :
    SemanticPayloadView.coeffAt (semAt stored H pub step rule) j =
      SemanticPayloadView.coeffAt (rule (prefixOf stored H pub step (15+j.val))) j := rfl

theorem maskSum_withQ (r : RustSem) (q : Fin 25 → QM31Exact) :
    (withQ r q).maskSum = r.maskSum := rfl

section Run
variable (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public) (step : Step)
    (base : RustSem) (root root2 : State) (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (hs : SemRows stored H pub step (semRule base root2) root c1 c2)

def runQ : Fin 25 → QM31Exact := chQOf stored H pub step (semRule base root2) root c1 c2 hs

theorem prefixQ_read (n : Nat) (i : Fin 25) (hi : i.val < n) :
    prefixQ (prefixOf stored H pub step n) i = runQ stored H pub step base root root2 c1 c2 hs i := by
  unfold prefixQ
  rw [readChal_prefix stored H pub step n i.val hi,
    ch_clause stored H pub step (semRule base root2) root c1 c2 hs i,unlift_lift]
  rfl

theorem h14 :
    SemanticPayloadView.claimAt14 (semAt stored H pub step (semRule base root2)) =
      IdentifyW6.lift (withQ base (runQ stored H pub step base root root2 c1 c2 hs)).maskSum := by
  rw [claim_semAt]
  unfold semRule
  rw [payload_claim,maskSum_withQ,maskSum_withQ]

theorem hcoef (j : Fin 10) (k : Fin 28) :
    (SemanticPayloadView.coeffAt (semAt stored H pub step (semRule base root2)) j k).val =
      IdentifyW6.lift (((withQ base (runQ stored H pub step base root root2 c1 c2 hs)).round j).coeff k.val) := by
  rw [coeff_semAt]
  unfold semRule
  rw [payload_coeff]
  change IdentifyW6.lift (((withQ base (prefixQ (prefixOf stored H pub step (15+j.val)))).round j).coeff k.val) = _
  rw [round_causal base _ (runQ stored H pub step base root root2 c1 c2 hs) j
    (prefixQ_read stored H pub step base root root2 c1 c2 hs _ 14 (by omega))
    (fun i hi => prefixQ_read stored H pub step base root root2 c1 c2 hs _ _ (by change 15+i.val < 15+j.val; omega))]

/-- The row-25 payload computed after all ten round challenges. -/
def row25 (r : RustSem) (P : LiteralTranscript.Prefix) : CircleRecordCodec.Payload 0 :=
  let rr := withQ r (prefixQ P)
  beforeZ0 (rr.claimsFn rr.alpha)
    (fun l => LibraW6.extraRust (LibraW6.dcOf (rr.cols l)) (rr.alpha 8) (rr.alpha 9))

theorem h25 :
    row25 base (prefixOf stored H pub step 25) =
      let r := withQ base (runQ stored H pub step base root root2 c1 c2 hs)
      beforeZ0 (r.claimsFn r.alpha)
        (fun l => LibraW6.extraRust (LibraW6.dcOf (r.cols l)) (r.alpha 8) (r.alpha 9)) := by
  have he : prefixQ (prefixOf stored H pub step 25) = runQ stored H pub step base root root2 c1 c2 hs :=
    funext (fun i => prefixQ_read stored H pub step base root root2 c1 c2 hs 25 i i.isLt)
  unfold row25
  rw [he]

end Run
#print axioms unlift_lift
#print axioms payload_claim
#print axioms payload_coeff
#print axioms sample_causal
#print axioms oracle_causal
#print axioms round_causal
#print axioms claim_semAt
#print axioms coeff_semAt
#print axioms maskSum_withQ
#print axioms prefixQ_read
#print axioms h14
#print axioms hcoef
#print axioms h25
end AspisRefine.PayloadW10
