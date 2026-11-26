import AspisPrivacyCertificate63_70kh
import ComposeReadback50aP
import AspisPrivacyCertificate63_70jn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeReadback47P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic27P PTOP.ComposeArithmetic23P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- Query extraction from the original successful challenge assembly. -/
theorem challenges_queries70 (sem : Semantic.Success) (sc : SumResult4) (circ : CircleResult4)
    (op : OpeningResult6) (received : PublicChallenges7) (qr : QueryReceipt5)
    (challenges : challenges7 sem sc circ op = some received) (query : op.queries = some qr) :
    received.queries = qr.outcome.positions := by
  unfold challenges7 at challenges
  rw [query] at challenges
  cases h0 : op.first[0]? <;> cases h1 : op.first[1]? <;> cases h2 : op.first[2]? <;>
    cases h3 : op.second <;> cases hr : op.rho <;>
    simp [h0,h1,h2,h3,hr] at challenges
  subst received
  rfl

theorem native_publishing_queries70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (gu : Good65 s0 store publish0 Dc67 x u) (gv : Good65 s0 store publish0 Dc67 x v)
    (cl : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (k : Fin 8) (pu pv : Publication)
    (hu : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pu)
    (hv : (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pv) : pu.queries = pv.queries := by
  let HU := nativeHash68 s0 store x u
  let HV := nativeHash68 s0 store x v
  let sU := withCoins50 s0 (jointCoins62 u)
  let sV := withCoins50 s0 (jointCoins62 v)
  let gU : GamePublication := ⟨pu,transcriptAnswersX (nativeReader62 (nativeHistory68 s0 store x u) k.val)⟩
  let gV : GamePublication := ⟨pv,transcriptAnswersX (nativeReader62 (nativeHistory68 s0 store x v) k.val)⟩
  obtain ⟨precheck,targetU,reachedU,⟨qU⟩⟩ := native_published_stage63 sU store HU k.val pu hu
  obtain ⟨_,targetV,reachedV,⟨qV⟩⟩ := native_published_stage63 sV store HV k.val pv hv
  have answers := (native_publishing_transcript_answers70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv).2
  have answer (n : Nat) : gU.answer10 n = gV.answer10 n := congrArg (fun xs : List State => xs[n]?.getD zero) answers
  have payload : gU.payload10 31 = gV.payload10 31 := by
    rw [game_payload_record70,game_payload_record70]
    exact (native_publishing_record_fields70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv).2.2.2 31 (by omega) (by omega)
  have pairs : scannerPair10 gU = scannerPair10 gV := by
    funext i
    simp only [scannerPair10,answer]
  have scanner : scanner10 gU = scanner10 gV := by simp only [scanner10,answer,payload,pairs]
  have queryU : qU.op.queries = some (scanner10 gU) := native_scanner_receipt63 HU sU store precheck k.val targetU reachedU pu qU
  have queryV : qV.op.queries = some (scanner10 gV) := native_scanner_receipt63 HV sV store precheck k.val targetV reachedV pv qV
  calc
    pu.queries = qU.received.queries := pub_queries47 HU sU k.val targetU pu qU
    _ = (scanner10 gU).outcome.positions := challenges_queries70 qU.sem qU.sc qU.circ qU.op qU.received _ qU.challenges queryU
    _ = (scanner10 gV).outcome.positions := congrArg (fun qr : QueryReceipt5 => qr.outcome.positions) scanner
    _ = qV.received.queries := (challenges_queries70 qV.sem qV.sc qV.circ qV.op qV.received _ qV.challenges queryV).symm
    _ = pv.queries := (pub_queries47 HV sV k.val targetV pv qV).symm

#print axioms challenges_queries70
#print axioms native_publishing_queries70
end PTOP.AspisPrivacyCertificate62
