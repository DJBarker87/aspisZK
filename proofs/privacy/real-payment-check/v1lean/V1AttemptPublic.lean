import V1DecodedExpectation
import V1VisibleKernel

noncomputable section
open Classical
namespace V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.TypedSpecPivot PTOP.TypedAssemblyPivot PTOP.T1AssemblyPivot
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.ComposeStaged32P PTOP.ComposeTerminal31P
open PTOP.ComposeReplayX PTOP.ComposeInstance42P PTOP.ComposeArithmetic22P
open PTOP.ComposeFactor33P PTOP.ComposeChallenge40P
open PTOP.SpecAttempt (Public)
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
attribute [local irreducible] publicTRPositions finiteReader publicTCReader replayTCIn Finset.univ
attribute [-instance] Subtype.instDecidableEq

/-- The finite comparison attempt, decoded to its full publication, equals
one public-tape kernel. The only source-visibility premises are the two cover
facts, separately discharged for an installed call in the passing branch. -/
theorem finite_attempt_public {F E A B C D J Pi : Type}
    [Field F] [Field E] [Fintype F] [Fintype E]
    [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    [Fintype J] [Nonempty J]
    (pivot : Fin 10 → Bool) (base : Subfield F)
    (aSource : A →+ Columns F 10) (bSource : B →+ Columns F 10)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (s : CallInputs21 C D) (st : Store) (publish0 : Publication → Pi) (pv : State)
    (joint : J → Option (A × B)) (e : Environment32 Unit)
    (k : Nat) (hk : k < 8)
    (hTC : CoversReplayTC (guarded33 s st))
    (hTR : ∀ tc, CoversTR (guarded33 s st) (publicTRPositions (decodePublic40 tc).queries))
    (test : Outcome31 (Pi × List (Bytes × State)) → ℚ) :
    expect (attemptLaw32 pivot base aSource bSource terminal bTyped
      (issued42 g rep ext queryPoint foldPoint s st) id joint
      (finitePublishX g rep ext s st publish0 pv k) e (gates42 s st) ())
      (test ∘ mapOutcomeX Subtype.val) =
    average (fun t : ReplayTC → State => average (fun tr =>
      let tc := publicTCReader t
      let emit := fun fields (_ : Unit) => publicPublication g rep ext (pubView s st)
        publish0 pv (s.data k).coins.1 tc fields tr
      let gates := gatesAt (publicChallengeGates s.arith4.extraMaskOk s.traceGuard s.guard4) tc
      push uniform joint none * test (render32 e gates emit () () () none) +
      (1-push uniform joint none) * publicFieldExpect pivot base aSource bSource terminal bTyped
        (publicIssued g rep ext queryPoint foldPoint tc)
        (fun y => test (render32 e gates emit () () () (some y))))) := by
  unfold finitePublishX
  rw [expect_attemptLaw_decoded pivot base aSource bSource terminal bTyped _ _ _ _
    (encodeReplayX g rep ext s st publish0 pv) Subtype.val]
  · simp only [id_eq,issued42_public]
    rw [gates42_public s st s.arith4.extraMaskOk s.traceGuard s.guard4 rfl rfl rfl]
    let K := fun (tc : Reader40) (emit : (URecord F 22 × V F E 10 64 22) → Pi × List (Bytes × State)) =>
      let gates := gatesAt (publicChallengeGates s.arith4.extraMaskOk s.traceGuard s.guard4) tc
      push uniform joint none * test (render32 e gates (fun fields (_ : Unit) => emit fields) () () () none) +
      (1-push uniform joint none) * publicFieldExpect pivot base aSource bSource terminal bTyped
        (publicIssued g rep ext queryPoint foldPoint tc)
        (fun y => test (render32 e gates (fun fields (_ : Unit) => emit fields) () () () (some y)))
    have hK : ∀ r r', decodeControl40 r = decodeControl40 r' → ∀ emit, K r emit = K r' emit := by
      intro r r' hr emit
      dsimp only [K,publicIssued,publicChallengeGates,gatesAt]
      rw [hr]
    have law := visible_kernel_public g rep ext publish0 pv (s.data k).coins.1 s st hTC hTR K hK
    exact law
  · intro tc y tr
    apply encodeReplay_valueX
    exact ⟨(⟨k,hk⟩,(tc,y),tr),rfl⟩

#print axioms finite_attempt_public
end V1Close
