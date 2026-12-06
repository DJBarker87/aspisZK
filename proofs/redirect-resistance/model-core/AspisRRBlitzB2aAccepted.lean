import AspisRRBlitzB2aModel
import AspisRRKS117Order

/-! Acceptance discharges the constructor schedule for arbitrary inputs. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2a
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4

theorem accepted_valid_rows (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Input)
    (accepted : (eval H (AspisR33.HitMass.verifier D AspisRR.RealKSBridge.dsep i)).2 = true) :
    ModelValidRows D H i := by
  have ha : (eval H (AspisR33.HitMass.original D AspisRR.RealKSBridge.dsep (.done i))).2.2 = true := by
    simpa only [AspisR33.HitMass.original, eval_bind, eval] using accepted
  intro n hn
  change UnifiedSampler.messageValid n
    (LiteralTranscript.erase (AspisR33.effectiveMessage D i.stored H i.statement i.proof n))
  by_cases early : n < 33
  · rw [AspisR33.effectiveMessage_eq, AspisR33.effectiveProof_off33 D _ H _ _ n (by omega)]
    exact AspisRR.RoundKS115.accepted_messages D (.done i) H ha n early
  · have payload : ∃ b, LiteralTranscript.erase
        (AspisR33.effectiveProof D i.stored H i.statement i.proof n) = .payload b :=
      AspisRR.RoundKS117.accepted_payloads D (.done i) H ha n (by omega) hn
    obtain ⟨b, hb⟩ := payload
    rw [AspisR33.effectiveMessage_eq, hb]
    cases n with
    | zero => omega
    | succ n => trivial

theorem accepted_rows_provenance (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Input)
    (accepted : (eval H (AspisR33.HitMass.verifier D AspisRR.RealKSBridge.dsep i)).2 = true)
    (n : Nat) (hn : n < 40) (q : Bytes)
    (hq : q ∈ (eval H (rowProgram D H i n)).1.map Prod.fst) :
    (∃ root, q = AspisRR.Fixed.semanticStartAddress i.statement root) ∨
      ∃ a ∈ (verifierLog D H i).map Prod.fst, ∃ j : Fin 5,
        AspisRR.RoundKS60.nodeCTarget j q = some (H a) :=
  model_rows_provenance D H i (accepted_valid_rows D H i accepted) n hn q hq

/-- The exact remaining local alternatives under a programmed oracle: an
initial frame, or an already-patched predecessor. They contain no probability
or collision assertion. -/
def RowObstruction (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (ps : List (Bytes × State × Nat)) (i : Input) (q : Bytes) : Prop :=
  (∃ root, q = AspisRR.Fixed.semanticStartAddress i.statement root) ∨
    ∃ a ∈ (verifierLog D (HonestCall.Rev2.effective ps H) i).map Prod.fst,
      HonestCall.Rev2.findPatch ps a ≠ none ∧ ∃ j : Fin 5,
        AspisRR.RoundKS60.nodeCTarget j q = some (HonestCall.Rev2.effective ps H a)

/-- All non-obstructed contacts are paid by a raw-oracle target hit. The
embedding premise is only the coupled interpreter's unpatched-read receipt. -/
theorem programmed_row_contact {O : Type} (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (ps : List (Bytes × State × Nat)) (i : Input) (v : View Bytes State O)
    (accepted : (eval (HonestCall.Rev2.effective ps H)
      (AspisR33.HitMass.verifier D AspisRR.RealKSBridge.dsep i)).2 = true)
    (embed : ∀ a ∈ (verifierLog D (HonestCall.Rev2.effective ps H) i).map Prod.fst,
      HonestCall.Rev2.findPatch ps a = none → (a, H a) ∈ v.1)
    (points : Bytes → Prop) (T : List State) (cover : ParsedTargetCover points T)
    (n : Nat) (hn : n < 40) (q : Bytes)
    (hq : q ∈ (eval (HonestCall.Rev2.effective ps H)
      (rowProgram D (HonestCall.Rev2.effective ps H) i n)).1.map Prod.fst)
    (hit : points q) :
    RowObstruction D H ps i q ∨ AspisRR.RealReuseKS.TargetHit T v := by
  rcases accepted_rows_provenance D _ i accepted n hn q hq with initial | ⟨a, ha, j, hj⟩
  · exact Or.inl (Or.inl initial)
  · by_cases raw : HonestCall.Rev2.findPatch ps a = none
    · right
      refine ⟨(a, H a), embed a ha raw, cover q hit j _ ?_⟩
      simpa only [HonestCall.Rev2.effective, raw] using hj
    · exact Or.inl (Or.inr ⟨a, ha, raw, j, hj⟩)

end AspisRR.BlitzB2a
#check AspisRR.BlitzB2a.accepted_valid_rows
#print axioms AspisRR.BlitzB2a.accepted_valid_rows
#check AspisRR.BlitzB2a.accepted_rows_provenance
#print axioms AspisRR.BlitzB2a.accepted_rows_provenance
#check AspisRR.BlitzB2a.programmed_row_contact
#print axioms AspisRR.BlitzB2a.programmed_row_contact
