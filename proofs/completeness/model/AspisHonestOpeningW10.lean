import AspisHonestComposeW9
import AspisHonestPackedW10

/-! Join the actual restored data to MatchW9 through payloads and sparse openings.
No full restored-word equality is used. Payload computation and committed-encoder
correspondence are explicit remaining source obligations, not discharged by this join. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.OpeningW10
open FS FS2 FS2.Duplex AspisV8R19.SourceDuplexStep AspisWideTower AspisR1
open AspisV8R19.DuplexFrames
open HonestTranscriptW5 HonestSemanticReadW5 HonestOpeningReadW5 ComposeW8
open HonestOpeningClaims HonestOpeningFolds

variable (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (step : Step) (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (root : State) (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (hs : SemRows stored H pub step semRule root c1 c2)

def lowChallenges : List SemanticCoefficientCodec.LowWide :=
  List.ofFn (fun i => lowOf (chQOf stored H pub step semRule root c1 c2 hs i))

def runRows : Rows := HonestOpeningRows.rows
  (lowChallenges stored H pub step semRule root c1 c2 hs)
  (g stored H pub step 25) (g stored H pub step 26)

theorem challenges_read (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) :
    (lowChallenges stored H pub step semRule root c1 c2 hs).map Subtype.val =
      (semPairs stored H pub step semRule p q).map Prod.snd := by
  rw [IdentifyW6.pairs_snd]
  simp only [lowChallenges, List.map_ofFn]
  congr 1
  funext i
  exact (ch_clause stored H pub step semRule root c1 c2 hs i).symm

theorem functionals_read (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144) :
    (viewOf stored H pub step semRule p q).functionals =
      F (runRows stored H pub step semRule root c1 c2 hs) ∧
    (viewOf stored H pub step semRule p q).baseFunctional =
      F0 (runRows stored H pub step semRule root c1 c2 hs) := by
  have he := HonestOpeningRows.functionals_read
    (lowChallenges stored H pub step semRule root c1 c2 hs)
    (g stored H pub step 25) (g stored H pub step 26)
  rw [challenges_read stored H pub step semRule root c1 c2 hs p q] at he
  dsimp only [viewOf, viewAt, runRows, HonestOpeningRows.circles] at he ⊢
  exact ⟨he.1.symm, he.2.symm⟩

theorem offWV_of (m : Coeffs) (rr : Rows) (ga ka a0 a1 : WideExact) (rt : State)
    (o : SelectedOpeningData.Payloads)
    (W : Fin 29 → Fin 1048576 → WideExact) (V' : Fin 262144 → WideExact)
    (ff : Fin 6 → ConcreteBinding.Functional WideExact) (f0 : ConcreteBinding.Functional WideExact)
    (ho : o = payloads m rr ga ka a0 a1 rt) (hf : ff = F rr) (hf0 : f0 = F0 rr) :
    MatchW9.OffWV (SelectedOpeningData.data o W V' ff f0 ga ka a0 a1)
      (HonestOpeningMatches.matching m rr ga ka a0 a1 rt) := by
  subst o ff f0
  rfl

/-- The join applies at every query vector. It does not infer the payload or encoder
facts from a source function name: those are the explicit `ho` and `hw` premises. -/
theorem match_of_rows
    (m : Coeffs) (o : SelectedOpeningData.Payloads) (rt : State)
    (q : Fin 22 → Fin 262144) (sp : SemanticPrefixCodec.Full)
    (w1 : LiteralTranscript.C1Word) (w2 : LiteralTranscript.C2Word)
    (s : Nat → Nat → State) (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair)
    (ho : o = payloads m (runRows stored H pub step semRule root c1 c2 hs)
      (g stored H pub step 27) (g stored H pub step 28)
      (g stored H pub step 29) (g stored H pub step 30) rt)
    (hw : LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK w1 w2 =
      HonestOpeningMatches.W m) :
    let p := PackedW10.result q root sp o w1 w2
      (V m (g stored H pub step 27) (g stored H pub step 29)) s n0 n1 n2 pairs
    MatchW9.MatchW9 (dataOf stored H pub step o semRule p q) q
      (batch m (g stored H pub step 27)) := by
  dsimp only
  let p := PackedW10.result q root sp o w1 w2
    (V m (g stored H pub step 27) (g stored H pub step 29)) s n0 n1 n2 pairs
  have hf := functionals_read stored H pub step semRule root c1 c2 hs p q
  refine ⟨m, runRows stored H pub step semRule root c1 c2 hs,
    g stored H pub step 27, g stored H pub step 28,
    g stored H pub step 29, g stored H pub step 30, rt, ?_, ?_, rfl⟩
  · exact offWV_of m _ _ _ _ _ rt o _ _ _ _ ho hf.1 hf.2
  · refine ⟨?_, ?_, ?_⟩
    · intro k l slot
      have he := PackedW10.word_fibre q root sp o w1 w2
        (V m (g stored H pub step 27) (g stored H pub step 29)) s n0 n1 n2 pairs
        ExactBaseProjection.embed LiteralOpeningView.eK l k slot
      rw [hw] at he
      exact he
    · intro k
      exact PackedW10.folded_query q root sp o w1 w2
        (V m (g stored H pub step 27) (g stored H pub step 29)) s n0 n1 n2 pairs k
    · intro k slot
      exact PackedW10.folded_fibre q root sp o w1 w2
        (V m (g stored H pub step 27) (g stored H pub step 29)) s n0 n1 n2 pairs k slot

#print axioms challenges_read
#print axioms functionals_read
#print axioms offWV_of
#print axioms match_of_rows
end AspisRefine.OpeningW10
