import V1InstalledTR

noncomputable section
open Classical
namespace V1Close
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.ComposeReplayX PTOP.ComposeInstance42P
open PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.T1AssemblyPivot
open PTOP.ComposeChallenge40P PTOP.ComposeSeparation36sP
open PTOP PTOP.ComposeCheckZero PTOP.ComposeInstance44P PTOP.ComposeFactor33P
open PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic18P
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LinkModel
open PTOP.ComposeFinal52P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode preludeCode semanticCode

attribute [local irreducible] publicTRPositions finiteReader publicTCReader Finset.univ
attribute [-instance] Subtype.instDecidableEq

section Installed
variable {F E : Type} [Field F] [Field E] [Fintype F]
    (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (early : List Q4 → Bool) (trace guard : PublicChallenges7 → Bool)
    (weights : OpeningMaterial21 → E5 → Bool) (evaluation : Vector5 256 → Bool)

set_option hygiene false in
local notation "S" => I52 pivot g base layout words tower ext pre index variant terminal data
  publicInput history domain queryPoint foldPoint early trace guard weights evaluation

/-- The actual full publisher law now has no coverage assumption: both TC
and TR obligations are supplied by the installed witness facts. This is the
passing-early-guard branch; an always-refusing guard uses the separate kernel. -/
theorem installed_fullPublication_law (pc : PC50) (store : Store)
    (hguard : sourcePublicCheck publicInput = true)
    (entry : EntersMaterial44 (withCoins50 S pc) store)
    (hpivot : pivot ∉ g.inactive)
    (facts : witnessValidClear_added pivot g base layout words tower pre index variant terminal)
    (hw : ∀ m k, weights m k = true) (he : ∀ v, evaluation v = true)
    (alpha : List Q4) (length : alpha.length = 10) (pass : early alpha = true)
    {Pi : Type} (publish0 : Publication → Pi) (pv nonce : State) :
    ∃ hTC : CoversReplayTC (guarded33 (withCoins50 S pc) store),
      ∀ (t : TCs42 (withCoins50 S pc) store) (fields : URecord F 22 × V F E 10 64 22),
        push uniform (publishX g (canonicalRep22 base words tower) ext (withCoins50 S pc) store
          publish0 pv nonce (t,fields)) =
        push uniform (publicPublication g (canonicalRep22 base words tower) ext
          (pubView (withCoins50 S pc) store) publish0 pv nonce
          (publicTCReader (t ∘ replayTCIn (guarded33 (withCoins50 S pc) store) hTC)) fields) := by
  let hTC := installed_replayTC_coverage pivot g base layout words tower ext pre index variant terminal
    data publicInput history domain queryPoint foldPoint early trace guard weights evaluation
    pc store hguard entry hpivot facts hw he alpha length pass
  refine ⟨hTC,?_⟩
  intro t fields
  have hTR : CoversTR (guarded33 (withCoins50 S pc) store)
      (publicTRPositions (decodePublic40 (publicTCReader
        (t ∘ replayTCIn (guarded33 (withCoins50 S pc) store) hTC))).queries) :=
    installed_TR_coverage pivot g base layout words tower ext pre index variant terminal
      data publicInput history domain queryPoint foldPoint early trace guard weights evaluation
      pc store hguard entry hpivot facts hw he alpha length pass _
  exact publishX_public_law g (canonicalRep22 base words tower) ext publish0 pv nonce fields
    (withCoins50 S pc) store t hTC hTR

end Installed

#print axioms installed_fullPublication_law
end V1Close
