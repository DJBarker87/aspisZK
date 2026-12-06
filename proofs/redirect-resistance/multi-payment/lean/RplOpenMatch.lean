import RplOpenLen
import AspisRRSeam3ProviderB

/-! Proof of `AspisRR.Seam3.Provider.CallDrawOpeningsMatch` (all three parts)
for `ManySpend.Rpl.provider`'s own `callDraw`. -/

noncomputable section
open Classical
namespace ManySpend.Rpl.Openings
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.Rpl.B2c ManySpend.Rpl.B4
open AspisRR.BlitzAll7 AspisRR.Seam3.Provider
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

attribute [local irreducible] callDraw callStore tapeExpect simLaw

section OpenMatch
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

private theorem pubOf50_opening_match
    (tc : ReplayTC → State)
    (trFn : PublicTR (decodePublic40 (publicTCReader tc)).queries → State)
    (D : Full F E 10 64 22)
    (r : Fin pathsPerCall)
    (hpos : 0 < (pubOf50 g (canonicalRep22 base words tower) ext
      (decodePublic40 (publicTCReader tc)).queries
      (finiteReader (publicTRPositions (decodePublic40 (publicTCReader tc)).queries) trFn) D).openings.length) :
    let pub := pubOf50 g (canonicalRep22 base words tower) ext
      (decodePublic40 (publicTCReader tc)).queries
      (finiteReader (publicTRPositions (decodePublic40 (publicTCReader tc)).queries) trFn) D
    let t : Fin 3 := ⟨r.val / 22, by have := r.isLt; unfold pathsPerCall at this; omega⟩
    let qIdx : Nat := (r.val % 22) % pub.openings.length
    let o := opening (pub.openings[qIdx]'(Nat.mod_lt _ hpos)) t
    let qs := (decodePublic40 (publicTCReader tc)).queries
    let q := qs.getD (r.val % 22) 0
    o.position = (if t.val = 0 then q else if t.val = 1 then q else q / 4) ∧
    o.leaf.salt = trFn (rplLeafCoord tc r) := by
  dsimp only
  have hr_mod : r.val % 22 < 22 := Nat.mod_lt _ (by decide)
  have hr_div : r.val / 22 < 3 := by have := r.isLt; unfold pathsPerCall at this; omega
  have hlen' : (openingsOf50 (canonicalRep22 base words tower) ext
      (decodePublic40 (publicTCReader tc)).queries
      (finiteReader (publicTRPositions (decodePublic40 (publicTCReader tc)).queries) trFn) D).length = 22 := by
    simp [openingsOf50]
  have hget : (pubOf50 g (canonicalRep22 base words tower) ext
      (decodePublic40 (publicTCReader tc)).queries
      (finiteReader (publicTRPositions (decodePublic40 (publicTCReader tc)).queries) trFn) D).openings[
      (r.val % 22) % (pubOf50 g (canonicalRep22 base words tower) ext
      (decodePublic40 (publicTCReader tc)).queries
      (finiteReader (publicTRPositions (decodePublic40 (publicTCReader tc)).queries) trFn) D).openings.length]'(Nat.mod_lt _ hpos) =
      (openingsOf50 (canonicalRep22 base words tower) ext
      (decodePublic40 (publicTCReader tc)).queries
      (finiteReader (publicTRPositions (decodePublic40 (publicTCReader tc)).queries) trFn) D)[r.val % 22]'(by
        rw [hlen']; exact hr_mod) := by
    simp only [pubOf50, hlen', Nat.mod_eq_of_lt hr_mod]
  rw [hget]
  by_cases h0 : r.val / 22 = 0
  · have hcoord := (rplLeafCoord tc r).property
    simp only [rplLeafCoord, h0, ↓reduceIte] at hcoord ⊢
    simp only [opening, Fin.ext_iff, Fin.val_zero, h0, ↓reduceIte, openingsOf50, List.getElem_ofFn,
      finiteReader, dif_pos hcoord, and_self]
  · by_cases h1 : r.val / 22 = 1
    · have hcoord := (rplLeafCoord tc r).property
      simp only [rplLeafCoord, h1, Nat.one_ne_zero, ↓reduceIte] at hcoord ⊢
      simp only [opening, Fin.ext_iff, Fin.val_zero, Fin.val_one, h1, ↓reduceIte,
        Nat.one_ne_zero, openingsOf50, List.getElem_ofFn, finiteReader, dif_pos hcoord, and_self]
    · have h2 : r.val / 22 = 2 := by omega
      have hcoord := (rplLeafCoord tc r).property
      simp only [rplLeafCoord, h0, h1, ↓reduceIte] at hcoord ⊢
      simp only [opening, Fin.ext_iff, Fin.val_zero, Fin.val_one, h0, h1, h2, ↓reduceIte,
        OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, openingsOf50, List.getElem_ofFn,
        finiteReader, dif_pos hcoord, and_self]

/-- Umbrella theorem for `AspisRR.Seam3.Provider.CallDrawOpeningsMatch` (all three parts)
at `ManySpend.Rpl.provider`'s own `callDraw`. -/
theorem rpl_provider_callDrawOpeningsMatch :
    CallDrawOpeningsMatch pivot g base words layout tower ext terminal
      queryPoint foldPoint earlyGuard traceGuard guard4 := by
  intro v pc dig tape j pub replay hdraw
  obtain ⟨fields, rfl⟩ := callDraw_published_pubOf50 pivot g base words layout tower ext terminal
    queryPoint foldPoint earlyGuard traceGuard guard4 v pc dig tape j pub replay hdraw
  refine ⟨by simp [pubOf50, openingsOf50], ?_⟩
  intro p hpos
  dsimp only
  have hp := pubOf50_opening_match g base words tower ext
    (tape j).tc (tape j).tr (injectU fields.1 + fields.2.2) p hpos
  dsimp only at hp
  refine ⟨fun _ => hp, ?_⟩
  intro p' hne
  have hp' := pubOf50_opening_match g base words tower ext
    (tape j).tc (tape j).tr (injectU fields.1 + fields.2.2) p' hpos
  dsimp only at hp'
  have hne' :
      let qs := (decodePublic40 (publicTCReader (tape j).tc)).queries
      let t₁ : Fin 3 := ⟨p.val / 22, by have := p.isLt; unfold pathsPerCall at this; omega⟩
      let t₂ : Fin 3 := ⟨p'.val / 22, by have := p'.isLt; unfold pathsPerCall at this; omega⟩
      let q₁ := qs.getD (p.val % 22) 0
      let q₂ := qs.getD (p'.val % 22) 0
      let pos₁ := if t₁.val = 0 then q₁ else if t₁.val = 1 then q₁ else q₁ / 4
      let pos₂ := if t₂.val = 0 then q₂ else if t₂.val = 1 then q₂ else q₂ / 4
      (t₁.val, pos₁) ≠ (t₂.val, pos₂) := by
    dsimp only
    rwa [← hp.1, ← hp'.1]
  exact ⟨rplLeafCoord_ne_of_tree_pos_ne (tape j).tc p p' hne', hp.2, hp'.2⟩

end OpenMatch
end ManySpend.Rpl.Openings
end
#print axioms ManySpend.Rpl.Openings.rpl_provider_callDrawOpeningsMatch
