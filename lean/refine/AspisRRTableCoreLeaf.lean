import AspisRRTableCoreSys
import AspisRRTableB4Defs

/-! Abstract level-0 leaf facts (`tbl6`): `core_leafSelfColl` and `core_leafStale`,
reduced to one row's `rowCallDraw` and `RowCallDrawOpeningsMatch`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TableCore

open HonestCall HonestCall.Rev2
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P PTOP.ComposeReadback50P
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic24P
open PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P PTOP.ComposeStaged32P
open PTOP.ComposeTerminal31P PTOP.ComposeInstance42P PTOP.PrivacyGame PTOP.PrivacyGame.Chain
open PTOP.T1AssemblyPivot PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open ManySpend ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.Root ManySpend.Rpl.Root2 ManySpend.Rpl.Root3
open ManySpend.Rpl.B4 ManySpend.PublicSampler ManySpend.PublicProvider
open AspisRR.Table AspisRR.TableB4

attribute [local irreducible] callDraw execute treeTasks

/-- Level-0 self-collision of `coreSlotSys` reduces to a salt collision in `tape`
via `saltedLeafAddress_salt_injT` and `RowCallDrawOpeningsMatch`. -/
theorem core_leafSelfColl
    {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (p : RowParams pivot F E)
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (hMatch : RowCallDrawOpeningsMatch p)
    (D : Finset Bytes) (defaultState : State)
    (info : (↥D → State) → Option CoreInfo)
    (priorReads earlierPatches : (↥D → State) → List Bytes)
    (table : ↥D → State)
    (v : PublicView) (pc : PC50) (dig : State) (tape : RowTape p)
    (hInfoDraw : ∀ j pub replay before,
      info table = some (j, pub, replay, before) →
      rowCallDraw p v pc dig tape = .inr (some (j, pub, replay)))
    (hColl : LevelSelfColl (coreSlotSys D defaultState info priorReads earlierPatches) table 0) :
    ∃ (j : Fin PTOP.CallLawPivot.K) (p₁ p₂ : Fin pathsPerCall),
      rplLeafCoordT (tape j).tc p₁ ≠ rplLeafCoordT (tape j).tc p₂ ∧
      (tape j).tr (rplLeafCoordT (tape j).tc p₁) =
      (tape j).tr (rplLeafCoordT (tape j).tc p₂) := by
  rcases hColl with ⟨p₁, h₁, hh₁, p₂, h₂, hh₂, hslot_ne, haddr_eq⟩
  have h10 : h₁ = ⟨0, by unfold levelsPerCall; omega⟩ := Fin.ext hh₁
  have h20 : h₂ = ⟨0, by unfold levelsPerCall; omega⟩ := Fin.ext (Nat.eq_zero_of_le_zero hh₂)
  rw [h10, h20] at hslot_ne haddr_eq
  cases hinfo : info table with
  | none =>
    exfalso
    dsimp only [coreSlotSys] at hslot_ne
    rw [hinfo] at hslot_ne
    exact hslot_ne rfl
  | some quad =>
    rcases quad with ⟨j, pub, replay, before⟩
    by_cases hpos : 0 < pub.openings.length
    · have hcd := hInfoDraw j pub replay before hinfo
      dsimp only [coreSlotSys] at hslot_ne haddr_eq
      rw [hinfo] at hslot_ne haddr_eq
      simp only [hpos, ↓reduceDIte, recChildAddrT, Nat.pow_zero, Nat.div_one] at hslot_ne haddr_eq
      have htp_ne :
          let t₁ : Fin 3 := pathTree p₁
          let t₂ : Fin 3 := pathTree p₂
          let o₁ := opening (pub.openings[(p₁.val % 22) % pub.openings.length]'(Nat.mod_lt _ hpos)) t₁
          let o₂ := opening (pub.openings[(p₂.val % 22) % pub.openings.length]'(Nat.mod_lt _ hpos)) t₂
          (t₁.val, o₁.position) ≠ (t₂.val, o₂.position) := by
        dsimp only [pathTree]
        intro heq
        simp only [Prod.mk.injEq] at heq
        exact hslot_ne (by congr 1; exact heq.1; congr 1; exact heq.2)
      have hsalt_eq := saltedLeafAddress_salt_injT hBytesInj haddr_eq
      have ⟨hc_ne, hs1, hs2⟩ := ((hMatch v pc dig tape j pub replay hcd).2 p₁ hpos).2 p₂ htp_ne
      exact ⟨j, p₁, p₂, hc_ne, hs1.symm.trans (hsalt_eq.trans hs2)⟩
    · exfalso
      dsimp only [coreSlotSys] at hslot_ne
      rw [hinfo] at hslot_ne
      simp only [hpos, ↓reduceDIte] at hslot_ne
      exact hslot_ne rfl

/-- Level-0 prior hit of `coreSlotSys` reduces to an `outputReads62` hit of `rowCallDraw`
in `priorReads table ++ earlierPatches table` (abstract third conjunct of `hOwnerCausal`). -/
theorem core_leafStale
    {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (p : RowParams pivot F E)
    (D : Finset Bytes) (defaultState : State)
    (info : (↥D → State) → Option CoreInfo)
    (priorReads earlierPatches : (↥D → State) → List Bytes)
    (table : ↥D → State)
    (v : PublicView) (pc : PC50) (dig : State) (tape : RowTape p)
    (hSeenLt : (priorReads table ++ earlierPatches table).length < D.card)
    (hInfoDraw : ∀ j pub replay before,
      info table = some (j, pub, replay, before) →
      rowCallDraw p v pc dig tape = .inr (some (j, pub, replay)))
    (hHit : LevelPriorHit (coreSlotSys D defaultState info priorReads earlierPatches) table 0) :
    ∃ z ∈ outputReads62 (rowCallDraw p v pc dig tape),
      z.1 ∈ priorReads table ++ earlierPatches table := by
  rcases hHit with ⟨pIdx, h, hh0, hmem⟩
  have hh_eq : h = ⟨0, by unfold levelsPerCall; omega⟩ := Fin.ext hh0
  rw [hh_eq] at hmem
  have hdum := dummyAddrT_spec D (priorReads table ++ earlierPatches table)
    (exists_mem_not_mem_of_length_lt_cardT D _ hSeenLt)
  cases hinfo : info table with
  | none =>
    exfalso
    dsimp only [coreSlotSys, CallSlotSystem.priorSeen] at hmem
    rw [hinfo] at hmem
    simp only [recChildAddrT] at hmem
    exact hdum.2 hmem
  | some quad =>
    rcases quad with ⟨j, pub, replay, before⟩
    by_cases hpos : 0 < pub.openings.length
    · have hcd := hInfoDraw j pub replay before hinfo
      dsimp only [coreSlotSys, CallSlotSystem.priorSeen] at hmem
      rw [hinfo] at hmem
      simp only [hpos, ↓reduceDIte, recChildAddrT] at hmem
      let t : Fin 3 := ⟨pIdx.val / 22, by have := pIdx.isLt; unfold pathsPerCall at this; omega⟩
      let qIdx := (pIdx.val % 22) % pub.openings.length
      let qElt := pub.openings[qIdx]'(Nat.mod_lt _ hpos)
      let o := opening qElt t
      let H0 : Bytes → State := fun _ => 0
      let s0 : OracleState Bytes State := OracleState.empty
      let rc := ManySpend.Rpl.Root.rplRootCall pivot p.g p.base p.words p.layout p.tower p.ext
        p.terminal p.queryPoint p.foldPoint tape j pub H0 s0 t
      let beforeRC := finiteReader
        (publicTRPositions (decodePublic40 (publicTCReader (tape j).tc)).queries)
        (tape j).tr
      let afterO := (execute (effective s0.patches H0) (treeTasks pub) beforeRC).1
      let pathElt := childOf (openingPathAt 18 (replaceOpening afterO t o))
      have hpath_mem : pathElt ∈ rc.ownPaths := by
        unfold rc ManySpend.Rpl.Root.rplRootCall
        dsimp only
        apply List.mem_map.mpr
        refine ⟨openingPathAt 18 (replaceOpening afterO t o), ?_, rfl⟩
        unfold publishedOwn publishedOwnAt replacePublication
        apply List.mem_map.mpr
        refine ⟨PVSim.Causal.QueryOpening8.mk qElt.query
          (replaceOpening afterO 0 qElt.c1)
          (replaceOpening afterO 1 qElt.c2)
          (replaceOpening afterO 2 qElt.folded), ?_, ?_⟩
        · exact List.mem_map.mpr ⟨qElt, List.getElem_mem _, rfl⟩
        · have hopen : ∀ (t' : Fin 3),
              opening (PVSim.Causal.QueryOpening8.mk qElt.query
                (replaceOpening afterO 0 qElt.c1)
                (replaceOpening afterO 1 qElt.c2)
                (replaceOpening afterO 2 qElt.folded)) t' =
              replaceOpening afterO t' (opening qElt t') := by
            intro t'; fin_cases t' <;> rfl
          exact congrArg (openingPathAt 18) (hopen t)
      have hleaf_eq : openingLeaf pathElt =
          AspisRR.Fixed.saltedLeafAddress o.leaf.tag o.leaf.payload o.leaf.salt := by
        have hopen : ∀ (t' : Fin 3), opening (PVSim.Causal.QueryOpening8.mk qElt.query
            (replaceOpening afterO 0 qElt.c1)
            (replaceOpening afterO 1 qElt.c2)
            (replaceOpening afterO 2 qElt.folded)) t' =
          replaceOpening afterO t' (opening qElt t') := by intro t'; fin_cases t' <;> rfl
        dsimp only [pathElt, o]
        rw [← hopen t]
        exact openingLeaf_childOf_replace afterO qElt t
      obtain ⟨z, hz_mem, hz_eq⟩ := rplRootCall_leaf_in_outputReads62 pivot p.g p.base p.words
        p.layout p.tower p.ext p.terminal p.queryPoint p.foldPoint
        p.earlyGuard p.traceGuard p.guard4 v pc dig tape j pub replay hcd H0 s0 t pathElt hpath_mem
      exact ⟨z, hz_mem, by rw [hz_eq, hleaf_eq]; exact hmem⟩
    · exfalso
      dsimp only [coreSlotSys, CallSlotSystem.priorSeen] at hmem
      rw [hinfo] at hmem
      simp only [hpos, ↓reduceDIte, recChildAddrT] at hmem
      exact hdum.2 hmem

end AspisRR.TableCore

#check @AspisRR.TableCore.core_leafSelfColl
#print axioms AspisRR.TableCore.core_leafSelfColl
#check @AspisRR.TableCore.core_leafStale
#print axioms AspisRR.TableCore.core_leafStale
