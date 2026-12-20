import F2NightContactSource
import F2NightTableDirectCost

/-! Identify the publication and ordered table prefix used by the width-16
extractor with the corresponding occurrence in the simulated log. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealWitnessGame AspisRR.RealSimSplit AspisRR.RealAssemble AspisWX
open AspisE2E.F2Count AspisE2E.F2CountExt AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisRREnv (realSourceParser)
open AspisR1.SpendRelation (Wspend)
open AspisE2E.F2Fac (answer routed typed Matches)
open AspisE2E.WitnessHardnessN1 (Key)
open ManySpend.Multi ManySpend.RrFix PTOP.R2L
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open ManySpend (Request)

variable {Secrets Witness Publication Store SimStore Seed Sample SimSample W' : Type}
variable (RP : ProgProvider Secrets AspisRR.Public Witness Request Publication Bytes State Unit Store SimStore Seed Sample SimSample)
variable (E : Environment AspisRR.Public Witness Publication Bytes State Unit Seed)
variable (x0 : AspisRR.Public) (p : Explicit AspisRR.Public Witness Request Publication Bytes State Unit)
variable (F : PState → PState)
variable (d : Draw Secrets Bytes State Seed)

set_option hygiene false in
local notation "O" => pubOracle RP.base d.family
set_option hygiene false in
local notation "C" => forget (inducedKDF F) p
set_option hygiene false in
local notation "J" => (run F (campaignPhase RP E () x0 O (wview d) p)).1.journal
set_option hygiene false in
local notation "L" => simLog RP E () C d

theorem campaignPhase_contact_projections :
    firstContactPos RP.base realSourceParser (entries J) = firstContactPos RP.base realSourceParser L ∧
      cTbl J = cTbl (simJournal RP E () C d) ∧
      ∀ (pos j : Nat) (pub : Publication) (ok : Bool), (entries J)[pos]? = some (Entry.event (Event.submitted j pub ok)) ↔
        L[pos]? = some (Entry.event (Event.submitted j pub ok)) := by
  have hJ : (J).map (scrubJ x0) = (simJournal RP E () C d).map (scrubJ x0) := by
    rw [campaignPhase_eval, advTree, ← qeval_erase, erase_compileJ]
    exact (qrunJ_sim RP E d x0 C () RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty).1
  have hL : (entries J).map (scrub x0) = (L).map (scrub x0) := by
    rw [← entries_scrubJ, hJ, entries_scrubJ]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← firstContactPos_scrub RP.base realSourceParser x0, hL, firstContactPos_scrub]
  · rw [← cTbl_scrubJ x0, hJ, cTbl_scrubJ]
  · intro pos j pub ok
    rw [← getElem?_scrub_submitted x0 (entries J), hL, getElem?_scrub_submitted]

variable (ext : PermExtract Bytes State Publication W')

theorem campaignPhase_scan_selected_input (pos j : Nat) (pub : Publication)
    (hs : firstContactPos RP.base realSourceParser L = some pos)
    (hp : L[pos]? = some (.event (.submitted j pub true))) :
    scanPhase RP realSourceParser ext (run F (campaignPhase RP E () x0 O (wview d) p)) =
      (ext (cTbl (simJournal RP E () C d) (pos + 1)) pub).map
        (fun w => w.toList.map (fun w => (RP.base.publicationStatement pub, w))) := by
  obtain ⟨hc, ht, he⟩ := campaignPhase_contact_projections RP E x0 p F d
  unfold scanPhase permScan
  simp only [hc, hs, (he pos j pub true).mpr hp, ht]
  congr 1
  funext w
  cases w <;> rfl

theorem campaignPhase_scan_no_contact
    (h : firstContactPos RP.base realSourceParser L = none) :
    scanPhase RP realSourceParser ext (run F (campaignPhase RP E () x0 O (wview d) p)) = .ret [] := by
  unfold scanPhase permScan
  rw [(campaignPhase_contact_projections RP E x0 p F d).1, h]

set_option hygiene false in
local notation "Metered" => run F (campaignPhaseDirect RP E () x0 O (wview d) p)

/-- Recover the input to the actual scan attached to the metered prefix
and the source request carrying the matched compiler nullifier. -/
theorem meteredPhase_scan_contact_roster
    (extract : Extractor (Witness := Wspend) (Publication := Publication) (Q := Bytes) (A := State))
    (pos : Nat)
    (hpos : firstContactPos RP.base realSourceParser (entries (Metered).1.1.journal) = some pos)
    (cs : List CompiledPayment) (hn : 0 < cs.length)
    (hO : Function.uncurry O = answer (routed cs hn))
    (hreturned : ∀ i : Fin cs.length, I3.CompileReturn32 cs[i].payment cs[i].compiled)
    {NU : Nat} (keys : Fin NU → Key) (salts : Fin NU → List Key)
    (hRoster : ∀ i : Fin cs.length, ∃ (user : Fin NU) (slot : Nat),
      traceInputKey cs[i].compiled = keys user ∧
        (salts user)[slot]? = some (traceInputSalt cs[i].compiled)) :
    ∃ (pub : Publication) (s u : AspisRREnv.RealStatementTy), ∃ (h : FirstSharedHanded (sharedWith s) O
        (witnessAdversaryFirst RP E realSourceParser () x0 C extract (wview d)) u),
      let row := fixedEntry cs.length hn h.request.note
      ∃ (user : Fin NU) (slot : Nat),
        realSourceParser.parse (RP.base.publicationStatement pub) = some s ∧
        h.publicInput = routed cs hn h.request.note ∧
        (salts user)[slot]? = some (traceInputSalt cs[row].compiled) ∧
        s.nullifier = R0P.nullifierHash (keys user) (traceInputSalt cs[row].compiled) ∧
        Matches (salts user) (keys user) (typed cs[row]) (some slot) ∧
        scanPhase RP realSourceParser ext ((Metered).1.1, (Metered).2) =
          (ext (cTbl (simJournal RP E () C d) (pos + 1)) pub).map
            (fun w => w.toList.map (fun w => (RP.base.publicationStatement pub, w))) := by
  have he := campaignPhaseDirect_run RP E () x0 O (wview d) p F
  have hj := congrArg (fun z => z.1.journal) he
  dsimp only at hj
  rw [hj, (campaignPhase_contact_projections RP E x0 p F d).1] at hpos
  obtain ⟨j, pub, s, u, h, _, _, user, slot, hp, hs, _, _, hr, hslot, hnf, hm⟩ :=
    firstObservation_contact_roster RP E x0 C extract d cs hn pos hpos hO hreturned keys salts hRoster
  refine ⟨pub, s, u, h, user, slot, hs, hr, hslot, hnf, hm, ?_⟩
  rw [he]
  exact campaignPhase_scan_selected_input RP E x0 p F d ext pos j pub hpos hp

#print axioms campaignPhase_contact_projections
#print axioms campaignPhase_scan_selected_input
#print axioms campaignPhase_scan_no_contact
#print axioms meteredPhase_scan_contact_roster
end AspisE2E.F2Night
