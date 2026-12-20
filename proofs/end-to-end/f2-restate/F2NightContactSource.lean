import F2NightContactOccurrence
import F2NightRosterTrace

/-! Attribute the source occurrence of the selected contact to its routed
compiler input and, when supplied, to its roster key and salt slot. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealWitnessGame AspisRR.RealSimSplit AspisWX
open AspisE2E.F2Law
open AspisE2E.F2Fac (answer routed Matches typed)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisR1.SpendRelation (Wspend)
open AspisRREnv (RealStatementTy realSourceParser)
open ManySpend.Multi ManySpend.RrFix
open ManySpend (Request)
open PTOP.R2L

variable {Secrets Witness Publication Q A Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets AspisRR.Public Witness Request Publication Q A Unit Store SimStore Seed Sample SimSample)
variable [DecidableEq Q]
variable (E : Environment AspisRR.Public Witness Publication Q A Unit Seed)
variable (x0 : AspisRR.Public) (C : Campaign AspisRR.Public Witness Request Publication Q A Unit)
variable (extract : Extractor (Witness := Wspend) (Publication := Publication) (Q := Q) (A := A))
variable (d : Draw Secrets Q A Seed)
variable (cs : List CompiledPayment) (hn : 0 < cs.length)

set_option hygiene false in
local notation "O" => pubOracle RP.base d.family
set_option hygiene false in
local notation "P" => witnessAdversaryFirst RP E realSourceParser () x0 C extract (wview d)
set_option hygiene false in
local notation "L" => simLog RP E () C d

/-- This conclusion concerns the first matching source in the whole handed
list for the already selected submission. It also identifies the plan
match at that precise row and roster slot when the roster lookup is supplied. -/
theorem firstObservation_contact_roster (pos : Nat)
    (hpos : firstContactPos RP.base realSourceParser L = some pos)
    (hO : Function.uncurry O = answer (routed cs hn))
    (hreturned : ∀ i : Fin cs.length, I3.CompileReturn32 cs[i].payment cs[i].compiled)
    {NU : Nat} (keys : Fin NU → Key) (salts : Fin NU → List Key)
    (hRoster : ∀ i : Fin cs.length, ∃ (user : Fin NU) (slot : Nat),
      traceInputKey cs[i].compiled = keys user ∧
        (salts user)[slot]? = some (traceInputSalt cs[i].compiled)) :
    ∃ j pub s u, ∃ (h : FirstSharedHanded (sharedWith s) O P u) (checkedPos call : Nat),
      let row := fixedEntry cs.length hn h.request.note
      ∃ (user : Fin NU) (slot : Nat),
      L[pos]? = some (.event (.submitted j pub true)) ∧
      realSourceParser.parse (RP.base.publicationStatement pub) = some s ∧
      L[checkedPos]? = some (.event (.checked call h.publicInput true)) ∧
      honestStatements ((L).take checkedPos) = (honestStatements L).take h.handedIndex ∧
      h.publicInput = routed cs hn h.request.note ∧
      (salts user)[slot]? = some (traceInputSalt cs[row].compiled) ∧
      s.nullifier = R0P.nullifierHash (keys user) (traceInputSalt cs[row].compiled) ∧
      Matches (salts user) (keys user) (typed cs[row]) (some slot) := by
  obtain ⟨j, pub, s, u, h, i, call, hsub, hs, hcheck, hpre⟩ :=
    firstObservation_contact_occurrence RP E x0 C extract d pos hpos
  have ho : O = Function.curry (answer (routed cs hn)) := by
    funext c r
    exact congrFun hO (c, r)
  have hm : (h.request, h.publicInput) ∈ handedRequests O P := by
    rw [← requestReplies_handed]
    exact List.mem_filterMap.mpr ⟨(h.request, some h.publicInput),
      List.mem_of_getElem? h.getReply, rfl⟩
  have hm' : (h.request, h.publicInput) ∈ handedRequests (Function.curry (answer (routed cs hn))) P :=
    by simpa only [← ho] using hm
  have hp := (answer_handed_routed cs hn P _ _ hm').2
  let row := fixedEntry cs.length hn h.request.note
  obtain ⟨user, slot, hk, hslot⟩ := hRoster row
  have hmatch := trace_matches cs[row] (hreturned row) (keys user) (salts user) slot hk hslot
  obtain ⟨salt, hsalt, hnf⟩ :=
    routed_parse_selected_salt cs hn h.request.note (keys user) (salts user) slot u hmatch (hp ▸ h.parsed)
  have hsalt' := Option.some.inj (hsalt.symm.trans hslot)
  have hsame : s.nullifier = u.nullifier := (decide_eq_true_eq.mp h.testPassed)
  exact ⟨j, pub, s, u, h, i, call, user, slot, hsub, hs, hcheck, hpre, hp, hslot,
    hsame.trans (hsalt' ▸ hnf), hmatch⟩

#print axioms firstObservation_contact_roster
end AspisE2E.F2Night
