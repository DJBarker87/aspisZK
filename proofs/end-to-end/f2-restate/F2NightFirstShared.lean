import F2NightRowOccurrences

/-! Identify a first matching parse by its ordered handed and request
occurrences. The request index retains refusals and repeated answers. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night
open HonestCall HonestCall.Rev2
open AspisRR.RealComposition (filterMap_getElem?_inv)
open AspisRR.RealWitnessGame
open ManySpend (Request)
open AspisRREnv (RealStatementTy realSourceParser)

variable (test : RealStatementTy → Bool)

def matchingParse (x : AspisRR.Public) : Option RealStatementTy :=
  (realSourceParser.parse x).bind fun u => if test u then some u else none

theorem matchingParse_some (x : AspisRR.Public) (u : RealStatementTy) :
    matchingParse test x = some u ↔ realSourceParser.parse x = some u ∧ test u = true := by
  cases hp : realSourceParser.parse x with
  | none => simp [matchingParse, hp]
  | some v =>
    cases h : test v <;> simp [matchingParse, hp, h] <;> aesop

theorem matchingParse_filter (xs : List AspisRR.Public) :
    xs.filterMap (matchingParse test) = (xs.filterMap realSourceParser.parse).filter test := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : realSourceParser.parse x with
    | none => simpa only [matchingParse, List.filterMap_cons, hp, Option.bind_none] using ih
    | some u =>
      cases h : test u <;> simp only [matchingParse, List.filterMap_cons, List.filter_cons, hp,
        Option.bind_some, h, Bool.false_eq_true, ite_false, ite_true, ih]

variable {R : Type}
variable (O : Unit → Request → Option AspisRR.Public)
variable (p : Program (Unit × Request) (Option AspisRR.Public) R)

structure FirstSharedHanded (u : RealStatementTy) where
  handedIndex : Nat
  requestIndex : Nat
  request : Request
  publicInput : AspisRR.Public
  getHanded : (qeval O p).2[handedIndex]? = some publicInput
  getReply : (requestReplies O p)[requestIndex]? = some (request, some publicInput)
  earlierHanded : ((qeval O p).2.take handedIndex).filterMap (matchingParse test) = []
  replyPrefix :
    ((requestReplies O p).take requestIndex).filterMap (fun e => e.2.map (Prod.mk e.1)) =
      (handedRequests O p).take handedIndex
  parsed : realSourceParser.parse publicInput = some u
  testPassed : test u = true

theorem firstSharedHanded_exists (u : RealStatementTy)
    (h : (((qeval O p).2.filterMap realSourceParser.parse).filter test)[0]? = some u) :
    Nonempty (FirstSharedHanded test O p u) := by
  rw [← matchingParse_filter] at h
  obtain ⟨k, x, hx, hp, hpre⟩ :=
    filterMap_getElem?_inv (matchingParse test) (qeval O p).2 0 u h
  have hhead : ((handedRequests O p)[k]?).map Prod.snd = some x := by
    rw [← List.getElem?_map, handedRequests_projection, hx]
  cases hpair : (handedRequests O p)[k]? with
  | none => rw [hpair] at hhead; cases hhead
  | some pair =>
    obtain ⟨r, y⟩ := pair
    rw [hpair] at hhead
    have hy : y = x := Option.some.inj hhead
    subst y
    have hfiltered : ((requestReplies O p).filterMap (fun e => e.2.map (Prod.mk e.1)))[k]? =
        some (r, x) := by rw [requestReplies_handed, hpair]
    obtain ⟨n, ⟨req, rep⟩, hn, hr, hprefix⟩ :=
      filterMap_getElem?_inv (fun e => e.2.map (Prod.mk e.1)) (requestReplies O p) k (r, x) hfiltered
    cases rep with
    | none => cases hr
    | some value =>
      have he : (req, value) = (r, x) := Option.some.inj hr
      cases he
      rw [requestReplies_handed] at hprefix
      have hm := (matchingParse_some test x u).mp hp
      exact ⟨⟨k, n, r, x, hx, hn, hpre, hprefix, hm.1, hm.2⟩⟩

theorem firstSharedHanded_routed (cs : List ManySpend.Multi.CompiledPayment) (hn : 0 < cs.length)
    (u : RealStatementTy)
    (h : FirstSharedHanded test (Function.curry (F2Fac.answer (F2Fac.routed cs hn))) p u) :
    h.publicInput = h.request.publicInput ∧ h.publicInput = F2Fac.routed cs hn h.request.note := by
  apply answer_handed_routed cs hn p
  rw [← requestReplies_handed]
  exact List.mem_filterMap.mpr ⟨(h.request, some h.publicInput), List.mem_of_getElem? h.getReply, rfl⟩

/-- A refusal and parser failure precede two equal valid parses.
The prefix inversion retains index two in the unfiltered list. -/
theorem firstMatching_duplicate_example :
    let rows : List (Option Nat) := [none, some 0, some 7, some 7]
    let parse : Option Nat → Option Nat := fun x => x.filter (· != 0)
    rows[2]? = some (some 7) ∧ parse (some 7) = some 7 ∧
      (rows.take 2).filterMap parse = [] ∧ (rows.filterMap parse)[0]? = some 7 := by
  decide

#print axioms matchingParse_some
#print axioms matchingParse_filter
#print axioms firstSharedHanded_exists
#print axioms firstSharedHanded_routed
#print axioms firstMatching_duplicate_example
end AspisE2E.F2Night
