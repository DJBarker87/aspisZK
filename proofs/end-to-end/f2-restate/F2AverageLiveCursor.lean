import F2AverageLiveBind

/-! The row proposal is fixed before the next native cursor runs. The
controller receives the same stopped receipts, including all failures. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Live
open F2Night F2Morning Native Aeneas.Std
open ManySpend.Multi (CompiledPayment)

abbrev Propose := List Receipt → Option Pending

structure Entry where
  action : Action
  proposal : Option Pending
  result : Receipt

variable (ctrl : Policy) (choose : Propose)

def walk : Nat → List Receipt → List RawFillCell → List Entry × List RawFillCell
  | 0, _, raw => ([],raw)
  | n+1, history, raw =>
    match ctrl history with
    | none => ([],raw)
    | some a =>
      let x := choose history
      let now := runEntropyCursor 2 a.program raw
      let later := walk n (now.1 :: history) now.2
      (⟨a,x,now.1⟩ :: later.1,later.2)

theorem project (n : Nat) (history : List Receipt) (raw : List RawFillCell) :
    let z := walk ctrl choose n history raw
    (z.1.map Entry.result,z.2) = runEntropyCampaign 2 (controller ctrl) n history raw := by
  induction n generalizing history raw with
  | zero => rfl
  | succ n ih =>
    cases ha : ctrl history with
    | none => simp only [walk,runEntropyCampaign,controller,ha,Option.map_none,List.map_nil]
    | some a =>
      have eq := ih ((runEntropyCursor 2 a.program raw).1 :: history)
        (runEntropyCursor 2 a.program raw).2
      simp only [walk,runEntropyCampaign,controller,ha,Option.map_some,List.map_cons]
      exact congrArg (fun t => ((runEntropyCursor 2 a.program raw).1 :: t.1,t.2)) eq

variable (H : List U8 → DeliveryDigest)

def Entry.payment (e : Entry) := e.proposal.bind fun x => emit H x e.result

def slot (e : Entry) (c : CompiledPayment) :=
  e.action.change.leaf.val < 1048576 ∧
  e.action.change.leaf.val = 2 * c.compiled.public_statement.live_snapshot.next_pair_index.val +
    (if transfer c.payment then 1 else 0)

theorem live_attachment (e : Entry) (c : CompiledPayment)
    (h : e.payment H = some c) (hs : slot e c) :
    Provider.attached H c (some e.result) := by
  obtain ⟨x,_,hx⟩ := Option.bind_eq_some_iff.mp h
  apply attached_of_emit H x e.result c hx
  obtain ⟨ha,hb⟩ := hs
  omega

def links (es : List Entry) (c : CompiledPayment) :=
  ∃ e ∈ es, e.payment H = some c ∧ slot e c

theorem live_covered (n : Nat) (history : List Receipt) (raw : Tape n) (c : CompiledPayment)
    (h : links H (walk ctrl choose n history (List.ofFn raw)).1 c) :
    Provider.covered H c (receipts (controller ctrl) n history raw) := by
  obtain ⟨e,he,hp,hs⟩ := h
  apply (Provider.covered_iff _ _ _).mpr
  refine ⟨e.result,?_,live_attachment H e c hp hs⟩
  unfold receipts
  rw [← project ctrl choose]
  exact List.mem_map_of_mem he

#print axioms project
#print axioms live_attachment
#print axioms live_covered
end AspisE2E.F2Average.Live
