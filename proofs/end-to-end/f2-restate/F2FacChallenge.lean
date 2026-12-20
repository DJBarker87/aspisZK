import F2FacOracle

/-! Restore the selected user's nullifiers in compiled public statements.
The schedule and its auxiliary law still need separate justification. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AspisE2E.F2Fac
open PTOP.R2L ManySpend.Multi ManySpend.RrFix
open AspisE2E.WitnessHardnessN1 AspisE2E.IdealKeyRecovery AspisE2E.F2WitnessIdeal
open AspisE2E.F2Reduction AspisR1.SpendRelation
open Aeneas Aeneas.Std ProverAspis

abbrev Words := Array aspis_core.field.M31 8#usize

def wordsOf (k : Key) : Words :=
  Array.make 8#usize (List.ofFn (fun i : Fin 8 =>
    U32.ofNatCore (k i).val (by
      change (k i).val < 2 ^ 32
      have h : (k i).val < 2147483647 := ZMod.val_lt _
      omega))) (by simp)

def put (x : TypedPublic) (nf : Words) : TypedPublic :=
  match x with
  | .Transfer p t => .Transfer {p with nullifier := nf} t
  | .Withdrawal p t => .Withdrawal {p with nullifier := nf} t

theorem restore (x : TypedPublic) (v : Words) :
    put (put x v) (Compile.semanticView x).nullifier = x := by
  cases x <;> rfl

/-- An absent index denotes another user's row. Invalid indices are totalized
with a zero digest. The proof below requires every selected index to exist. -/
def fill (nfs : List Key) (x : TypedPublic) : Option Nat → TypedPublic
  | none => x
  | some i => put x (wordsOf (nfs[i]?.getD 0))

def erase (x : TypedPublic) : Option Nat → TypedPublic
  | none => x
  | some _ => put x (wordsOf 0)

def Matches (salts : List Key) (nk : Key) (x : TypedPublic) : Option Nat → Prop
  | none => True
  | some i => ∃ s, salts[i]? = some s ∧
      (Compile.semanticView x).nullifier = wordsOf (R0P.nullifierHash nk s)

theorem fill_erase (salts : List Key) (nk : Key) (x : TypedPublic) (j : Option Nat)
    (h : Matches salts nk x j) :
    fill (salts.map (R0P.nullifierHash nk)) (erase x j) j = x := by
  cases j with
  | none => rfl
  | some i =>
    obtain ⟨s, hs, he⟩ := h
    simp only [fill, erase, List.getElem?_map, hs, Option.map_some, Option.getD_some, ← he]
    exact restore x _

/-- A nonempty schedule with fixed routing, including the repeated last row. -/
structure Plan where
  size : Nat
  pos : 0 < size
  row : Fin size → TypedPublic × Option Nat

def Plan.render (p : Plan) (nfs : List Key) : Table := fun n =>
  let r := p.row (fixedEntry p.size p.pos n)
  Compile.sourcePublic (fill nfs r.1 r.2)

def typed (c : CompiledPayment) := I3.publicOf32 c.payment c.compiled

def mask (cs : List CompiledPayment) (h : 0 < cs.length) (idx : Fin cs.length → Option Nat) :
    Plan where
  size := cs.length
  pos := h
  row := fun i => (erase (typed cs[i]) (idx i), idx i)

theorem render_mask (cs : List CompiledPayment) (h : 0 < cs.length)
    (idx : Fin cs.length → Option Nat) (salts : List Key) (nk : Key)
    (hm : ∀ i, Matches salts nk (typed cs[i]) (idx i)) :
    (mask cs h idx).render (salts.map (R0P.nullifierHash nk)) = routed cs h := by
  funext n
  exact congrArg Compile.sourcePublic
    (fill_erase salts nk _ _ (hm (fixedEntry cs.length h n)))

#print axioms render_mask
end AspisE2E.F2Fac
