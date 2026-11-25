import CausalArith4

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open PVSim.Prelude

structure Cursor4 where
  state : State
  alpha : List Q4
  running : Q4
  records : List Bytes

inductive SumCut4 where
  | boundary (round : Nat)
  | extraMask (round : Nat)
  | terminal
  deriving DecidableEq

structure SumResult4 where
  cursor : Cursor4
  rows : List Row4
  cut : Option SumCut4

/-- Challenge is assigned before the public refusal. The refused round is
not appended to output, and its running claim is not evaluated. -/
def challenged4 (c : Cursor4) (z : Row4) : Cursor4 :=
  {c with state := z.advanced,alpha := c.alpha ++ [z.challenge]}

def acceptedRound4 {C : Type} (a : Arith4 C) (c : Cursor4) (v : Values4 28)
    (z : Row4) : Cursor4 :=
  {(challenged4 c z) with
    running := a.evalPolynomial v z.challenge
    records := c.records ++ [framed4 2 z.payload]}

def prepend4 (z : Row4) (o : SumResult4) : SumResult4 := {o with rows := z::o.rows}

def roundPolynomial4 {C : Type} (a : Arith4 C) (columns : C) (c : Cursor4) (r : Nat) :
    Values4 28 := a.interpolate (a.roundValues columns c.alpha r)

/-- Specification code. Boundary is before any ask in its row; extra-mask
is after all three asks and before publication; terminal follows round 9. -/
def sumcheckCode {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : Public) : Nat → Nat → Cursor4 → Program Bytes State SumResult4
  | 0,_,c => .done ⟨c,[],if a.terminalOk columns sem c.alpha c.running then none else some .terminal⟩
  | n+1,r,c =>
    let v := roundPolynomial4 a columns c r
    if a.boundaryOk v c.running then
      bind (rowCode4 x c.state (15+r) 2 (a.encodeRound v).1) fun z =>
      if a.extraMaskOk r (c.alpha ++ [z.challenge]) then
        bind (sumcheckCode a columns sem x n (r+1) (acceptedRound4 a c v z)) fun o =>
        .done (prepend4 z o)
      else .done ⟨challenged4 c z,[z],some (.extraMask r)⟩
    else .done ⟨c,[],some (.boundary r)⟩

/-- An answer-indexed path certificate. It specifies addresses and outcomes
without introducing a direct-style execution model. Only already received
answers form the next row. The n=0 certificate includes either terminal result. -/
inductive SumPath4 {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : Public) (H : Hash) : Nat → Nat → Cursor4 → SumResult4 → Prop where
  | terminal (r : Nat) (c : Cursor4) : SumPath4 a columns sem x H 0 r c
      ⟨c,[],if a.terminalOk columns sem c.alpha c.running then none else some .terminal⟩
  | boundary (n r : Nat) (c : Cursor4)
      (hb : a.boundaryOk (roundPolynomial4 a columns c r) c.running = false) :
      SumPath4 a columns sem x H (n+1) r c ⟨c,[],some (.boundary r)⟩
  | extra (n r : Nat) (c : Cursor4)
      (hb : a.boundaryOk (roundPolynomial4 a columns c r) c.running = true)
      (he : a.extraMaskOk r (c.alpha ++ [(rowAnswers4 x H c.state (15+r) 2
        (a.encodeRound (roundPolynomial4 a columns c r)).1).challenge]) = false) :
      SumPath4 a columns sem x H (n+1) r c
        ⟨challenged4 c (rowAnswers4 x H c.state (15+r) 2 (a.encodeRound (roundPolynomial4 a columns c r)).1),
         [rowAnswers4 x H c.state (15+r) 2 (a.encodeRound (roundPolynomial4 a columns c r)).1],
         some (.extraMask r)⟩
  | next (n r : Nat) (c : Cursor4) (o : SumResult4)
      (hb : a.boundaryOk (roundPolynomial4 a columns c r) c.running = true)
      (he : a.extraMaskOk r (c.alpha ++ [(rowAnswers4 x H c.state (15+r) 2
        (a.encodeRound (roundPolynomial4 a columns c r)).1).challenge]) = true)
      (tail : SumPath4 a columns sem x H n (r+1)
        (acceptedRound4 a c (roundPolynomial4 a columns c r)
          (rowAnswers4 x H c.state (15+r) 2 (a.encodeRound (roundPolynomial4 a columns c r)).1)) o) :
      SumPath4 a columns sem x H (n+1) r c
        (prepend4 (rowAnswers4 x H c.state (15+r) 2
          (a.encodeRound (roundPolynomial4 a columns c r)).1) o)

theorem sumcheckCode_path {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : Public) (H : Hash) (n r : Nat) (c : Cursor4) (o : SumResult4)
    (path : SumPath4 a columns sem x H n r c o) :
    eval H (sumcheckCode a columns sem x n r c) = (o.rows.flatMap (fun z => z.reads x),o) := by
  induction path with
  | terminal r c => simp [sumcheckCode,eval]
  | boundary n r c hb => simp [sumcheckCode,hb,eval]
  | extra n r c hb he => simp [sumcheckCode,hb,eval_bind,rowCode4_eval,he,eval]
  | next n r c o hb he tail ih =>
    simp [sumcheckCode,hb,eval_bind,rowCode4_eval,he,ih,eval,prepend4]

theorem sumcheckCode_total {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : Public) (H : Hash) (n r : Nat) (c : Cursor4) :
    ∃ o, SumPath4 a columns sem x H n r c o := by
  induction n generalizing r c with
  | zero => exact ⟨_,.terminal r c⟩
  | succ n ih =>
    cases hb : a.boundaryOk (roundPolynomial4 a columns c r) c.running with
    | false => exact ⟨_,.boundary n r c hb⟩
    | true =>
      let z := rowAnswers4 x H c.state (15+r) 2 (a.encodeRound (roundPolynomial4 a columns c r)).1
      cases he : a.extraMaskOk r (c.alpha ++ [z.challenge]) with
      | false => exact ⟨_,.extra n r c hb he⟩
      | true =>
        obtain ⟨o,ho⟩ := ih (r+1) (acceptedRound4 a c (roundPolynomial4 a columns c r) z)
        exact ⟨_,.next n r c o hb he ho⟩

/-- Every oracle, all paths, including cuts. The closed-form trace is a
flatMap of explicit row-address triples, not an event-census assertion. -/
theorem sumcheckCode_eval {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : Public) (H : Hash) (n r : Nat) (c : Cursor4) :
    ∃ o, SumPath4 a columns sem x H n r c o ∧
      eval H (sumcheckCode a columns sem x n r c) = (o.rows.flatMap (fun z => z.reads x),o) := by
  obtain ⟨o,ho⟩ := sumcheckCode_total a columns sem x H n r c
  exact ⟨o,ho,sumcheckCode_path a columns sem x H n r c o ho⟩

theorem sumcheck_readback4 {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : Public) (H : Hash) (n r : Nat) (c : Cursor4) (o : SumResult4)
    (path : SumPath4 a columns sem x H n r c o) :
    o.cursor.alpha = c.alpha ++ o.rows.map (fun z => Semantic.sample z.squeezed) := by
  induction path with
  | terminal => simp
  | boundary => simp
  | extra => rfl
  | next n r c o hb he ht ih =>
    simpa [acceptedRound4,challenged4,prepend4,Row4.challenge,List.append_assoc] using ih

/-- Exact added row counts on every cut, and on success. -/
def sumCount4 (n r : Nat) (cut : Option SumCut4) : Nat :=
  match cut with
  | some (.boundary k) => k-r
  | some (.extraMask k) => k-r+1
  | _ => n

theorem sumcheck_count4 {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : Public) (H : Hash) (n r : Nat) (c : Cursor4) (o : SumResult4)
    (path : SumPath4 a columns sem x H n r c o) :
    o.rows.length = sumCount4 n r o.cut ∧ o.rows.length ≤ n ∧
    (∀ k, o.cut = some (.boundary k) ∨ o.cut = some (.extraMask k) → r ≤ k) := by
  induction path with
  | terminal r c =>
    simp only [sumCount4,List.length_nil]
    split <;> simp_all
  | boundary n r c hb => simp [sumCount4]
  | extra n r c hb he => simp [sumCount4]
  | next n r c o hb he ht ih =>
    rcases ih with ⟨hc,hle,hk⟩
    simp only [prepend4,List.length_cons]
    cases hh : o.cut with
    | none => simp_all [sumCount4] <;> omega
    | some why => cases why with
      | terminal => simp_all [sumCount4] <;> omega
      | boundary k =>
        have h := hk k (Or.inl hh)
        simp_all [sumCount4] <;> omega
      | extraMask k =>
        have h := hk k (Or.inr hh)
        simp_all [sumCount4] <;> omega

theorem rows_length4 (x : Public) (rs : List Row4) :
    (rs.flatMap (fun z => z.reads x)).length = 3*rs.length := by
  induction rs with
  | nil => simp
  | cons z rs ih => simp [Row4.reads,ih]; omega

#print axioms sumcheckCode_eval
#print axioms sumcheck_readback4
#print axioms sumcheck_count4
#print axioms rows_length4
end PVSim.Causal
end
