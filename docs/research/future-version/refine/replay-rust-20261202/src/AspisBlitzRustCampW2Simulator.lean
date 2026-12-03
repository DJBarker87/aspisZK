import AspisBlitzRustCampCollision

/-! Exact feedback and issued-read accounting for an explicit verifier program.
This module is parametric in that program; it does not invent an interpretation
of the emitted Rust entry. Every submission is chosen by the adversary. -/
set_option autoImplicit false
namespace AspisBlitzRustCampW2
open FS FS2 AspisR1
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

abbrev Log (I A : Type) := List (I × A)
abbrev Adversary (I A C : Type) := Log I A → List (C × Bool) → Program I A C

structure Submission (I A C O : Type) where
  context : C
  reply : O
  log : Log I A

variable {I A C O : Type} [DecidableEq I]

/-- The verifier executes in the same oracle program, and its reads are charged.
Its private reads are kept out of the adversary's own answer log. -/
def simulate (V : C → Program I A O) (bit : O → Bool) (adv : Adversary I A C) :
    Nat → Log I A → Log I A → List (C × Bool) →
      Program I A (List (Submission I A C O))
  | 0, _, _, _ => .done []
  | n+1, own, full, hist =>
    bind (OracleProgramRecording.record (adv own hist)) fun a =>
    bind (OracleProgramRecording.record (V a.2)) fun r =>
    let full' := full ++ a.1 ++ r.1
    bind (simulate V bit adv n (own ++ a.1) full' (hist ++ [(a.2, bit r.2)])) fun rest =>
      .done (⟨a.2,r.2,full'⟩ :: rest)

/-- Direct interaction with this same verifier program, retaining all replies. -/
def interaction (V : C → Program I A O) (bit : O → Bool)
    (adv : Adversary I A C) (H : I → A) :
    Nat → Log I A → List (C × Bool) → List (C × O)
  | 0, _, _ => []
  | n+1, own, hist =>
    let a := eval H (adv own hist)
    let r := eval H (V a.2)
    (a.2,r.2) :: interaction V bit adv H n (own ++ a.1) (hist ++ [(a.2,bit r.2)])

def ownReads (V : C → Program I A O) (bit : O → Bool)
    (adv : Adversary I A C) (H : I → A) :
    Nat → Log I A → List (C × Bool) → Nat
  | 0, _, _ => 0
  | n+1, own, hist =>
    let a := eval H (adv own hist)
    let r := eval H (V a.2)
    a.1.length + ownReads V bit adv H n (own ++ a.1) (hist ++ [(a.2,bit r.2)])

def verifierReads (V : C → Program I A O) (bit : O → Bool)
    (adv : Adversary I A C) (H : I → A) :
    Nat → Log I A → List (C × Bool) → Nat
  | 0, _, _ => 0
  | n+1, own, hist =>
    let a := eval H (adv own hist)
    let r := eval H (V a.2)
    r.1.length + verifierReads V bit adv H n (own ++ a.1) (hist ++ [(a.2,bit r.2)])

/-- Exact equality of the entire adaptive view, including rejects. -/
theorem simulation_view (V : C → Program I A O) (bit : O → Bool)
    (adv : Adversary I A C) (H : I → A) (n : Nat)
    (own full : Log I A) (hist : List (C × Bool)) :
    ((eval H (simulate V bit adv n own full hist)).2.map
      (fun r => (r.context,r.reply))) = interaction V bit adv H n own hist := by
  induction n generalizing own full hist with
  | zero => rfl
  | succ n ih =>
    simp only [simulate, interaction, eval_bind, OracleProgramRecording.eval_record,
      eval, List.map_cons, ih]

/-- Exact issued-read cost; repeated queries are counted. -/
theorem simulation_reads (V : C → Program I A O) (bit : O → Bool)
    (adv : Adversary I A C) (H : I → A) (n : Nat)
    (own full : Log I A) (hist : List (C × Bool)) :
    (eval H (simulate V bit adv n own full hist)).1.length =
      ownReads V bit adv H n own hist + verifierReads V bit adv H n own hist := by
  induction n generalizing own full hist with
  | zero => rfl
  | succ n ih =>
    simp only [simulate, ownReads, verifierReads, eval_bind,
      OracleProgramRecording.eval_record, eval, List.append_nil, List.length_append, ih]
    omega

theorem verifier_reads_le (V : C → Program I A O) (bit : O → Bool)
    (adv : Adversary I A C) (H : I → A) (R : Nat)
    (bound : ∀ c, (eval H (V c)).1.length ≤ R) (n : Nat)
    (own : Log I A) (hist : List (C × Bool)) :
    verifierReads V bit adv H n own hist ≤ n * R := by
  induction n generalizing own hist with
  | zero => simp only [verifierReads, Nat.zero_mul, Nat.le_refl]
  | succ n ih =>
    simp only [verifierReads]
    have head := bound (eval H (adv own hist)).2
    have tail := ih (own ++ (eval H (adv own hist)).1)
      (hist ++ [((eval H (adv own hist)).2,bit (eval H (V (eval H (adv own hist)).2)).2)])
    simpa only [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add head tail

/-- Q charges only the adversary; k*R is separately and explicitly charged. -/
theorem simulation_budget (V : C → Program I A O) (bit : O → Bool)
    (adv : Adversary I A C) (H : I → A) (k Q R : Nat)
    (bound : ∀ c, (eval H (V c)).1.length ≤ R)
    (budget : ownReads V bit adv H k [] [] ≤ Q) :
    (eval H (simulate V bit adv k [] [] [])).1.length ≤ Q + k*R := by
  rw [simulation_reads]
  exact Nat.add_le_add budget (verifier_reads_le V bit adv H R bound k [] [])

#check simulation_view
#print axioms simulation_view
#check simulation_reads
#print axioms simulation_reads
#check verifier_reads_le
#print axioms verifier_reads_le
#check simulation_budget
#print axioms simulation_budget
end AspisBlitzRustCampW2
