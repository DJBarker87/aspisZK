import AspisRR98Obligation8
import R0C.V3.Q22Law

/-! Audit of the proposed per-paid-cut law. Paid occurrences include cached
reads. More substantially, a first squeeze does not refresh later squeeze
blocks already queried by the adversary. These results do not assert a
campaign counterexample or change any accepted event. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round99
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8PairedCommitment AspisRR.VisitTrace AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open AspisV8R19.Q22WordScan
attribute [local instance] Classical.propDecidable

/-- The unchanged paid family retains the second query of the same address. -/
def twice (a : Bytes) : Trace SRun Unit :=
  .ask .adversary a (fun _ => .ask .adversary a (fun _ => .done ()))

theorem paid_cached (H : Bytes → State) (a : Bytes) :
    let f : Round72.QueryCut := ⟨.adversary,a,H a,[(a,H a)],[]⟩
    (Round75.paid H (twice a))[1]? = some f ∧
    (a,f.answer) ∈ f.beforeLog := by
  simp [twice,Round75.paid,Round72.cuts]

/-- A cached read has point mass one, not a new uniform answer. -/
theorem cached_atom {I A : Type} [DecidableEq I] [Fintype A] [DecidableEq A]
    (t : Table I A) (i : I) (a : A) (cached : t i = some a) :
    lazyMean (.ask i (fun b => .done b)) t
      (fun v => if v.2 = a then (1 : ℚ) else 0) = 1 := by
  simp [lazyMean,cached]

/-- The joint-table law can hold while a paid cut is cached. No simulator
call is needed for the counterexample; the law does not constrain adversary
query order. -/
theorem law_with_cached_paid (H : Bytes → State) (a : Bytes) :
    ConditionalTableLawFixed (abortSimulator ()) 1 (abortCode ()) ∧
    ∃ f, (Round75.paid H (twice a))[1]? = some f ∧ (a,f.answer) ∈ f.beforeLog := by
  exact ⟨abort_joint_law (),_,paid_cached H a⟩

/-- A legal query order can prepare block 1 before asking for block 0. -/
def prefetch (s : State) : Trace SRun Unit :=
  .ask .adversary (Fixed.advanceInput s) (fun t =>
    .ask .adversary (Fixed.challengeInput t) (fun _ =>
      .ask .adversary (Fixed.challengeInput s) (fun _ => .done ())))

theorem prefetched_cut (H : Bytes → State) (s : State) :
    let t := H (Fixed.advanceInput s)
    let f : Round72.QueryCut := ⟨.adversary,Fixed.challengeInput s,
      H (Fixed.challengeInput s),
      [(Fixed.advanceInput s,t),(Fixed.challengeInput t,H (Fixed.challengeInput t))],[]⟩
    (Round75.paid H (prefetch s))[2]? = some f ∧
    (Fixed.challengeInput t,H (Fixed.challengeInput t)) ∈ f.beforeLog ∧
    (f.address ∉ f.beforeLog.map Prod.fst ↔ s ≠ t) := by
  intro t f
  have cross : Fixed.challengeInput s ≠ Fixed.advanceInput s := cross_disjoint _ _
  have inj : Fixed.challengeInput s = Fixed.challengeInput t ↔ s = t := by
    constructor
    · intro eq
      exact List.ofFn_injective (squeeze_injective eq)
    · intro eq; exact congrArg Fixed.challengeInput eq
  simp [prefetch,Round75.paid,Round72.cuts,f,cross,inj]
  exact ⟨rfl,rfl,rfl⟩

private theorem keep_preserves (xs : List Nat) (x y : Nat) (h : y ∈ xs) :
    y ∈ keep xs x := by
  unfold keep
  split <;> simp_all

private theorem keep_new (xs : List Nat) (x : Nat) : x ∈ keep xs x := by
  unfold keep
  split <;> simp_all

/-- Scanner membership is monotone, including stopping and duplicate cases. -/
theorem scan_preserves (s : ScanState) (xs : List Nat) (y : Nat)
    (h : y ∈ s.accepted) : y ∈ (scan s xs).1.accepted := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih =>
      simp only [scan]
      split
      · exact h
      · exact ih _ (keep_preserves _ _ _ h)

/-- A short first block cannot already finish 22 indices or exhaust 64 draws.
This is symbolic in the block length. -/
theorem scan_short (s : ScanState) (xs : List Nat)
    (short : s.accepted.length + xs.length < 22)
    (draws : s.draws + xs.length < 64) :
    (scan s xs).2 = false ∧
    (scan s xs).1.accepted.length ≤ s.accepted.length + xs.length ∧
    (scan s xs).1.draws = s.draws + xs.length := by
  induction xs generalizing s with
  | nil => simp [scan]
  | cons x xs ih =>
      have nostop : ¬ (s.accepted.length = 22 ∨ s.draws = 64) := by
        simp only [List.length_cons] at short draws
        omega
      have hk := keep_length s.accepted x
      have nextScan := ih ⟨keep s.accepted x,s.draws+1⟩ (by simp_all; omega) (by simp_all; omega)
      simp only [scan,if_neg nostop]
      refine ⟨nextScan.1,?_,?_⟩
      · have := nextScan.2.1
        simp only [List.length_cons] at *
        omega
      · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using nextScan.2.2

private theorem finish_preserves (s : ScanState) (ys : List Nat) (y : Nat)
    (mem : y ∈ s.accepted) (ok : finish s = .ok ys) : y ∈ ys := by
  unfold finish at ok
  split at ok
  · cases ok; exact mem
  · cases ok

/-- Once scanned, a word is retained by the actual bounded Q22 scanOut. -/
theorem scanOut_preserves (n : Nat) (q : ScanState) (bs xs : List State)
    (s : State) (ys : List Nat) (y : Nat) (mem : y ∈ q.accepted)
    (ok : (R0C.V3.Q22.scanOut n q bs xs s).1 = .ok ys) : y ∈ ys := by
  induction n generalizing q bs xs s with
  | zero => exact finish_preserves _ _ _ mem ok
  | succ n ih =>
      cases bs with
      | nil => exact finish_preserves _ _ _ mem ok
      | cons b bs =>
        cases xs with
        | nil => exact finish_preserves _ _ _ mem ok
        | cons x xs =>
          simp only [R0C.V3.Q22.scanOut] at ok
          split at ok
          · split at ok
            · exact finish_preserves _ _ _ (scan_preserves _ _ _ mem) ok
            · exact ih _ _ _ _ (scan_preserves _ _ _ mem) ok
          · exact finish_preserves _ _ _ mem ok

/-- The actual eight-block raw sampler: if the second block starts with y,
every successful output contains y, whatever the fresh first block is.
Later blocks may already be cached at the first-squeeze cut. -/
theorem prefetched_second_forces (b0 b1 x0 x1 s : State) (bs xs : List State)
    (tail ys : List Nat) (y : Nat)
    (head : AspisV8R19.SamplerWords.words 18 b1 = y :: tail)
    (ok : (R0C.V3.Q22.scanOut 8 R0C.V3.Q22.q0
      (b0 :: b1 :: bs) (x0 :: x1 :: xs) s).1 = .ok ys) : y ∈ ys := by
  let q := (scan R0C.V3.Q22.q0 (AspisV8R19.SamplerWords.words 18 b0)).1
  have len := AspisV8R19.SamplerWords.words_length 18 b0
  have short := scan_short R0C.V3.Q22.q0 (AspisV8R19.SamplerWords.words 18 b0)
    (by simpa [R0C.V3.Q22.q0,len]) (by simpa [R0C.V3.Q22.q0,len])
  have qlen : q.accepted.length ≤ 8 := by simpa [q,R0C.V3.Q22.q0,len] using short.2.1
  have qdraws : q.draws = 8 := by simpa [q,R0C.V3.Q22.q0,len] using short.2.2
  have notstop : ¬ (q.accepted.length = 22 ∨ q.draws = 64) := by omega
  have mem : y ∈ (scan q (AspisV8R19.SamplerWords.words 18 b1)).1.accepted := by
    rw [head,scan,if_neg notstop]
    exact scan_preserves _ _ _ (keep_new _ _)
  have first : R0C.V3.Q22.scanOut 8 R0C.V3.Q22.q0
      (b0 :: b1 :: bs) (x0 :: x1 :: xs) s =
      R0C.V3.Q22.scanOut 7 q (b1 :: bs) (x1 :: xs) x0 := by
    change (if (scan R0C.V3.Q22.q0 (AspisV8R19.SamplerWords.words 18 b0)).2 then
      (finish q,x0) else R0C.V3.Q22.scanOut 7 q (b1 :: bs) (x1 :: xs) x0) = _
    simp only [short.1,Bool.false_eq_true,ite_false]
  rw [first] at ok
  change (R0C.V3.Q22.scanOut 7 q (b1 :: bs) (x1 :: xs) x0).1 = .ok ys at ok
  simp only [R0C.V3.Q22.scanOut,show q.draws < 64 by omega,if_true] at ok
  split at ok
  · exact finish_preserves _ _ _ mem ok
  · exact scanOut_preserves _ _ _ _ _ _ _ mem ok

#print axioms paid_cached
#print axioms cached_atom
#print axioms law_with_cached_paid
#print axioms prefetched_cut
#print axioms scan_preserves
#print axioms scan_short
#print axioms scanOut_preserves
#print axioms prefetched_second_forces
end AspisRR.Round99
end
