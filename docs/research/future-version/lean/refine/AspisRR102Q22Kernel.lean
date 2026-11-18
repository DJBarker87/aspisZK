import AspisRR102ScannerDomination
import R0C.V3.Q22Law

/-! Apply the actual bounded Q22 scanner's independent coverage kernel to
round 102's unnormalised lazy-chain event. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round102
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19 AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8R19.Q22WordScan
attribute [local instance] Classical.propDecidable

/-- The first coordinate of scanOut; advance values affect only its final
state coordinate. Early stop, duplicate handling and exhaustion are retained. -/
def scanOnly : Nat → ScanState → List State → Except Nat (List Nat)
  | 0, q, _ => finish q
  | n+1, q, [] => finish q
  | n+1, q, b::bs =>
    if q.draws < 64 then
      if (scan q (SamplerWords.words 18 b)).2 then finish (scan q (SamplerWords.words 18 b)).1
      else scanOnly n (scan q (SamplerWords.words 18 b)).1 bs
    else finish q

theorem scanOut_first (n : Nat) (q : ScanState) (bs xs : List State)
    (s : State) (long : n ≤ xs.length) :
    (R0C.V3.Q22.scanOut n q bs xs s).1 = scanOnly n q bs := by
  induction n generalizing q bs xs s with
  | zero => rfl
  | succ n ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      cases xs with
      | nil => simp at long
      | cons x xs =>
        simp only [R0C.V3.Q22.scanOut,scanOnly]
        split
        · split
          · rfl
          · exact ih _ _ _ _ (by simpa using Nat.le_of_succ_le_succ long)
        · rfl

private theorem chainE_congr_lengths (n : Nat) (F G : List State → List State → ℚ)
    (same : ∀ bs xs, bs.length = n → xs.length = n → F bs xs = G bs xs) :
    R0C.V3.Q22.chainE F n = R0C.V3.Q22.chainE G n := by
  induction n generalizing F G with
  | zero => exact same [] [] rfl rfl
  | succ n ih =>
    simp only [R0C.V3.Q22.chainE]
    apply mean_congr; intro b
    apply mean_congr; intro x
    apply ih
    intro bs xs hb hx
    exact same _ _ (by simp [hb]) (by simp [hx])

theorem vector_chainE (n : Nat) (F : List State → ℚ) :
    mean (fun v : Fin n → State => F (List.ofFn v)) =
      R0C.V3.Q22.chainE (fun bs _ => F bs) n := by
  induction n generalizing F with
  | zero =>
    change mean (fun _ : Fin 0 → State => F []) = F []
    exact mean_const _
  | succ n ih =>
    rw [mean_fin_succ]
    simp only [R0C.V3.Q22.chainE,List.ofFn_cons]
    apply mean_congr; intro b
    rw [ih (fun bs => F (b :: bs))]
    exact (mean_const (X := State) _).symm

def RawScannerInside (M : Finset (Fin (2^18))) (blocks : Fin 8 → State) : Prop :=
  ∃ xs, scanOnly 8 R0C.V3.Q22.q0 (List.ofFn blocks) = .ok xs ∧
    ∀ x ∈ xs, (⟨x % (2^18),Nat.mod_lt _ (by positivity)⟩ : Fin (2^18)) ∈ M

theorem rawScanner_indicator (M : Finset (Fin (2^18))) (blocks : Fin 8 → State) :
    (if RawScannerInside M blocks then (1 : ℚ) else 0) =
      R0C.QuerySource.containsOnly M (scanOnly 8 R0C.V3.Q22.q0 (List.ofFn blocks)) := by
  unfold RawScannerInside
  cases scanOnly 8 R0C.V3.Q22.q0 (List.ofFn blocks) with
  | error e => simp [R0C.QuerySource.containsOnly]
  | ok xs => simp [R0C.QuerySource.containsOnly,CausalFirstHitUnionBound.indicator]

theorem rawScanner_kernel (M : Finset (Fin (2^18))) :
    mean (fun blocks => if RawScannerInside M blocks then (1 : ℚ) else 0) ≤
      (M.card.choose 22 : ℚ) / (Nat.choose 262144 22 : ℚ) := by
  simp only [rawScanner_indicator]
  rw [vector_chainE 8 (fun bs => R0C.QuerySource.containsOnly M (scanOnly 8 R0C.V3.Q22.q0 bs))]
  have same : R0C.V3.Q22.chainE
      (fun bs _ => R0C.QuerySource.containsOnly M (scanOnly 8 R0C.V3.Q22.q0 bs)) 8 =
      R0C.V3.Q22.chainE (fun bs xs => R0C.QuerySource.containsOnly M
        (R0C.V3.Q22.scanOut 8 R0C.V3.Q22.q0 bs xs (fun _ => 0)).1) 8 := by
    apply chainE_congr_lengths
    intro bs xs _ hx
    rw [scanOut_first _ _ _ _ _ (by omega)]
  rw [same,R0C.V3.Q22.chainE_scanOut 8 (fun _ => 0) R0C.V3.Q22.q0
    (fun r => R0C.QuerySource.containsOnly M r.1)]
  exact R0C.QuerySource.successful_subset_le (fun _ => 0) M

/-- At a strict prefix before every squeeze's first definition, the actual
continuation's successful containment/linkage/no-Coll mass has the kernel
bound. Initial freshness stays inside the event; it is not conditioned on. -/
theorem earliestQ22_coverage {O : Type}
    (iv : State) (Q : Nat) (x : AspisRR.Public) (absorb : Bytes)
    (kind : Round84.Kind) (frame : Round84.Frame x kind absorb)
    (notAdvance : kind ≠ .advance) (notSqueeze : kind ≠ .squeeze)
    (before : List (Bytes × State)) (t : Table Bytes State)
    (cached : ∀ av ∈ before, t av.1 = some av.2)
    (p : Program Bytes State O) (M : Finset (Fin (2^18))) :
    lazyMean p t (fun r => if ChainScannerEvent iv Q before t absorb (RawScannerInside M) r then 1 else 0) ≤
      (M.card.choose 22 : ℚ) / (Nat.choose 262144 22 : ℚ) :=
  le_trans (EarliestQ22ScannerDomination iv Q x absorb kind frame notAdvance notSqueeze
    before t cached p (RawScannerInside M)) (rawScanner_kernel M)

#print axioms scanOut_first
#print axioms vector_chainE
#print axioms rawScanner_indicator
#print axioms rawScanner_kernel
#print axioms earliestQ22_coverage
end AspisRR.Round102
end
