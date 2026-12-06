import AspisRR116CachedScanner
import AspisRR70CarrierTransport

/-! Case R kernel, generic (design memo H3/caseR_bound).

The round-116 lemma `cached_absorb_coverage` is already generic: for any statement
`x`, any framed non-advance absorb address already cached, any prefix log cached in
the current lazy table, any continuation program and any position set `M`, the lazy
mean of "the 8-block challenge chain from that absorb is completed by fresh squeezes
and all 22 scanner queries fall in `M`" is at most C(|M|,22)/C(262144,22).  The
round-340 fixture enters only through the SELECTOR (`Eligible`: fixed EMPTY statement,
honest data-only completed calls, `drawn` roots, `openingInventory`), not the kernel.

This file states the kernel with an explicit size cap `m`, then a union over reads:
for ANY program with at most `N` oracle reads (cache hits included) and ANY selector
that, at each read, looks only at the strict prefix log and the current address and
names a cached non-advance framed absorb with a position set of size at most `m`,
the probability that some read's selection is followed by a completed scanner chain
inside its set is at most `N * C(m,22)/C(262144,22)`.  No `Eligible`, no fixed
statement, no prover derivation address appears.

`inventory_le_264`: the lane's constant 264 is 4 * 66: one call opens at most 66
leaves per commitment id (22 query positions in each of 3 trees, `callN_sourceBudget`),
and the folded tree's pullback to query positions multiplies by 4 (`pullback_card`).

Probability kernel only; the inclusion of the Case R event in `∃ j, EventAt …`
is the coupling job's obligation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RealCaseR
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Round102
attribute [local instance] Classical.propDecidable

/-- The kernel coefficient. -/
def kernelC (m : Nat) : ℚ := (m.choose 22 : ℚ) / (Nat.choose 262144 22 : ℚ)

theorem kernelC_nonneg (m : Nat) : 0 ≤ kernelC m := by unfold kernelC; positivity

/-- KERNEL: one fixed position set of size at most `m`, fixed before the
continuation runs; the selected absorb is cached and framed, not an advance. -/
theorem caseR_kernel {O : Type} (iv : State) (Q m : Nat) (x : AspisRR.Public) (absorb : Bytes)
    (kind : AspisRR.Round84.Kind) (frame : AspisRR.Round84.Frame x kind absorb)
    (notAdvance : kind ≠ .advance)
    (before : List (Bytes × State)) (t : Table Bytes State)
    (cached : ∀ av ∈ before, t av.1 = some av.2)
    (base : ∃ value, t absorb = some value)
    (p : Program Bytes State O) (M : Finset (Fin (2^18))) (hM : M.card ≤ m) :
    lazyMean p t (fun r => if AspisRR.Round116.CachedScanner.ChainScannerEvent iv Q before t absorb
      (RawScannerInside M) r then (1:ℚ) else 0) ≤ kernelC m := by
  refine le_trans (AspisRR.Round116.CachedScanner.cached_absorb_coverage iv Q x absorb kind frame notAdvance before t cached
    base p M) ?_
  unfold kernelC
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.choose_le_choose 22 hM

/-- 264 = 4 * 66: a pulled-back inventory of at most 66 opened leaves. -/
theorem inventory_le_264 (kind : Nat) (opened : Finset Nat) (h : opened.card ≤ 66) :
    (AspisRR.Round70.pullback kind opened).card ≤ 264 := by
  have pull := AspisRR.Round70.pullback_card kind opened
  split_ifs at pull <;> omega

/-- One tree's 22 opened positions (the simulated-root inventory) pull back to at most 88. -/
theorem inventory_le_88 (kind : Nat) (opened : Finset Nat) (h : opened.card ≤ 22) :
    (AspisRR.Round70.pullback kind opened).card ≤ 88 := by
  have pull := AspisRR.Round70.pullback_card kind opened
  split_ifs at pull <;> omega

/-! ## Union over reads, for an arbitrary program and prefix selector -/

/-- What a selector names at a read: the absorb that starts the challenge chain and
the known position set. -/
structure Req where
  absorb : Bytes
  inv : Finset (Fin (2^18))

/-- The selector's obligation at prefix `log`: a framed non-advance absorb that has
already been read in `log`, and a position set of size at most `m`. -/
def ValidReq (m : Nat) (log : List (Bytes × State)) (g : Req) : Prop :=
  (∃ (x : AspisRR.Public) (kind : AspisRR.Round84.Kind),
    AspisRR.Round84.Frame x kind g.absorb ∧ kind ≠ .advance) ∧
  (∃ v, (g.absorb, v) ∈ log) ∧ g.inv.card ≤ m

def prefixTable (log : List (Bytes × State)) : Table Bytes State :=
  log.foldl (fun t av => put t av.1 av.2) emptyTable

theorem prefixTable_append (log : List (Bytes × State)) (a : Bytes) (v : State) :
    prefixTable (log ++ [(a,v)]) = put (prefixTable log) a v := by
  simp only [prefixTable, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The event at read `j` of a view `r` run after prefix `log`: the selector, given
the strict prefix and the `j`-th address, names `g`, and the suffix from read `j`
completes the scanner chain of `g.absorb` with all 22 queries in `g.inv`. -/
def EventAt {O : Type} (sel : List (Bytes × State) → Bytes → Option Req) (iv : State) (Q : Nat)
    (log : List (Bytes × State)) (j : Nat) (r : View Bytes State O) : Prop :=
  ∃ av g, r.1[j]? = some av ∧ sel (log ++ r.1.take j) av.1 = some g ∧
    AspisRR.Round116.CachedScanner.ChainScannerEvent iv Q (log ++ r.1.take j) (prefixTable (log ++ r.1.take j)) g.absorb
      (RawScannerInside g.inv) (r.1.drop j, r.2)

theorem eventAt_zero {O : Type} (sel : List (Bytes × State) → Bytes → Option Req)
    (iv : State) (Q : Nat) (log : List (Bytes × State)) (a : Bytes) (v : State)
    (rest : List (Bytes × State)) (o : O) :
    EventAt sel iv Q log 0 (((a,v) :: rest, o) : View Bytes State O) ↔
      ∃ g, sel log a = some g ∧ AspisRR.Round116.CachedScanner.ChainScannerEvent iv Q log (prefixTable log) g.absorb
        (RawScannerInside g.inv) (((a,v) :: rest, o) : View Bytes State O) := by
  unfold EventAt
  simp only [List.getElem?_cons_zero, Option.some.injEq, List.take_zero, List.append_nil,
    List.drop_zero]
  constructor
  · rintro ⟨av, g, rfl, hs, he⟩
    exact ⟨g, hs, he⟩
  · rintro ⟨g, hs, he⟩
    exact ⟨(a,v), g, rfl, hs, he⟩

theorem eventAt_succ {O : Type} (sel : List (Bytes × State) → Bytes → Option Req)
    (iv : State) (Q : Nat) (log : List (Bytes × State)) (j : Nat) (a : Bytes) (v : State)
    (rest : List (Bytes × State)) (o : O) :
    EventAt sel iv Q log (j+1) (((a,v) :: rest, o) : View Bytes State O) ↔
      EventAt sel iv Q (log ++ [(a,v)]) j ((rest, o) : View Bytes State O) := by
  unfold EventAt
  have e : log ++ List.take (j+1) ((a,v) :: rest) = log ++ [(a,v)] ++ List.take j rest := by
    simp [List.take_succ_cons, List.append_assoc]
  simp only [List.getElem?_cons_succ, List.drop_succ_cons, e]

private theorem put_hit (t : Table Bytes State) (a : Bytes) (v : State)
    (hit : t a = some v) : put t a v = t := by
  funext b
  by_cases eq : b = a <;> simp_all [put]

private theorem new_cached (log : List (Bytes × State)) (t : Table Bytes State)
    (cached : ∀ av ∈ log, t av.1 = some av.2) (a : Bytes) (v : State)
    (compatible : t a = none ∨ t a = some v) :
    ∀ av ∈ log ++ [(a,v)], put t a v av.1 = some av.2 := by
  intro av mem
  rcases List.mem_append.mp mem with old | new
  · by_cases eq : av.1 = a
    · have value : av.2 = v := by
        have prior := cached av old
        rw [eq] at prior
        rcases compatible with absent | hit
        · rw [absent] at prior; contradiction
        · exact Option.some.inj (prior.symm.trans hit)
      simp only [put, eq, ite_true, value]
    · simp only [put, if_neg eq, cached av old]
  · have eq := List.mem_singleton.mp new
    subst av
    simp only [put, ite_true]

/-- Per-read kernel: for every read index `j`, the event at `j` has lazy mass at
most `kernelC m`, from any prefix whose table is the lazy table. -/
theorem eventAt_le {O : Type} (sel : List (Bytes × State) → Bytes → Option Req)
    (iv : State) (Q m : Nat)
    (valid : ∀ log a g, sel log a = some g → ValidReq m log g) :
    ∀ (p : Program Bytes State O) (j : Nat) (log : List (Bytes × State)) (t : Table Bytes State),
      t = prefixTable log → (∀ av ∈ log, t av.1 = some av.2) →
      lazyMean p t (fun r => if EventAt sel iv Q log j r then (1:ℚ) else 0) ≤ kernelC m := by
  intro p
  induction p with
  | done o =>
    intro j log t _ _
    have never : ¬ EventAt sel iv Q log j (([], o) : View Bytes State O) := by
      rintro ⟨av, g, h, _⟩
      simp at h
    simp only [lazyMean, if_neg never]
    exact kernelC_nonneg m
  | ask a next ih =>
    intro j log t table cached
    cases j with
    | zero =>
      cases chosen : sel log a with
      | none =>
        have zero : lazyMean (.ask a next) t
            (fun r => if EventAt sel iv Q log 0 r then (1:ℚ) else 0) = 0 := by
          have h0 : lazyMean (.ask a next) t
              (fun r => if EventAt sel iv Q log 0 r then (1:ℚ) else 0) =
              lazyMean (.ask a next) t (fun _ => (0:ℚ)) := by
            simp only [lazyMean]
            cases hit : t a with
            | some v =>
              simp only [hit]
              apply FS.lazyMean_congr
              intro r
              show (if EventAt sel iv Q log 0 (((a,v) :: r.1, r.2) : View Bytes State O)
                then (1:ℚ) else 0) = 0
              rw [if_neg]
              rw [eventAt_zero]
              rintro ⟨g, hs, _⟩
              rw [chosen] at hs; cases hs
            | none =>
              simp only [hit]
              apply mean_congr
              intro v
              apply FS.lazyMean_congr
              intro r
              show (if EventAt sel iv Q log 0 (((a,v) :: r.1, r.2) : View Bytes State O)
                then (1:ℚ) else 0) = 0
              rw [if_neg]
              rw [eventAt_zero]
              rintro ⟨g, hs, _⟩
              rw [chosen] at hs; cases hs
          rw [h0]
          exact FS.lazyMean_const _ _ 0
        rw [zero]
        exact kernelC_nonneg m
      | some g =>
        obtain ⟨⟨x, kind, frame, na⟩, ⟨v0, mem0⟩, card⟩ := valid log a g chosen
        have same : lazyMean (.ask a next) t
            (fun r => if EventAt sel iv Q log 0 r then (1:ℚ) else 0) =
            lazyMean (.ask a next) t (fun r => if AspisRR.Round116.CachedScanner.ChainScannerEvent iv Q log t g.absorb
              (RawScannerInside g.inv) r then (1:ℚ) else 0) := by
          have pointwise : ∀ (v : State) (r : View Bytes State O),
              (if EventAt sel iv Q log 0 (((a,v) :: r.1, r.2) : View Bytes State O)
                then (1:ℚ) else 0) =
              (if AspisRR.Round116.CachedScanner.ChainScannerEvent iv Q log t g.absorb (RawScannerInside g.inv)
                (((a,v) :: r.1, r.2) : View Bytes State O) then (1:ℚ) else 0) := by
            intro v r
            have iff : EventAt sel iv Q log 0 (((a,v) :: r.1, r.2) : View Bytes State O) ↔
                AspisRR.Round116.CachedScanner.ChainScannerEvent iv Q log t g.absorb (RawScannerInside g.inv)
                  (((a,v) :: r.1, r.2) : View Bytes State O) := by
              rw [eventAt_zero, chosen, ← table]
              constructor
              · rintro ⟨g', hg, he⟩
                cases hg
                exact he
              · intro he
                exact ⟨g, rfl, he⟩
            by_cases hev : EventAt sel iv Q log 0 (((a,v) :: r.1, r.2) : View Bytes State O)
            · rw [if_pos hev, if_pos (iff.mp hev)]
            · rw [if_neg hev, if_neg (fun h => hev (iff.mpr h))]
          simp only [lazyMean]
          cases hit : t a with
          | some v =>
            simp only [hit]
            exact FS.lazyMean_congr _ _ (fun r => pointwise v r)
          | none =>
            simp only [hit]
            exact mean_congr (fun v => FS.lazyMean_congr _ _ (fun r => pointwise v r))
        rw [same]
        exact caseR_kernel iv Q m x g.absorb kind frame na log t cached
          ⟨v0, cached _ mem0⟩ (.ask a next) g.inv card
    | succ j =>
      simp only [lazyMean]
      cases hit : t a with
      | none =>
        simp only [hit]
        apply le_trans (FS.mean_mono (fun v => ?_)) (le_of_eq (mean_const (kernelC m)))
        have step := ih v j (log ++ [(a,v)]) (put t a v)
          (by rw [prefixTable_append, ← table])
          (new_cached log t cached a v (Or.inl hit))
        refine le_trans (le_of_eq (FS.lazyMean_congr _ _ (fun r => ?_))) step
        simp only [eventAt_succ, Prod.mk.eta]
      | some v =>
        simp only [hit]
        have step := ih v j (log ++ [(a,v)]) t
          (by rw [prefixTable_append, ← table, put_hit t a v hit])
          (by rw [← put_hit t a v hit]; exact new_cached log t cached a v (Or.inr hit))
        refine le_trans (le_of_eq (FS.lazyMean_congr _ _ (fun r => ?_))) step
        simp only [eventAt_succ, Prod.mk.eta]

private theorem mean_sum {O I : Type} (p : Program Bytes State O)
    (t : Table Bytes State) (indices : Finset I) (score : I → View Bytes State O → ℚ) :
    lazyMean p t (fun r => ∑ j ∈ indices, score j r) =
      ∑ j ∈ indices, lazyMean p t (score j) := by
  induction p generalizing t score with
  | done o => rfl
  | ask a next ih =>
    simp only [lazyMean]
    cases hit : t a with
    | some v => exact ih v t (fun j r => score j ((a,v)::r.1,r.2))
    | none =>
      simp only [ih]
      unfold mean
      rw [Finset.sum_comm]
      rw [Finset.sum_div]

/-- CASE R UNION: at most `N` reads (all origins, cache hits included) give at most
`N * C(m,22)/C(262144,22)`. -/
theorem caseR_union {O : Type} (sel : List (Bytes × State) → Bytes → Option Req)
    (iv : State) (Q m N : Nat)
    (valid : ∀ log a g, sel log a = some g → ValidReq m log g)
    (p : Program Bytes State O) (count : ∀ H : Bytes → State, (eval H p).1.length ≤ N) :
    lazyMean p emptyTable (fun r => if ∃ j, EventAt sel iv Q [] j r then (1:ℚ) else 0) ≤
      (N:ℚ) * kernelC m := by
  let indices := Finset.range N
  calc
    _ ≤ lazyMean p emptyTable
        (fun r => ∑ j ∈ indices, if EventAt sel iv Q [] j r then (1:ℚ) else 0) := by
      apply OracleProgramLawExt.lazyMean_le_of_eval
      intro H
      beta_reduce
      by_cases event : ∃ j, EventAt sel iv Q [] j (eval H p)
      · obtain ⟨j, hit⟩ := event
        have hitCopy := hit
        obtain ⟨av, g, at_j, _⟩ := hitCopy
        have jlt : j < (eval H p).1.length := (List.getElem?_eq_some_iff.mp at_j).1
        have mem : j ∈ indices := Finset.mem_range.mpr (lt_of_lt_of_le jlt (count H))
        have one := Finset.single_le_sum
          (fun i (_ : i ∈ indices) => show (0:ℚ) ≤
            (if EventAt sel iv Q [] i (eval H p) then 1 else 0) by split <;> norm_num) mem
        rw [if_pos ⟨j, hit⟩]
        simpa only [if_pos hit] using one
      · rw [if_neg event]
        exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
    _ = ∑ j ∈ indices, lazyMean p emptyTable
        (fun r => if EventAt sel iv Q [] j r then (1:ℚ) else 0) := mean_sum _ _ _ _
    _ ≤ ∑ _j ∈ indices, kernelC m := by
      apply Finset.sum_le_sum
      intro j _
      exact eventAt_le sel iv Q m valid p j [] emptyTable rfl (fun _ h => by cases h)
    _ = (N:ℚ) * kernelC m := by
      simp [indices, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The lane's instance: inventories of at most 264 positions. -/
theorem caseR_union_264 {O : Type} (sel : List (Bytes × State) → Bytes → Option Req)
    (iv : State) (Q N : Nat)
    (valid : ∀ log a g, sel log a = some g → ValidReq 264 log g)
    (p : Program Bytes State O) (count : ∀ H : Bytes → State, (eval H p).1.length ≤ N) :
    lazyMean p emptyTable (fun r => if ∃ j, EventAt sel iv Q [] j r then (1:ℚ) else 0) ≤
      (N:ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) :=
  caseR_union sel iv Q 264 N valid p count

#print axioms caseR_kernel
#print axioms inventory_le_264
#print axioms inventory_le_88
#print axioms eventAt_zero
#print axioms eventAt_succ
#print axioms eventAt_le
#print axioms caseR_union
#print axioms caseR_union_264
end AspisRR.RealCaseR
end
