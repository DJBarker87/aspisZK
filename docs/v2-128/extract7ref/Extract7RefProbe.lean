import extract7.Joint
import extract7.Counts
import extract7.Fresh
import extract7.Subset

/-!
# Independent adversarial referee probe for `EXTRACT7.md`

Checks the scope limits of `extract7`:
1. `Example.logs.observe` still fixes the public oracle trace to `B3Replay.tr`
   rather than `Example.queries (Example.replies w)`.
2. `Example.offersAt` uses fixed fixture proof bytes `B3Replay.offers`, and
   `Example.logs.trace` takes values only in `{Extract6.logAt 0, Extract6.logAt 1}`.
3. `Example.guess` hardcodes the fixed transfer candidate prefix in slot 0.
4. `keys 1` still assigns positive mass to `zeroDigest24` (rejected by `GoodKey`).
5. Without a uniform bound on `L`, `gap (2^20) (2^20) L` exceeds `2^-128` at
   `L = 2^18`, exceeds `1` at `L = 2^146`, exceeds `2^40` at `L = p^6`, and
   exceeds `1` symbolically for `L = 2^(2^20)` (1 bit per offer in `historyBound`).
6. `Extract7.readAt` degenerates to `requestedEntry` (`menu.rows` via `B3.readRows`)
   whenever no `Link` exists, and on a `Link`, `allRows` returns `menu.rows` rather
   than `Pin3.runBatch`.
-/

noncomputable section
namespace Extract7RefProbe
open V2Model V2Model.B3 V2Model.B3.Hist V2Model.B3Replay V2Model.B3Replay.Joint3Wired
open V2Model.Redirect3 V2Model.FG V2Model.FG.Routed V2Model.FG.Chain
open V2Model.Extract7 V2Model.B3Witness.ChainFixture
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.Geom
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Run
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2
open V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- 1. Even though `Example.game` adapts its second query and `Example.send` /
`Example.logs.trace` depend on `replies w` and `req1 x`, `Example.logs.observe`
still hardcodes the public oracle trace to `B3Replay.tr`. -/
theorem probe_example_observe_trace_is_constant
    (x : Keys 1) (w : Live.Tape 2 2) :
    (Example.logs.observe (plan (Hist.extended Example.game Example.send) x) w).1 =
      B3Replay.tr :=
  rfl

/-- 2. The submitted proof bytes are still the two public fixture proofs
`B3Replay.offers 0` and `B3Replay.offers 1`, independent of `x`, and `logs.trace`
selects only between the two 1,762-entry slices `Extract6.logAt 0` and `1`. -/
theorem probe_example_offers_and_logs_are_fixtures
    (x : Keys 1) (w : Live.Tape 2 2) (i : Fin 2) :
    Example.offersAt i i = B3Replay.offers i ∧
    (Example.logs.trace (plan (Hist.extended Example.game Example.send) x) w = Extract6.logAt 0 ∨
     Example.logs.trace (plan (Hist.extended Example.game Example.send) x) w = Extract6.logAt 1) := by
  refine ⟨by simp [Example.offersAt], ?_⟩
  change Extract6.logAt _ = _ ∨ Extract6.logAt _ = _
  generalize Example.choose (Example.replies w).2
    ((plan (Hist.extended Example.game Example.send) x).family (1, none)) = j
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- 3. `Example.guess` embeds the fixed transfer candidate prefix in slot 0. -/
theorem probe_example_guess_hardcodes_transfer (v : PubView 2 1) :
    Example.guess v () 0 = candidates (read (Example.input 0)) 0 :=
  rfl

/-- 4. `Extract7.keys 1` still places positive mass on the all-zero key rejected by `GoodKey`. -/
theorem probe_example_keys_contains_bad_key :
    let zeroKey : Keys 1 := fun _ => zeroDigest24
    ¬ V2Model.B3.GoodKey zeroKey ∧ zeroKey ∈ (Extract7.keys 1).support := by
  refine ⟨?_, V2.ZK.mem_support_uniformOfFintype _⟩
  intro hg
  exact hg ⟨0, by decide⟩ rfl

/-- 5a. At `h = 2^20` accounts and `k = 2^20` submissions, `gap` stays below
`2^-145` for `L = 1`, already exceeds `2^-128` at `L = 2^18`, and exceeds `1` at
`L = 2^146`. -/
theorem probe_gap_thresholds_at_20_bits :
    gap (2^20) (2^20) 1 < 1 / (2:ℝ)^145 ∧
    1 / (2:ℝ)^128 < gap (2^20) (2^20) (2^18) ∧
    1 < gap (2^20) (2^20) (2^146) := by
  norm_num [gap, limbs, V2.Sound.p]

/-- 5b. Symbolic lower bound: for any `L ≥ 2^146`, `gap (2^20) (2^20) L > 1`.
In particular, a single unpredicted 6-limb prefix (`L = p^6`), a single 256-bit
oracle reply (`L = 2^256`), or 1 bit per offer (`L = 2^(2^20)`) makes the bound
vacuous without expanding the power. -/
theorem probe_gap_vacuous_of_ge (L : ℕ) (hL : 2^146 ≤ L) :
    1 < gap (2^20) (2^20) L := by
  have base : 1 < gap (2^20) (2^20) (2^146) := probe_gap_thresholds_at_20_bits.2.2
  refine lt_of_lt_of_le base ?_
  unfold gap
  have mul_le : ((2^146 * 2^20 * 2^20 : ℕ) : ℝ) ≤ ((L * 2^20 * 2^20 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right (2^20) (Nat.mul_le_mul_right (2^20) hL)
  exact add_le_add_right (div_le_div_of_nonneg_right mul_le (Nat.cast_nonneg _)) _

/-- 5c. Even `L = 2^(2^20)` (1 bit per offer under `historyBound` at `k = 2^20`)
satisfies `1 < gap (2^20) (2^20) (2^(2^20))` symbolically. -/
theorem probe_gap_vacuous_one_bit_per_offer :
    1 < gap (2^20) (2^20) (2^(2^20)) :=
  probe_gap_vacuous_of_ge _ (Nat.pow_le_pow_right (by decide) (by decide : 146 ≤ 2^20))

/-- 6a. When no `Link` exists for `(z, u)`, `Extract7.readAt` bypasses `E.extractB3`
and reads `menu.rows z.1 u` directly via `requestedEntry`. -/
theorem probe_readAt_degenerates_without_link
    {I V : Type} {h n r : ℕ}
    (g : Game d1 I V h n r 2) (send : Submit g)
    (acc : g.accept = acceptsB3 2517)
    (menu : Menu g v2Geometry) (P : ReplayLog (I × Option V) V n r 2)
    (unused : SpendEntryB3) (z : Outcome h I V) (u : I)
    (hno : ¬ ∃ w, Link g send P z u w) :
    Extract7.readAt g send acc menu P unused z u =
      Extract7.salts (requestedEntry g menu z.1 u) := by
  simp [Extract7.readAt, hno]

/-- 6b. On a linked repeat (`selectedBy`), `allRows` returns the saved wallet
`menu.rows z.1 j.1` without invoking `Pin3.runBatch` on `P.trace`. -/
theorem probe_selectedBy_reads_menu_not_solver
    {I V : Type} {h n r : ℕ}
    (g : Game d1 I V h n r 2) (send : Submit g)
    (menu : Menu g v2Geometry) (P : ReplayLog (I × Option V) V n r 2)
    (z : Sample h n r) (i : Fin 2) (j : I × Option V)
    (sel : selectedBy g send P z i j) :
    (allRows (Hist.extended g send) (Hist.rows g send menu) P z).val i =
      some (menu.rows z.1 j.1) := by
  simp only [allRows, V2.Cost.CostM.bind_val, V2.Cost.CostM.tabM_val,
    selectM, V2.Cost.CostM.findM_val, V2.Cost.CostM.pure_val]
  rw [sel.2]
  rfl

#print axioms probe_example_observe_trace_is_constant
#print axioms probe_example_offers_and_logs_are_fixtures
#print axioms probe_example_guess_hardcodes_transfer
#print axioms probe_example_keys_contains_bad_key
#print axioms probe_gap_thresholds_at_20_bits
#print axioms probe_gap_vacuous_of_ge
#print axioms probe_gap_vacuous_one_bit_per_offer
#print axioms probe_readAt_degenerates_without_link
#print axioms probe_selectedBy_reads_menu_not_solver
end Extract7RefProbe
