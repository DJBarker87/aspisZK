import histext.Joint

/-!
# Extended extraction cost metering (`publicBytes` serialisation and memory writes)

Extends `V2.Cost.OpCost` with explicit `memWrite` (trie node/leaf writes, counter updates,
and solver array/slot writes) and `serial` (`publicBytes` 2,037-byte encoding ops: read,
byte-extract/shift/mask, and write per byte).

Each reduction supplies an execution receipt. Its batch component must match
the instrumented byte solver on the observed tape. The extended reserve
remains an upper bound for the batch. Additional work outside CostM, including
the private capture reader, belongs in the auxiliary component.
-/

noncomputable section
namespace V2Model.B3.Joint3
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open V2.Sound.RO.Exchange.Strict.Run V2.Cost V2.Cost.CostM V2.Cost3
open V2.Campaign.Pin3 V2Model.B3.Hist
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Extended elementary cost accounting adding explicit memory writes and byte serialisation. -/
structure ExtOpCost where
  base     : OpCost
  memWrite : ℕ := 0
  serial   : ℕ := 0
  deriving DecidableEq, Repr

namespace ExtOpCost

def zero : ExtOpCost := ⟨0, 0, 0⟩
def add (a b : ExtOpCost) : ExtOpCost :=
  ⟨a.base + b.base, a.memWrite + b.memWrite, a.serial + b.serial⟩
def scale (n : ℕ) (a : ExtOpCost) : ExtOpCost :=
  ⟨n • a.base, n * a.memWrite, n * a.serial⟩
def total (c : ExtOpCost) : ℕ := c.base.total + c.memWrite + c.serial

theorem total_add (a b : ExtOpCost) : (add a b).total = a.total + b.total := by
  unfold total add
  dsimp only
  rw [OpCost.total_add]
  omega

theorem total_scale (n : ℕ) (a : ExtOpCost) : (scale n a).total = n * a.total := by
  unfold total scale
  rw [OpCost.total_smul, Nat.mul_add, Nat.mul_add]

end ExtOpCost

/-- Exact serialisation cost for one `publicBytes` call emitting 2,037 bytes:
`1` read, `1` byte-extract/shift/mask, and `1` write per output byte (`3 × 2,037 = 6,111`). -/
def publicBytesLen : ℕ := 2037
def publicBytesSerialOps : ℕ := 3 * publicBytesLen

theorem publicBytesSerialOps_eq : publicBytesSerialOps = 6111 := rfl

theorem publicBytes_serial_bound (u : V2.Sound.IOP.Payment.Public) (v : Envelope) :
    3 * (publicBytes u v).length = publicBytesSerialOps := by
  rw [(sizes u v).2, publicBytesSerialOps_eq]

/-- Per-entry cost of `indexByteTraceM` including explicit memory writes:
`2,854` trie edge writes (`2,598` forward byte-trie + `256` Merkle trie) plus
`3` value/counter writes (`fwd` leaf, `merkle` leaf, `len + 1`). -/
def byteTraceEntryExt : ExtOpCost :=
  ⟨byteTraceEntryCost, byteTraceEntryCost.trieStep + 3, 0⟩

theorem byteTraceEntryExt_total : byteTraceEntryExt.total = 8769 := by
  rw [ExtOpCost.total, byteTraceEntryExt]
  dsimp only
  rw [byteTraceEntryCost_exact.2.2]
  have hts : byteTraceEntryCost.trieStep = 2854 := by
    rw [byteTraceEntryCost_exact.1]
  omega

/-- Per-offer cost of `readD1M` including `1` `publicBytes` serialisation call inside
`replayByteTranscriptM` and explicit writes (`trieStep + fieldOps + 1` result slot). -/
def perAcceptanceWrite : ℕ :=
  perAcceptanceCostByte.trieStep + perAcceptanceCostByte.fieldOps + 1

theorem perAcceptanceWrite_eq : perAcceptanceWrite = 42966756014 := by
  unfold perAcceptanceWrite
  rw [perAcceptanceCostByte_exact.2.1, perAcceptanceCostByte_exact.1]

def perAcceptanceExt : ExtOpCost :=
  ⟨perAcceptanceCostByte, perAcceptanceWrite, publicBytesSerialOps⟩

theorem perAcceptanceExt_total : perAcceptanceExt.total = 141981181480 := by
  rw [ExtOpCost.total, perAcceptanceExt]
  dsimp only
  rw [perAcceptanceCostByte_exact.2.2, perAcceptanceWrite_eq, publicBytesSerialOps_eq]

/-- Per-request cost of `Select.matchesM` including `compareCost` plus BOTH `publicBytes`
serialisation calls (`publicBytes a.pay a.env` and `publicBytes p.data p.envelope`). -/
def matchesExt : ExtOpCost :=
  ⟨compareCost, 0, 2 * publicBytesSerialOps⟩

theorem matchesExt_total : matchesExt.total = 18334 := by
  unfold ExtOpCost.total matchesExt compareCost publicBytesSerialOps publicBytesLen
  rfl

/-- Per-offer selection cost over `l` requests, including `1` write for the returned slot. -/
def selectExtCost (n : ℕ) : ExtOpCost :=
  ExtOpCost.add (ExtOpCost.scale n matchesExt) ⟨OpCost.ofRead 2, 1, 0⟩

theorem selectExtCost_total (n : ℕ) : (selectExtCost n).total = n * 18334 + 3 := by
  rw [selectExtCost, ExtOpCost.total_add, ExtOpCost.total_scale, matchesExt_total]
  unfold ExtOpCost.total OpCost.total OpCost.ofRead
  simp only [Nat.add_zero]

/-- Extended total extraction work including `publicBytes` serialisation and memory writes. -/
def workExt (q k n : ℕ) : ℕ :=
  q * byteTraceEntryExt.total + k * perAcceptanceExt.total + k * (selectExtCost n).total

theorem workExt_eq (q k n : ℕ) :
    workExt q k n = 8769 * q + 141981181480 * k + k * (n * 18334 + 3) := by
  unfold workExt
  rw [byteTraceEntryExt_total, perAcceptanceExt_total, selectExtCost_total]
  ring

/-- `workExt` dominates the earlier `HISTEXT` formula (`work + k * (n * 6112 + 2)`). -/
theorem workHist_le_workExt (q k n : ℕ) :
    Hist.work q k + k * (n * 6112 + 2) ≤ workExt q k n := by
  rw [Hist.work, workExt_eq]
  have h1 : 5912 * q ≤ 8769 * q := Nat.mul_le_mul_right q (by omega)
  have h2 : 99014419355 * k ≤ 141981181480 * k := Nat.mul_le_mul_right k (by omega)
  have h3 : n * 6112 + 2 ≤ n * 18334 + 3 := Nat.add_le_add (Nat.mul_le_mul_left n (by omega)) (by omega)
  have h4 : k * (n * 6112 + 2) ≤ k * (n * 18334 + 3) := Nat.mul_le_mul_left k h3
  omega

/-- Exact value of the earlier `HISTEXT` reserve at `N = 2^20`, `Q = 2^96`, `K = 2^40`. -/
def reserveHist : ℕ := Hist.reserve

theorem reserveHist_eq : reserveHist = 468396896900244925496667316158464 := by
  unfold reserveHist Hist.reserve
  rw [Hist.work96]
  norm_num

/-- Exact value of the extended metered reserve at `N = 2^20`, `Q = 2^96`, `K = 2^40`. -/
def reserveExt : ℕ := workExt (2^96 + 1124 * 2^20) (2^40) (2^20)

theorem reserveExt_eq : reserveExt = 694751757264831599199516970975232 := by
  unfold reserveExt
  rw [workExt_eq]
  norm_num

/-- Actual extended cost charged to a sample's trace and fixed campaign request count `n`. -/
def stepsExt {I V : Type} {h n r k : ℕ}
    (g : Redirect3.Game d1 I V h n r k) (P : ReplayLog I V n r k)
    (z : Sample h n r) : ℕ :=
  workExt (P.trace (plan g z.1) z.2).length k n

theorem stepsExt_le_workExt {I V : Type} {h n r k Q : ℕ}
    (g : Redirect3.Game d1 I V h n r k) (P : ReplayLog I V n r k)
    (z : Sample h n r)
    (hlen : (P.trace (plan g z.1) z.2).length ≤ Q + 1124 * n) :
    stepsExt g P z ≤ workExt (Q + 1124 * n) k n := by
  unfold stepsExt
  rw [workExt_eq, workExt_eq]
  have h1 : 8769 * (P.trace (plan g z.1) z.2).length ≤ 8769 * (Q + 1124 * n) :=
    Nat.mul_le_mul_left 8769 hlen
  omega

/-- The extended charge always dominates `Pin3.runBatch` plus `Select.allRows` `OpCost.total`
whenever the observed request list has length `n`. -/
theorem allRows_le_stepsExt {I V : Type} {h n r k : ℕ}
    (g : Redirect3.Game d1 I V h n r k) (m : Menu g v2Geometry)
    (P : ReplayLog I V n r k) (z : Sample h n r)
    (hobs : (P.observe (plan g z.1) z.2).2.length = n) :
    (allRows g m P z).cost.total ≤ stepsExt g P z := by
  have hall : (allRows g m P z).cost.total ≤
      Hist.work (P.trace (plan g z.1) z.2).length k +
      k * ((P.observe (plan g z.1) z.2).2.length * 6112 + 2) := by
    have step := OpCost.total_le_of_le (sumFin_le_const (n := k) fun i =>
      selectCost (plan g z.1).family (P.observe (plan g z.1) z.2).2
        ((plan g z.1).submit (P.observe (plan g z.1) z.2) i) (m.rows z.1)
        ((Pin3.runBatch (P.trace (plan g z.1) z.2)
          ((plan g z.1).submit (P.observe (plan g z.1) z.2))).val i))
    rw [OpCost.total_smul, OpCost.total_add, OpCost.total_smul] at step
    unfold allRows
    dsimp only
    rw [bind_cost, tabM_cost, OpCost.total_add]
    exact Nat.add_le_add (V2.Campaign.Pin3.runCost _ _) step
  have hsub := hall.trans (workHist_le_workExt (P.trace (plan g z.1) z.2).length k
    (P.observe (plan g z.1) z.2).2.length)
  rw [hobs] at hsub
  exact hsub

section Receipts
variable {I V α : Type} {h n r k : ℕ}
    (g : Redirect3.Game d1 I V h n r k) (P : ReplayLog I V n r k)

/-- Cost of indexing this byte log once and solving its submitted offers. -/
def operational (z : Sample h n r) :=
  let b := plan g z.1
  (V2.Campaign.Pin3.runBatch (P.trace b z.2) (b.submit (P.observe b z.2))).cost.total

theorem operational_le (z : Sample h n r) : operational g P z ≤ stepsExt g P z := by
  let b := plan g z.1
  exact (V2.Campaign.Pin3.runCost (P.trace b z.2) (b.submit (P.observe b z.2))).trans
    ((Nat.le_add_right _ _).trans (workHist_le_workExt _ _ n))

/-- The reduction has to exhibit a run of E with exactly the solver charge.
The separate path allowance applies only to the node reduction. -/
def MeteredRun (E : Runs (Sample h n r) α k) (μ : PMF (Sample h n r))
    (a : Sample h n r → Option α) (q u : ℕ) (node : Bool := false) : Prop :=
  ∃ log, E μ a log ∧ ∀ z, Work.charge (log z).caller ≤ q ∧
    Work.charge (log z).extra ≤ u + (if node then 50 else 0) ∧
    Work.charge (log z).batch = operational g P z

variable {g P} {E : Runs (Sample h n r) α k} {μ : PMF (Sample h n r)}
    {a : Sample h n r → Option α} {q u reserve : ℕ}

theorem costed (size : ∀ z, stepsExt g P z ≤ reserve)
    (run : MeteredRun g P E μ a q u) : Costed E μ a q (u + reserve) := by
  obtain ⟨log, ok, bill⟩ := run
  refine ⟨log, ok, fun z => ?_⟩
  obtain ⟨hc, he, hb⟩ := bill z
  have le := (operational_le g P z).trans (size z)
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at he
  exact ⟨hc, Nat.add_le_add he (hb.le.trans le)⟩

theorem costedNode (size : ∀ z, stepsExt g P z ≤ reserve)
    (run : MeteredRun g P E μ a q u true) : Costed E μ a q (u + reserve + 50) := by
  obtain ⟨log, ok, bill⟩ := run
  refine ⟨log, ok, fun z => ?_⟩
  obtain ⟨hc, he, hb⟩ := bill z
  have le := (operational_le g P z).trans (size z)
  simp only [↓reduceIte] at he
  exact ⟨hc, by omega⟩
end Receipts

#print axioms publicBytes_serial_bound
#print axioms byteTraceEntryExt_total
#print axioms perAcceptanceExt_total
#print axioms matchesExt_total
#print axioms selectExtCost_total
#print axioms workExt_eq
#print axioms workHist_le_workExt
#print axioms reserveHist_eq
#print axioms reserveExt_eq
#print axioms stepsExt_le_workExt
#print axioms allRows_le_stepsExt
#print axioms operational_le
#print axioms costed
#print axioms costedNode
end V2Model.B3.Joint3
