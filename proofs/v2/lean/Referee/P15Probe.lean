import P14.Owner
import P15.NonVacuity
import P11.Publication
import P12.Fibre

/-!
Independent referee probes for Lean Pass 15 (`docs/v2-128/LEAN-P15.md`, `P15/*.lean`, `P14/*.lean`).

Part 1 — Universal geometry independence (Key Question 1):
  - `p15_ordered_indep_geometry`: `Payment.ordered D₁ = Payment.ordered D₂` for any two
    `Geometry M F G`, because `M = ZMod p` is a prime field so every ring homomorphism `M →+* F`
    equals `algebraMap M F`.
  - `p15_relation_indep_geometry`: `Payment.relation s D₁ = Payment.relation s D₂` for all
    `D₁, D₂ : Geometry M F G`.
  - `p15_wTraceLog_valid_any_geometry`: `Valid (Payment.relation wStmt D) wTraceLog` holds for
    EVERY `D : Geometry M F G`, not only `probeGeometry`.
  - `p15_realWitnesses_any_geometry`: `RealWitnesses e wFamily (wWitnessFor D e) wActOf` holds
    universally over ANY `D : Geometry M F G` (including any future concrete V2 circle geometry).
  - `p15_real_indep_geometry`: `Wire.real e wFamily (wWitnessFor D₁ e) t = Wire.real e wFamily (wWitnessFor D₂ e) t`
    for every adaptive client `t`: `Wire.real` reads only `request (w i)` (which ignores `(w i).1`)
    and evaluates the actual V2 circle domain (`Trial.Domain.node`, `g = (2, 1268011823)`, `N = 2^21`).
  - `p15_campaignPrivacy_any_geometry`, `p15_ownerPrivacy130_any_geometry`: instantiate the headline
    privacy theorems universally over ANY `D : Geometry M F G`.

Part 2 — Genuineness, non-degeneracy, and multi-witness indistinguishability (Key Question 2):
  - `p15_withdrawal_nontrivial`: checks nontrivial withdrawal fields (`transfer = false`, `asset = 1`,
    `fee = 37`, `amount = 100`, conservation `187 - 100 - 87 = 0` and `87 - 50 - 37 = 0`, nonzero
    secret key `wSk 0 = 7`, and nontrivial trace entries).
  - `p15_validPayment_nonzero_mask_and_pole`: evaluates `ValidPayment` on `coeffWitness wTraceLog`
    at BOTH a nonzero free-mask vector (`probeMaskVec`, `freeMap probeMaskVec ≠ 0`) AND a LogUp pole
    challenge `z = ((0, 0), (0, 0))`.
  - `p15_two_distinct_witnesses_indistinguishable`: constructs a SECOND distinct valid logical-order
    witness `wTraceLogPerturbed ≠ wTraceLog` for the EXACT SAME public withdrawal `wPublic` (varying
    a trailing free cell and row 1023 balance), proves `Valid`, `normal`, and `RealWitnesses` for
    both universally over `D`, and derives `Close (real ... w₁ t) (real ... w₂ t) (2 * dy 130)`.

Part 3 — Coefficient-order equivalence, soundness layout, and Rust cell-map agreement (Key Question 3):
  - `p15_coeffRelation_iff_relation`: `Valid (coeffRelation s D) (coeffWitness t) ↔ Valid (Payment.relation s D) t`.
  - `p15_coeffWitness_invol`: `coeffWitness (coeffWitness t) = t`.
  - `p15_rowLayout_preserved`: `RowLayout D (Payment.air s opening) Payment.perm (Payment.relation s D)`
    remains unchanged for every `D, s, opening`.
  - `p15_free_cells_match_rust`: symbolic proof covering all `1023 × 27 = 27,621` non-balancing cells
    between `P6/Free.lean`'s trailing columns `27 - width ≤ c` and Rust's
    `is_free_base_cell_24(row, col)` (`f5w24_trace.rs:427-451`).
  - `p15_s2_row_matches_concrete`: symbolic proof covering all `1,024` indices between Rust's
    `Variant::S2.row(j)` (`transport.rs:4,13`) and `V2.ZK.Concrete.row(j)`, plus involution and
    `row 1023 = 1023`.

Part 4 — P11 determinant certificates and guard floor independence (Key Question 4):
  - `p15_common_rows_width_27`: every one of the 221 `common` rows used by `traceMatrix` (`P11/Trace.lean`)
    has `width = 27`, so `27 - width + j = j` (hence the Pass 14 `Concrete.col` bug never touched
    `traceMatrix`, the P11 minors, or the guard probability floor).
  - `p15_four_cost_bounds`: verifies `Trial.Four.cost` bounds used in `campaignBound`.

Part 5 — Adversarial negative probes (sensitivity of `ValidPayment` and leak rejection):
  - `p15_validPayment_rejects_constrained_perturbation`: adding `1` to constrained cell `(row 0, col 0)`
    of `coeffWitness wTraceLog` breaks `ValidPayment` (so `ValidPayment` is neither empty nor vacuous).
  - `p15_rejects_leak_on_concrete_withdrawal` and `p15_rejects_bodyLeak_on_concrete_withdrawal`:
    verify `RealWitnesses` rejects both `leakArith` and `bodyLeakArith` on the concrete withdrawal.
-/

noncomputable section

namespace V2.Referee.P15

open PMF Finset
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK V2.ZK.Honest V2.ZK.Concrete V2.ZK.Hybrid V2.ZK.Hybrid.Lazy V2.ZK.Campaign
open V2.ZK.Campaign.Seeded V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint
open V2.ZK.Campaign.Seeded.Online.Wire.Attempted
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK.P15
open scoped Classical V2.Sound.Concrete

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512

attribute [local irreducible] wTraceLog realArith Concrete.freeMap

/-! ### Part 1: Universal geometry independence (Key Question 1) -/

/-- Because `M = ZMod p` is a prime field, `D.b : M →+* F` equals `algebraMap M F` for every
`D : Geometry M F G`, so `Payment.ordered` is independent of the geometry. -/
theorem p15_ordered_indep_geometry (D₁ D₂ : Geometry M F G) :
    Payment.ordered D₁ = Payment.ordered D₂ := by
  funext a c r
  unfold Payment.ordered
  rw [ringHom_eq_algebraMap D₁.b, ringHom_eq_algebraMap D₂.b]

/-- `Payment.relation s D` is identical for every `D : Geometry M F G`. -/
theorem p15_relation_indep_geometry (D₁ D₂ : Geometry M F G) (s : Payment.Statement) :
    Payment.relation s D₁ = Payment.relation s D₂ := by
  unfold Payment.relation
  rw [p15_ordered_indep_geometry D₁ D₂]

/-- The concrete withdrawal trace `wTraceLog` satisfies `Payment.relation wStmt D` for EVERY
`D : Geometry M F G` (not merely `probeGeometry`). -/
theorem p15_wTraceLog_valid_any_geometry (D : Geometry M F G) :
    Valid (Payment.relation wStmt D) wTraceLog := by
  rw [p15_relation_indep_geometry D V2.Referee.Sound.probeGeometry wStmt]
  exact wTraceLog_valid

/-- Online witness family for `wFamily` parameterised by an arbitrary `D : Geometry M F G`. -/
def wWitnessFor (D : Geometry M F G) (e : Fin orderF ≃ F) :
    ∀ _ : Unit, V2.ZK.Campaign.Seeded.Online.Witness (statement (wFamily ())) :=
  fun _ =>
    ⟨D,
     ⟨wTraceLog, by
       rw [show (statement (wFamily ())).statement = wStmt from wPublic_stmt_eq]
       exact p15_wTraceLog_valid_any_geometry D⟩,
     fun _ _ _ _ => ⟨0, 0, 0, ((0, 0), (0, 0)), 0, 0, 0⟩,
     realArith e (statement wPublic) (coeffWitness wTraceLog) (wActOf ())⟩

/-- `RealWitnesses` is satisfiable for EVERY `D : Geometry M F G`. -/
theorem p15_realWitnesses_any_geometry (D : Geometry M F G) (e : Fin orderF ≃ F) :
    RealWitnesses e wFamily (wWitnessFor D e) wActOf := by
  intro i
  cases i
  refine ⟨⟨wTraceCoeff_normal, rfl⟩, ?_⟩
  exact validPayment_of_valid (statement wPublic) D
    ⟨wTraceLog, by rw [wPublic_stmt_eq]; exact p15_wTraceLog_valid_any_geometry D⟩

private theorem instantiate_eq_of_request {I V : Type}
    (input : I → Online.Input)
    (w₁ w₂ : ∀ i, Online.Witness (input i))
    (hreq : ∀ i, request (w₁ i) = request (w₂ i)) :
    ∀ {n r : ℕ} (s : Strategy I V n r),
      instantiate input w₁ s = instantiate input w₂ s
  | _, _, .done _ => rfl
  | _, _, .ask b k => congrArg (Online.Calls.ask b) (funext fun z => instantiate_eq_of_request input w₁ w₂ hreq (k z))
  | _, _, .pay i k => by
      simp only [instantiate, hreq i]
      exact congrArg (Online.Calls.pay (request (w₂ i)))
        (funext fun o => instantiate_eq_of_request input w₁ w₂ hreq (k o))

/-- `Wire.real` never inspects the geometry field `(w i).1`: replacing `D₁` with any other
`D₂ : Geometry M F G` produces the exact same campaign output distribution for every client `t`. -/
theorem p15_real_indep_geometry (D₁ D₂ : Geometry M F G) (e : Fin orderF ≃ F)
    {V : Type} {n r : ℕ} (t : Client Unit V n r) :
    real e wFamily (wWitnessFor D₁ e) t = real e wFamily (wWitnessFor D₂ e) t := by
  have hreq : ∀ i : Unit, request (wWitnessFor D₁ e i) = request (wWitnessFor D₂ e i) := fun _ => rfl
  have hinst : instantiate (statement ∘ wFamily) (wWitnessFor D₁ e) (client t) =
      instantiate (statement ∘ wFamily) (wWitnessFor D₂ e) (client t) :=
    instantiate_eq_of_request (statement ∘ wFamily) (wWitnessFor D₁ e) (wWitnessFor D₂ e) hreq (client t)
  unfold Wire.real domain Online.campaign
  rw [hinst]

/-- `campaignPrivacy` instantiated universally over ANY `D : Geometry M F G`. -/
theorem p15_campaignPrivacy_any_geometry (D : Geometry M F G) (e : Fin orderF ≃ F) :
    Close (real e wFamily (wWitnessFor D e) onePaymentClient)
      (interact e wFamily onePaymentClient start)
      (campaignBound 1 1 0 0) :=
  campaignPrivacy e wFamily (wWitnessFor D e) wActOf onePaymentClient 1 0 0 (by omega)
    (p15_realWitnesses_any_geometry D e)

/-- `ownerPrivacy130` instantiated universally over ANY `D : Geometry M F G`. -/
theorem p15_ownerPrivacy130_any_geometry (D : Geometry M F G) (e : Fin orderF ≃ F) :
    Close (real e wFamily (wWitnessFor D e) (repeatPayClient (2 ^ 20)))
      (interact e wFamily (repeatPayClient (2 ^ 20)) start)
      (dy 130) :=
  ownerPrivacy130 e wFamily (wWitnessFor D e) wActOf (repeatPayClient (2 ^ 20)) (by omega)
    (p15_realWitnesses_any_geometry D e)

/-- The V2 domain constants hardcoded inside `Wire.real` match `domain.rs` (`FIBRE_COUNT = 2^21`,
generator `g = (2, 1268011823)`). -/
theorem p15_v2_domain_constants :
    N = 2 ^ 21 ∧
    Trial.Domain.g = ((2 : M), (1268011823 : M)) :=
  ⟨by decide, rfl⟩

/-! ### Part 2: Genuineness, non-degeneracy, and multi-witness indistinguishability (Key Question 2) -/

def probeFreeCoord : Concrete.Free := ⟨(0, 0), ⟨0, by decide⟩⟩
def probeMaskVec : V M 8250 := Pi.single (Concrete.source probeFreeCoord) (1 : M)
def row0 : IOP.Row := Payment.number.symm ⟨0, by decide⟩

theorem row0_perm_eq : Payment.perm row0 = row0 := by
  unfold Payment.perm row0
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  apply congrArg Payment.number.symm
  apply Fin.ext
  decide

/-- The concrete withdrawal has nontrivial payment parameters, balance conservation, and nonzero
secret key limbs. -/
theorem p15_withdrawal_nontrivial :
    wData.transfer = false ∧
    wData.asset = (1 : M) ∧
    wData.fee = (37 : M) ∧
    wData.amount = (100 : M) ∧
    wTraceRaw 1014 0 = (187 : M) ∧
    wTraceRaw 1014 1 = (100 : M) ∧
    wTraceRaw 1014 2 = (87 : M) ∧
    wTraceRaw 1015 0 = (87 : M) ∧
    wTraceRaw 1015 1 = (50 : M) ∧
    wSk 0 = (7 : M) ∧
    wSk 0 ≠ 0 ∧
    wData.amount + (50 : M) + wData.fee = (187 : M) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold wTraceRaw; decide
  · unfold wTraceRaw; decide
  · unfold wTraceRaw; decide
  · unfold wTraceRaw; decide
  · unfold wTraceRaw; decide
  · unfold wSk; decide
  · unfold wSk; decide
  · unfold wData; decide

/-- `ValidPayment` holds at a nonzero mask vector (`freeMap probeMaskVec ≠ 0`) and at a LogUp
denominator pole challenge `z = ((0, 0), (0, 0))`. -/
theorem p15_validPayment_nonzero_mask_and_pole :
    Concrete.freeMap probeMaskVec ≠ 0 ∧
    (∀ r : IOP.Row, ∀ j : Fin 33,
      Payment.rows (statement wPublic).statement ((0, 0), (0, 0))
        (realTrace (coeffWitness wTraceLog) probeMaskVec
          (wActOf () probeMaskVec ((0, 0), (0, 0)))) r j = 0) ∧
    (∀ j : Fin 4,
      Payment.sums
        (realTrace (coeffWitness wTraceLog) probeMaskVec
          (wActOf () probeMaskVec ((0, 0), (0, 0)))) j = 0) := by
  have hvp := (wRealWitnesses ((Fintype.equivFin F).symm) ()).2 probeMaskVec ((0, 0), (0, 0))
  refine ⟨?_, hvp.1, hvp.2⟩
  intro hzero
  have hval : Concrete.freeMap probeMaskVec ⟨24, by decide⟩ row0 = 0 := by
    rw [hzero]; rfl
  have h1 : Concrete.freeMap probeMaskVec ⟨24, by decide⟩ row0 = 1 := by
    rw [show Concrete.freeMap probeMaskVec = Concrete.dir probeFreeCoord from
      Concrete.basisFree probeFreeCoord]
    have hcol : Concrete.col probeFreeCoord = ⟨24, by decide⟩ := by decide
    have hcoeff : Concrete.coeff probeFreeCoord = ⟨0, by decide⟩ := by decide
    have hinact : Concrete.inactive (Concrete.coeff probeFreeCoord) = true := by
      rw [hcoeff]; decide
    have hne : row0 ≠ Payment.number.symm ⟨1023, by decide⟩ := by
      intro h
      have hv := congrArg (fun r => (Payment.number r).val) h
      simp only [row0, Equiv.apply_symm_apply] at hv
      exact absurd hv (by decide)
    rw [Concrete.dir, if_pos hinact, hcol, hcoeff]
    change Concrete.unit ⟨24, by decide⟩ ⟨0, by decide⟩ ⟨24, by decide⟩ row0 -
      Concrete.unit ⟨24, by decide⟩ ⟨1023, by decide⟩ ⟨24, by decide⟩ row0 = 1
    simp only [Concrete.unit, Pi.single_apply]
    change (if row0 = row0 then (1 : M) else 0) -
      (if row0 = Payment.number.symm ⟨1023, by decide⟩ then (1 : M) else 0) = 1
    rw [if_pos rfl, if_neg hne, sub_zero]
  rw [h1] at hval
  exact one_ne_zero hval

/-- A second, distinct valid logical-order witness trace for the EXACT SAME public withdrawal
`wPublic`, obtained by adding a balanced trailing free-cell perturbation `probeMaskVec`. -/
def wTraceLogPerturbed : IOP.Witness M :=
  wTraceLog + coeffWitness (Concrete.freeMap probeMaskVec)

theorem coeffWitness_add (a b : IOP.Witness M) :
    coeffWitness (a + b) = coeffWitness a + coeffWitness b := by
  funext c r; rfl

theorem coeffWitness_wTraceLogPerturbed :
    coeffWitness wTraceLogPerturbed = coeffWitness wTraceLog + Concrete.freeMap probeMaskVec := by
  unfold wTraceLogPerturbed
  rw [coeffWitness_add]
  congr 1
  exact unpermute_perm_invol _

theorem wTraceLogPerturbed_ne : wTraceLogPerturbed ≠ wTraceLog := by
  intro heq
  have hcw : coeffWitness wTraceLogPerturbed = coeffWitness wTraceLog :=
    congrArg coeffWitness heq
  rw [coeffWitness_wTraceLogPerturbed] at hcw
  have hzero : Concrete.freeMap probeMaskVec = 0 := by
    simpa using congrArg (fun x => x - coeffWitness wTraceLog) hcw
  exact p15_validPayment_nonzero_mask_and_pole.1 hzero

private theorem endpoint_constrained :
    Payment.edges.all (fun e =>
      decide (e.src.r < 1023 ∧ e.src.start + e.src.width ≤ 27 - Concrete.width (e.src.r / 16) (e.src.r % 16) ∧
              e.dst.r < 1023 ∧ e.dst.start + e.dst.width ≤ 27 - Concrete.width (e.dst.r / 16) (e.dst.r % 16))) = true := by
  decide

private theorem pattern_congr_probe (a₁ a₂ : Payment.BaseTrace)
    (hcell : ∀ r c, r < 1023 → c < 27 → c < 27 - Concrete.width (r / 16) (r % 16) →
      Payment.cell a₁ r c = Payment.cell a₂ r c)
    (i : Link) (side : Payment.Edge → Payment.Endpoint)
    (hside : side = Payment.Edge.src ∨ side = Payment.Edge.dst) :
    Payment.pattern a₁ i (side (Payment.edge i)) = Payment.pattern a₂ i (side (Payment.edge i)) := by
  have hall := of_decide_eq_true (List.all_eq_true.mp endpoint_constrained
    (Payment.edge i) (List.getElem_mem _))
  have hbound : (side (Payment.edge i)).r < 1023 ∧
      (side (Payment.edge i)).start + (side (Payment.edge i)).width ≤
        27 - Concrete.width ((side (Payment.edge i)).r / 16) ((side (Payment.edge i)).r % 16) := by
    rcases hside with rfl | rfl
    · exact ⟨hall.1, hall.2.1⟩
    · exact ⟨hall.2.2.1, hall.2.2.2⟩
  unfold Payment.pattern
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkl : k < (side (Payment.edge i)).width := Finset.mem_range.mp hk
  have hcap := Concrete.widthCap ((side (Payment.edge i)).r / 16) ((side (Payment.edge i)).r % 16)
  rw [hcell _ _ hbound.1 (by omega) (by omega)]

theorem wTraceLogPerturbed_valid_any_geometry (D : Geometry M F G) :
    Valid (Payment.relation wStmt D) wTraceLogPerturbed := by
  have hcell : ∀ r c, r < 1023 → c < 27 → c < 27 - Concrete.width (r / 16) (r % 16) →
      Payment.cell (Payment.ordered D wTraceLogPerturbed) r c =
        Payment.cell (Payment.ordered D wTraceLog) r c := by
    intro r c hr hc hcon
    have h1 := base_realTrace_zero_eq_ordered D wTraceLogPerturbed 0
    have h2 := base_realTrace_zero_eq_ordered D wTraceLog 0
    rw [← h1, ← h2, coeffWitness_wTraceLogPerturbed]
    have heq : realTrace (coeffWitness wTraceLog + Concrete.freeMap probeMaskVec) 0 0 =
        realTrace (coeffWitness wTraceLog) probeMaskVec 0 := by
      funext col row
      unfold realTrace
      split_ifs
      · simp only [map_zero, Pi.add_apply, Pi.zero_apply, zero_add, add_comm]
      · rfl
      · rfl
      · rfl
    rw [heq]
    exact realTrace_cell_eq (coeffWitness wTraceLog) probeMaskVec 0 0 r c hr hc hcon
  have hbase := p15_wTraceLog_valid_any_geometry D
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · have hl := lanes_congr wStmt (Payment.ordered D wTraceLogPerturbed)
      (Payment.ordered D wTraceLog) hcell i j
    exact hl.trans (hbase.1 i j)
  · have hc := hbase.2 i
    unfold Payment.relation at hc ⊢
    dsimp only at hc ⊢
    unfold Payment.difference at hc ⊢
    split_ifs with hmem
    · have hmem' : i ∈ (Payment.links wStmt (Payment.ordered D wTraceLog)).enabled := hmem
      rw [if_pos hmem'] at hc
      simp only [Payment.links] at hc ⊢
      have hs := pattern_congr_probe (Payment.ordered D wTraceLogPerturbed) (Payment.ordered D wTraceLog)
        hcell i Payment.Edge.src (.inl rfl)
      have hd := pattern_congr_probe (Payment.ordered D wTraceLogPerturbed) (Payment.ordered D wTraceLog)
        hcell i Payment.Edge.dst (.inr rfl)
      rw [hs, hd]
      exact hc
    · rfl

theorem wTraceLogPerturbed_normal : normal (coeffWitness wTraceLogPerturbed) := by
  rw [coeffWitness_wTraceLogPerturbed]
  unfold normal
  rw [map_add, wTraceCoeff_normal, Concrete.balanced, add_zero]

def wActOfPerturbed : ∀ _ : Unit, ActiveFn :=
  fun _ => honestActOf (statement wPublic).statement (coeffWitness wTraceLogPerturbed)

def wWitnessPerturbed (D : Geometry M F G) (e : Fin orderF ≃ F) :
    ∀ _ : Unit, V2.ZK.Campaign.Seeded.Online.Witness (statement (wFamily ())) :=
  fun _ =>
    ⟨D,
     ⟨wTraceLogPerturbed, by
       rw [show (statement (wFamily ())).statement = wStmt from wPublic_stmt_eq]
       exact wTraceLogPerturbed_valid_any_geometry D⟩,
     fun _ _ _ _ => ⟨0, 0, 0, ((0, 0), (0, 0)), 0, 0, 0⟩,
     realArith e (statement wPublic) (coeffWitness wTraceLogPerturbed) (wActOfPerturbed ())⟩

theorem wRealWitnessesPerturbed (D : Geometry M F G) (e : Fin orderF ≃ F) :
    RealWitnesses e wFamily (wWitnessPerturbed D e) wActOfPerturbed := by
  intro i
  cases i
  refine ⟨⟨wTraceLogPerturbed_normal, rfl⟩, ?_⟩
  exact validPayment_of_valid (statement wPublic) D
    ⟨wTraceLogPerturbed, by rw [wPublic_stmt_eq]; exact wTraceLogPerturbed_valid_any_geometry D⟩

/-- Non-vacuous witness indistinguishability: two distinct valid witnesses
(`wTraceLogPerturbed ≠ wTraceLog`) for the same public withdrawal `wPublic` induce campaign
distributions within `2 * 2^-130` for ANY geometry `D` and `2^20` payments. -/
theorem p15_two_distinct_witnesses_indistinguishable (D : Geometry M F G) (e : Fin orderF ≃ F) :
    wTraceLogPerturbed ≠ wTraceLog ∧
    Close (real e wFamily (wWitnessFor D e) (repeatPayClient (2 ^ 20)))
      (real e wFamily (wWitnessPerturbed D e) (repeatPayClient (2 ^ 20)))
      (2 * dy 130) := by
  refine ⟨wTraceLogPerturbed_ne, ?_⟩
  have h1 := ownerPrivacy130 e wFamily (wWitnessFor D e) wActOf (repeatPayClient (2 ^ 20))
    (by omega) (p15_realWitnesses_any_geometry D e)
  have h2 := ownerPrivacy130 e wFamily (wWitnessPerturbed D e) wActOfPerturbed
    (repeatPayClient (2 ^ 20)) (by omega) (wRealWitnessesPerturbed D e)
  intro test
  have d1 := h1 test
  have d2 := h2 test
  have htri :
      |yes ((real e wFamily (wWitnessFor D e) (repeatPayClient (2 ^ 20))).bind test) -
       yes ((real e wFamily (wWitnessPerturbed D e) (repeatPayClient (2 ^ 20))).bind test)| ≤
      |yes ((real e wFamily (wWitnessFor D e) (repeatPayClient (2 ^ 20))).bind test) -
       yes ((interact e wFamily (repeatPayClient (2 ^ 20)) start).bind test)| +
      |yes ((real e wFamily (wWitnessPerturbed D e) (repeatPayClient (2 ^ 20))).bind test) -
       yes ((interact e wFamily (repeatPayClient (2 ^ 20)) start).bind test)| := by
    have h := abs_sub_le
      (yes ((real e wFamily (wWitnessFor D e) (repeatPayClient (2 ^ 20))).bind test))
      (yes ((interact e wFamily (repeatPayClient (2 ^ 20)) start).bind test))
      (yes ((real e wFamily (wWitnessPerturbed D e) (repeatPayClient (2 ^ 20))).bind test))
    rwa [abs_sub_comm (yes ((interact e wFamily (repeatPayClient (2 ^ 20)) start).bind test))] at h
  linarith

/-! ### Part 3: Coefficient-order equivalence, soundness layout, and Rust agreement (Key Question 3) -/

/-- `coeffRelation` on `coeffWitness t` is logically equivalent to `Payment.relation` on `t`. -/
theorem p15_coeffRelation_iff_relation (D : Geometry M F G) (s : Payment.Statement)
    (t : IOP.Witness M) :
    Valid (coeffRelation s D) (coeffWitness t) ↔ Valid (Payment.relation s D) t := by
  constructor
  · intro ⟨hl, hc⟩
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · have h := hl i j
      simp only [coeffRelation, coeffWitness, unpermute_perm_invol] at h
      exact h
    · have h := hc i
      simp only [coeffRelation, coeffWitness, unpermute_perm_invol] at h
      exact h
  · intro hv
    exact (toCoeffTrace ⟨t, hv⟩).2

/-- `coeffWitness` is an involution. -/
theorem p15_coeffWitness_invol (t : IOP.Witness M) :
    coeffWitness (coeffWitness t) = t :=
  unpermute_perm_invol t

/-- The soundness-side `RowLayout` theorem (`P6/Payment.lean:97`) relating `Payment.air`,
`Payment.perm`, and `Payment.relation` is completely unchanged. -/
theorem p15_rowLayout_preserved (D : Geometry M F G) (s : Payment.Statement)
    (opening : IOP.Air F G) :
    RowLayout D (Payment.air s opening) Payment.perm (Payment.relation s D) :=
  Payment.layout s D opening

/-- Verbatim translation of Rust `is_free_base_cell_24` (`f5w24_trace.rs:427-451`). -/
def rustFree24 (row col : ℕ) : Bool :=
  if row ≥ 1024 ∨ col ≥ 27 then false
  else
    let blk := row / 16
    let loc := row % 16
    if col < 24 then
      if blk < 57 then decide (13 ≤ loc)
      else if blk < 63 then
        if loc = 1 ∨ loc = 5 ∨ loc = 9 ∨ loc = 13 then decide (11 ≤ col)
        else if loc = 2 ∨ loc = 6 ∨ loc = 10 ∨ loc = 14 then decide (20 ≤ col)
        else true
      else
        let b63 : List ℕ := [11, 11, 11, 11, 11, 11, 19, 16, 11, 13, 12, 0, 11, 0, 11, 0]
        decide (b63.getD loc 27 ≤ col)
    else
      !(decide (blk < 57 ∧ 2 ≤ loc ∧ loc ≤ 5))

/-- Symbolic proof covering all `1023 × 27 = 27,621` non-balancing cells: `P6/Free.lean`'s
trailing free columns `27 - width ≤ c` agree identically with Rust's `is_free_base_cell_24`. -/
theorem p15_free_cells_match_rust (r : Fin 1023) (c : Fin 27) :
    rustFree24 r.val c.val = decide (27 - Concrete.width (r.val / 16) (r.val % 16) ≤ c.val) := by
  have hr : r.val < 1023 := r.isLt
  have hc : c.val < 27 := c.isLt
  have hloc : r.val % 16 < 16 := Nat.mod_lt _ (by decide)
  unfold rustFree24 Concrete.width
  rw [if_neg (by omega)]
  dsimp only
  by_cases hcol : c.val < 24
  · rw [if_pos hcol]
    by_cases hb57 : r.val / 16 < 57
    · rw [if_pos hb57, if_pos hb57]
      unfold Concrete.early
      split_ifs <;> simp <;> omega
    · rw [if_neg hb57, if_neg hb57]
      by_cases hb63 : r.val / 16 < 63
      · rw [if_pos hb63, if_pos hb63]
        unfold Concrete.middle
        split_ifs <;> simp <;> omega
      · rw [if_neg hb63, if_neg hb63]
        have hlt15 : r.val % 16 < 15 := by omega
        unfold Concrete.last
        generalize r.val % 16 = loc at hlt15 ⊢
        interval_cases loc <;> simp
  · rw [if_neg hcol]
    by_cases hb57 : r.val / 16 < 57
    · rw [if_pos hb57]
      unfold Concrete.early
      split_ifs <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega
    · rw [if_neg hb57]
      by_cases hb63 : r.val / 16 < 63
      · rw [if_pos hb63]
        unfold Concrete.middle
        split_ifs <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega
      · rw [if_neg hb63]
        have hlt15 : r.val % 16 < 15 := by omega
        unfold Concrete.last
        split_ifs <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

/-- Verbatim translation of Rust `Variant::S2.row` (`transport.rs:4,13`) with `TAU = [3,4,2,0,1]`. -/
def rustS2Row (j : ℕ) : ℕ :=
  let d0 := (j % 4) * 64
  let d1 := ((j / 4) % 4) * 256
  let d2 := ((j / 16) % 4) * 16
  let d3 := ((j / 64) % 4) * 1
  let d4 := ((j / 256) % 4) * 4
  d0 + d1 + d2 + d3 + d4

/-- Symbolic proof covering all `1,024` indices between Rust `Variant::S2.row` and Lean
`V2.ZK.Concrete.row`, plus involution and `row 1023 = 1023`. -/
theorem p15_s2_row_matches_concrete (j : Fin 1024) :
    rustS2Row j.val = Concrete.row j.val ∧
    Concrete.row (Concrete.row j.val) = j.val ∧
    Concrete.row 1023 = 1023 := by
  refine ⟨?_, ?_, by decide⟩
  · unfold rustS2Row Concrete.row; ring
  · have h := congrArg Fin.val (Payment.involution j)
    exact h

/-! ### Part 4: P11 determinant certificates and guard floor independence (Key Question 4) -/

/-- Every one of the 221 `common` rows used by `traceMatrix` (`P11/Trace.lean`) has `width = 27`,
so `27 - width + j = j` on all 221 common rows. Hence the Pass 14 `Concrete.col` bug never
affected `traceMatrix`, `P11/Trace.lean`, or any P11 guard probability floor. -/
theorem p15_common_rows_width_27 (k : Fin 221) :
    Concrete.width (Concrete.row (Concrete.column Concrete.common k.val) / 16)
      (Concrete.row (Concrete.column Concrete.common k.val) % 16) = 27 := by
  have hlt := k.isLt.trans_eq Concrete.commonSize.symm
  have hmem := List.getElem_mem (l := (List.range 1024).filter Concrete.common) hlt
  rw [List.mem_filter, List.mem_range] at hmem
  let j : Fin 1024 := ⟨_, hmem.1⟩
  have hcol : Concrete.column Concrete.common k.val = j.val := by
    unfold Concrete.column
    simp only [List.getElem?_eq_getElem hlt, Option.getD_some, j]
  rw [hcol]
  exact Concrete.includes j hmem.2

/-- Exact rational bounds on `Trial.Four.cost` used in `campaignBound` (`B3` geometric sum). -/
theorem p15_four_cost_bounds :
    (188190 : ℚ) / (2097152 - 20) + 15870 / (2 ^ 31 - 1) ≤ Trial.Four.cost ∧
    Trial.Four.cost < 897443 / 10000000 :=
  ⟨four_cost_lower, Trial.Four.upper⟩

/-! ### Part 5: Adversarial negative probes (sensitivity of `ValidPayment` and leak rejection) -/

/-- Corrupting a single constrained cell `(row 0, col 0)` of `coeffWitness wTraceLog` by `+1`
breaks `ValidPayment`: `ValidPayment` is neither empty nor tautologically true. -/
theorem p15_validPayment_rejects_constrained_perturbation :
    ¬ ValidPayment (statement wPublic)
        (coeffWitness wTraceLog + Concrete.unit ⟨0, by decide⟩ ⟨0, by decide⟩) (wActOf ()) := by
  intro hvp
  have hrow := (hvp 0 ((0, 0), (0, 0))).1 row0 ⟨7, by decide⟩
  have hbase := (wRealWitnesses ((Fintype.equivFin F).symm) ()).2 0 ((0, 0), (0, 0))
  have hrow0 := hbase.1 row0 ⟨7, by decide⟩
  unfold Payment.rows at hrow hrow0
  rw [dif_pos (by decide : (7 : ℕ) < 31)] at hrow hrow0
  have hperm : Payment.perm.symm row0 = row0 := (Payment.perm.symm_apply_eq).mpr row0_perm_eq.symm
  rw [hperm] at hrow hrow0
  unfold Payment.lanes at hrow hrow0
  rw [if_neg (by decide : ¬ (7 : ℕ) < 7)] at hrow hrow0
  have hnum0 : (Payment.number row0).val = 0 := by
    unfold row0; simp
  dsimp only at hrow hrow0
  rw [hnum0] at hrow hrow0
  let aBad := Payment.base (realTrace (coeffWitness wTraceLog + Concrete.unit ⟨0, by decide⟩ ⟨0, by decide⟩) 0
    (wActOf () 0 ((0, 0), (0, 0))))
  let aGood := Payment.base (realTrace (coeffWitness wTraceLog) 0
    (wActOf () 0 ((0, 0), (0, 0))))
  have hcell0 : Payment.cell aBad 0 0 = Payment.cell aGood 0 0 + 1 := by
    change algebraMap M F (Concrete.freeMap 0 ⟨0, by decide⟩ (Payment.perm row0) +
      (coeffWitness wTraceLog + Concrete.unit ⟨0, by decide⟩ ⟨0, by decide⟩) ⟨0, by decide⟩ (Payment.perm row0)) =
      algebraMap M F (Concrete.freeMap 0 ⟨0, by decide⟩ (Payment.perm row0) +
      coeffWitness wTraceLog ⟨0, by decide⟩ (Payment.perm row0)) + 1
    rw [row0_perm_eq, map_zero]
    simp only [Pi.zero_apply, zero_add, Pi.add_apply, Concrete.unit, Pi.single_apply,
      row0, ite_true, map_add, map_one]
  have hcell_ne : ∀ c : ℕ, c < 4 → c ≠ 0 → Payment.cell aBad 0 c = Payment.cell aGood 0 c := by
    intro c hc hne
    have hcmod : c % 27 = c := Nat.mod_eq_of_lt (by omega)
    let cf : Fin 27 := ⟨c % 27, by omega⟩
    have hcne : cf ≠ ⟨0, by decide⟩ := by
      intro h; exact hne (by simpa [cf, hcmod] using congrArg Fin.val h)
    have hlt27 : (IOP.baseCol cf).val < 27 := cf.isLt
    unfold Payment.cell aBad aGood Payment.base realTrace
    change (if h : (IOP.baseCol cf).val < 27 then _ else _) =
      (if h : (IOP.baseCol cf).val < 27 then _ else _)
    rw [dif_pos hlt27, dif_pos hlt27]
    congr 1
    simp only [Pi.add_apply, Concrete.unit, Pi.single_apply]
    have hcf : (⟨(IOP.baseCol cf).val, hlt27⟩ : Fin 27) = cf := Fin.ext rfl
    rw [hcf, if_neg hcne, Pi.zero_apply, add_zero]
  have hdiff : Payment.pack (Payment.payment (statement wPublic).statement 0
      (Payment.cell aBad 0) (Payment.cell aBad 1) (Payment.cell aBad 12)) 0 -
      Payment.pack (Payment.payment (statement wPublic).statement 0
      (Payment.cell aGood 0) (Payment.cell aGood 1) (Payment.cell aGood 12)) 0 = 1 := by
    unfold Payment.pack
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    have hp : ∀ k : ℕ, k < 4 →
        Payment.payment (statement wPublic).statement 0
          (Payment.cell aBad 0) (Payment.cell aBad 1) (Payment.cell aBad 12) k -
        Payment.payment (statement wPublic).statement 0
          (Payment.cell aGood 0) (Payment.cell aGood 1) (Payment.cell aGood 12) k =
        if k = 0 then 1 else 0 := by
      intro k hk
      unfold Payment.payment Payment.initial
      have hlt24 : k < 24 := by omega
      have hne1017 : ¬ ((0 : ℕ) = 1017 ∨ (0 : ℕ) = 1018) := by decide
      have hmod0 : (0 : ℕ) % 16 = 0 := by decide
      have hdiv0 : (0 : ℕ) / 16 = 0 := by decide
      have hnnode : ¬ Payment.node 0 := by unfold Payment.node; decide
      simp only [hlt24, ite_true, hne1017, ite_false, hmod0, hdiv0, hnnode, or_true, true_or]
      by_cases hk0 : k = 0
      · subst hk0; rw [if_pos rfl, hcell0]; ring
      · rw [if_neg hk0, hcell_ne k hk hk0]; ring
    have h0 := hp 0 (by decide)
    have h1 := hp 1 (by decide)
    have h2 := hp 2 (by decide)
    have h3 := hp 3 (by decide)
    simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 from rfl,
      show (3 : Fin 4).val = 3 from rfl, mul_zero, zero_add, pow_zero, one_mul]
    simp only [ite_true] at h0
    simp only [show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (3 : ℕ) ≠ 0 by decide, ite_false] at h1 h2 h3
    linear_combination h0 + (AdjoinRoot.root quintic) * h1 +
      (AdjoinRoot.root quintic) ^ 2 * h2 + (AdjoinRoot.root quintic) ^ 3 * h3
  change Payment.pack (Payment.payment (statement wPublic).statement 0
      (Payment.cell aBad 0) (Payment.cell aBad 1) (Payment.cell aBad 12)) 0 = 0 at hrow
  change Payment.pack (Payment.payment (statement wPublic).statement 0
      (Payment.cell aGood 0) (Payment.cell aGood 1) (Payment.cell aGood 12)) 0 = 0 at hrow0
  rw [hrow, hrow0, sub_self] at hdiff
  exact zero_ne_one hdiff

/-- Non-vacuous rejection of `leakArith` on the concrete withdrawal witness family. -/
theorem p15_rejects_leak_on_concrete_withdrawal (D : Geometry M F G) (e : Fin orderF ≃ F)
    (secret : Bool) :
    let wLeak : ∀ _ : Unit, V2.ZK.Campaign.Seeded.Online.Witness (statement (wFamily ())) :=
      fun _ => ⟨D, (wWitnessFor D e ()).2.1, (wWitnessFor D e ()).2.2.1, leakArith secret⟩
    ¬ RealWitnesses e wFamily wLeak wActOf :=
  realWitnesses_rejects_leak e wFamily _ wActOf () secret rfl

def wLeakBody (D : Geometry M F G) (e : Fin orderF ≃ F) (secret : Bool) :
    ∀ _ : Unit, V2.ZK.Campaign.Seeded.Online.Witness (statement (wFamily ())) :=
  fun _ =>
    ⟨D,
     ⟨wTraceLog, by
       rw [show (statement (wFamily ())).statement = wStmt from wPublic_stmt_eq]
       exact p15_wTraceLog_valid_any_geometry D⟩,
     fun _ _ _ _ => ⟨0, 0, 0, ((0, 0), (0, 0)), 0, 0, 0⟩,
     bodyLeakArith e (statement (wFamily ())) wTraceLog (wActOf ()) secret⟩

/-- Non-vacuous rejection of `bodyLeakArith` on the concrete withdrawal witness family. -/
theorem p15_rejects_bodyLeak_on_concrete_withdrawal (D : Geometry M F G) (e : Fin orderF ≃ F)
    (secret : Bool) :
    ¬ RealWitnesses e wFamily (wLeakBody D e secret) wActOf := by
  intro hreal
  have hm : IsRealMasked e (statement (wFamily ())) (coeffWitness wTraceLog) (wActOf ())
      (bodyLeakArith e (statement (wFamily ())) wTraceLog (wActOf ()) secret) := (hreal ()).1
  exact bodyLeakProbe_fails_any e (statement (wFamily ())) (coeffWitness wTraceLog) wTraceLog (wActOf ()) secret hm

#print axioms p15_ordered_indep_geometry
#print axioms p15_relation_indep_geometry
#print axioms p15_wTraceLog_valid_any_geometry
#print axioms p15_realWitnesses_any_geometry
#print axioms p15_real_indep_geometry
#print axioms p15_campaignPrivacy_any_geometry
#print axioms p15_ownerPrivacy130_any_geometry
#print axioms p15_v2_domain_constants
#print axioms p15_withdrawal_nontrivial
#print axioms p15_validPayment_nonzero_mask_and_pole
#print axioms p15_two_distinct_witnesses_indistinguishable
#print axioms p15_coeffRelation_iff_relation
#print axioms p15_coeffWitness_invol
#print axioms p15_rowLayout_preserved
#print axioms p15_free_cells_match_rust
#print axioms p15_s2_row_matches_concrete
#print axioms p15_common_rows_width_27
#print axioms p15_four_cost_bounds
#print axioms p15_validPayment_rejects_constrained_perturbation
#print axioms p15_rejects_leak_on_concrete_withdrawal
#print axioms p15_rejects_bodyLeak_on_concrete_withdrawal

end V2.Referee.P15
