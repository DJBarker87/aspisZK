import Cost.Elim
import Cost2.Fibre

/-!
# Metered base-field matrix assembly with `fibreGeomM2` charged (`Cost2/Elim.lean`)

Fixes Finding 4 item 1 of `REFEREE-XCOST.md` (discarded `fibreGeomM` cost in `extractCoreM`)
and aligns `assembleM2` with `V2.Sound.Geom.v2Geometry.inv₀` via `circleInv4M2`:
1. `assembleRowM2` invokes `fibreGeomM2 tableA tableB u` inside `CostM` rather than calling
   `.val` externally, charging all `256` fibre geometry computations (`256 × 86 = 22,016` ops)
   and all stereographic rescalings (`256 × 27 × 4 = 27,648` `M`-muls).
2. `assembleM2_lift_eq_system` proves exact equality between `liftAug (D.e ∘ D.b) (assembleM2 ...).val`
   and `V2.Dense.system` under `RealizesGeometry2 D tableA tableB`.
3. Reuses `Cost.solveM` and `Cost.readWitnessM` directly for elimination and witness readout.
-/

namespace V2.Cost2

open V2.Sound V2.Sound.IOP V2.Eliminate V2.Dense V2.Cost V2.Cost.CostM
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/-- Assemble one row of the `256 × 364` base-field interpolation system at fibre `u`,
metering `fibreGeomM2` directly inside `CostM` (no discarded `.val` calls) and applying
`circleInv4M2` with the `(1 + t^2)^512` stereographic scaling factors. -/
def assembleRowM2 (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (baseWord : Circle → Fin 27 → M) (u : Line₁) : CostM (Eliminate.Row Mid Channel M) := do
  let geom ← fibreGeomM2 tableA tableB u
  let fs ← doublingFactors8M geom.lineNode
  let leftRow ← expand256M fs
  let rightCols ← tabM fun col : Fin 27 =>
    circleInv4M2 geom.invD01 geom.invD23 geom.circleSc (fun a : Lane => baseWord (u, a) col)
  CostM.pure (Sum.elim leftRow (fun ch : Channel => rightCols ch.1 ch.2))

def assembleRowCost2 : OpCost :=
  fibreGeomCost2 + doublingFactors8Cost + expand256Cost + 27 • circleInv4Cost2

theorem assembleRowM2_cost (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (baseWord : Circle → Fin 27 → M) (u : Line₁) :
    (assembleRowM2 tableA tableB baseWord u).cost = assembleRowCost2 := by
  simp only [assembleRowM2, bind_cost, mk_pure_cost, OpCost.add_zero, fibreGeomM2_cost,
    doublingFactors8M_cost, expand256M_cost, tabM_cost, circleInv4M2_cost, sumFin_const]
  ext <;> simp [assembleRowCost2, fibreGeomCost2, doublingFactors8Cost, expand256Cost,
    circleInv4Cost2]

/-- Assemble the complete `256 × 364` base-field system over `M` for `256`
selected fibres `idx : Mid → Line₁`, with every `fibreGeomM2` call metered. -/
def assembleM2 (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (baseWord : Circle → Fin 27 → M) (idx : Mid → Line₁) : CostM (Aug M) :=
  gridM fun r : Mid => do
    let u ← readAt idx r
    assembleRowM2 tableA tableB baseWord u

def assembleCost2 : OpCost := 256 • (OpCost.ofRead 1 + assembleRowCost2)

theorem assembleM2_cost (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (baseWord : Circle → Fin 27 → M) (idx : Mid → Line₁) :
    (assembleM2 tableA tableB baseWord idx).cost ≤ assembleCost2 := by
  exact gridM_cost_le_const _ fun r => by
    simp only [bind_cost, readAt, assembleRowM2_cost]
    exact OpCost.le_refl _

theorem assembleCost2_exact :
    assembleCost2 = ⟨66048, 134144, 1536, 0, 124416, 0⟩ ∧
    assembleCost2.fieldOps = 201728 ∧
    assembleCost2.total = 326144 :=
  ⟨rfl, rfl, rfl⟩

/-- Exact correspondence between `assembleM2` over `M` lifted along `D.e ∘ D.b` and
`V2.Dense.system` under `RealizesGeometry2`. -/
theorem assembleM2_lift_eq_system {D : Geometry M F G} {tableA tableB}
    (hG : RealizesGeometry2 D tableA tableB) {T : Messages M F G}
    {w : Coins D Record.excluded} {inp : ConcreteInput}
    (hI : MatchesInput D T w inp) {perm : IOP.Row ≃ IOP.Row} {R : Relation M F}
    {d : V2.Dense.Data M G} (hA : V2.Dense.Agreement D Record.excluded T w perm R d)
    (idx : Mid → Line₁) :
    liftAug (D.e.comp D.b) (assembleM2 tableA tableB inp.baseWord idx).val =
    V2.Dense.system d idx := by
  funext r j
  simp only [liftAug, assembleM2, gridM_val, bind_val, readAt, assembleRowM2, mk_pure_val, tabM_val,
    V2.Dense.system, RingHom.comp_apply, hG.b_eq, hG.e_eq]
  cases j with
  | inl c =>
    simp only [Sum.elim_inl]
    rw [hA.left, hG.linePoly_eq]
  | inr ch =>
    simp only [Sum.elim_inr, hA.right, observation, hG.b_eq, hG.e_eq]
    rw [← hG.inv0_base (idx r) (fun a => inp.baseWord (idx r, a) ch.1) ch.2]
    exact congrArg (fun f => D.inv₀ (idx r) f ch.2) (funext fun a => by rw [hI.base])

#print axioms assembleRowM2_cost
#print axioms assembleM2_cost
#print axioms assembleCost2_exact
#print axioms assembleM2_lift_eq_system
end V2.Cost2
