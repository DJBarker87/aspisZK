import F2FacChallenge

/-! Connect the compiled witness oracle to the challenge precomputation.
The same auxiliary input must satisfy the independent-key law separately. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AspisE2E.F2Fac
open PTOP PTOP.R2L PTOP.Satisfier PTOP.AspisPrivacyCertificate50P
open ManySpend ManySpend.Multi ManySpend.RrFix
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PVSim.Causal HonestCall HonestCall.Rev2
open AspisE2E.WitnessHardnessN1 AspisE2E.IdealKeyRecovery AspisE2E.F2WitnessIdeal
open AspisE2E.F2Reduction AspisR1.SpendRelation
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

variable {Aux J : Type}
structure Builder (Aux J : Type) where
  salts : Aux → List Key
  build : Aux → Key → List Key → KQ Plan
  adv : Aux → Inter Query AspisRR.Public J
  ext : J × List AspisRR.Public → KQ (List (AspisRR.Public × Wspend))

def Builder.rd (b : Builder Aux J) : RedData Aux Query Table J where
  salts := b.salts
  pre := fun a pk nf => (b.build a pk nf).map (fun p => p.render nf)
  ans := fun _ => answer
  adv := b.adv
  ext := b.ext

/-- Rendering adds no derivation queries. The builder still pays for every query. -/
theorem pre_queries (b : Builder Aux J) (a : Aux) (pk : Key) (nf : List Key)
    (F : Key × Option Key → Key) :
    qs F (b.rd.pre a pk nf) = qs F (b.build a pk nf) := qs_map _ _ _

variable (sched : List CompiledPayment) (hne : 0 < sched.length)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {eps : ℚ}
variable (side : ScheduleSide (compiledRows sched) (fixedFallback _ hne) (fixedEntry _ hne) mu nu eps)
  (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
  (charges : ManySpend.Request → CallCharges) (serialize : Serializer8)
  (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
local notation "O" => actual sched hne side initial simInitial cost charges serialize exposed

/-- Both directions for this choice of answer procedure, including rejected queries. -/
theorem fac_iff (b : Builder Aux J) (a : Aux) (nk : Key) :
    O = b.rd.ans a (b.rd.table a nk) ↔ routed sched hne = b.rd.table a nk := by
  rw [actual_eq]
  exact answer_injective.eq_iff

/-- Sufficient condition for hFac on a draw. The build hypothesis concerns
erased typed data. It is stronger than matching the public bytes alone. -/
theorem fac_of_mask (b : Builder Aux J) (a : Aux) (nk : Key)
    (idx : Fin sched.length → Option Nat)
    (hm : ∀ i, Matches (b.salts a) nk (typed sched[i]) (idx i))
    (hb : run realKDF (b.build a (R0P.ownerKey nk)
      ((b.salts a).map (R0P.nullifierHash nk))) = mask sched hne idx) :
    O = b.rd.ans a (b.rd.table a nk) := by
  apply (fac_iff sched hne side initial simInitial cost charges serialize exposed b a nk).mpr
  unfold RedData.table
  simp only [Builder.rd, run_map, hb]
  exact (render_mask sched hne idx _ nk hm).symm

/-- The oracle hands out a real row on each matching query, even on a repeat. -/
theorem row_hit (n : Nat) :
    O ((), ⟨n, routed sched hne n⟩) = some (routed sched hne n) := by
  rw [actual_eq]
  simp [answer]

#print axioms pre_queries
#print axioms fac_iff
#print axioms fac_of_mask
#print axioms row_hit
end AspisE2E.F2Fac
