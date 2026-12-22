import FieldValues
import Priv3.Priv.P15.FreeDisjoint

noncomputable section
namespace V2.Coupling.R3.Witness
open Sound Sound.IOP Sound.RO Sound.RO.Exchange ZK3 ZK3.Honest
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire Wire.Joint ProverRefine2 ProverRefine3
open AspisV2Prover aspis_statement.pool_v1.f5w24_trace
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 80000

-- Refer to the checked private edge lemma without reducing the edge list.
open Lean in
run_cmd do
  let n := mkPrivateNameCore `Priv3.Priv.P15.FreeDisjoint `V2.ZK3.P15.pattern_congr
  let h ← getConstInfo n
  Lean.Elab.Command.liftCoreM do
    let nm := `V2.Coupling.R3.Witness.edge
    addDecl (.thmDecl ⟨⟨nm,h.levelParams,h.type⟩,mkConst n,[nm]⟩)

abbrev Rows := Fin 27 → Fin 1024 → M
def raw (tr : Trace24) : Rows := fun c r => absM31 (traceCell tr c.val r.val)
def logical (a : Rows) : IOP.Witness M := fun c i => a c (Payment.number i)
def inactive (i : Fin 1024) := Concrete.inactive (Payment.swapDigits i).val

-- Same rows as Prover7.clean in Noise7.lean.
def clean (a : Rows) : Rows := fun c r =>
  let b := fun i : Fin 1024 => if isFreeCell i.val c.val then 0 else a c i
  if r.val < 1023 then b r else
    -(∑ i : Fin 1023, if inactive i.castSucc then b i.castSucc else 0)

variable (D : Geometry M F G) (a : Rows) (s : Payment.Statement)

theorem orderedCell (r c : ℕ) (hr : r < 1024) (hc : c < 27) :
    Payment.cell (Payment.ordered D (logical a)) r c = D.b (a ⟨c,hc⟩ ⟨r,hr⟩) := by
  simp only [Payment.cell,Payment.ordered,logical,Equiv.symm_apply_apply,Equiv.apply_symm_apply,
    Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hc]

theorem constrained (r c : ℕ) (hr : r < 1023) (hc : c < 27)
    (h : c < 27 - Concrete.width (r / 16) (r % 16)) :
    Payment.cell (Payment.ordered D (logical (clean a))) r c =
    Payment.cell (Payment.ordered D (logical a)) r c := by
  rw [orderedCell _ _ _ _ (by omega) hc,orderedCell _ _ _ _ (by omega) hc]
  simp only [clean,hr,ite_true,isFreeCell,not_le.mpr h,and_false,decide_false,
    Bool.false_eq_true,ite_false]

attribute [local irreducible] Payment.Pin3.pattern Payment.Pin3.edge Payment.Pin3.lanes
  Payment.Pin3.enabled Payment.Pin3.edges Payment.ordered

private theorem copies (b d : Payment.BaseTrace)
    (h : ∀ r c, r < 1023 → c < 27 → c < 27 - Concrete.width (r / 16) (r % 16) →
      Payment.cell b r c = Payment.cell d r c) :
    Payment.Pin3.allZero s b = Payment.Pin3.allZero s d := by
  funext j
  unfold Payment.Pin3.allZero
  have eq : (∀ i ∈ (Payment.Pin3.links s b).enabled,
      (Payment.Pin3.links s b).src i = (Payment.Pin3.links s b).dst i) =
      (∀ i ∈ (Payment.Pin3.links s d).enabled,
      (Payment.Pin3.links s d).src i = (Payment.Pin3.links s d).dst i) := by
    apply propext
    refine forall_congr' fun i => ?_
    exact imp_congr_right fun _ => iff_of_eq (congrArg₂ Eq
      (edge b d h i Payment.Edge.src (.inl rfl)) (edge b d h i Payment.Edge.dst (.inr rfl)))
  exact if_congr (Iff.of_eq eq) rfl rfl

theorem validity :
    IOP.Valid (Payment.Pin3.relation s D) (logical (clean a)) ↔
    IOP.Valid (Payment.Pin3.relation s D) (logical a) := by
  have l := funext fun i => funext (P15.lanes_congr s _ _ (constrained D a) i)
  have c := copies s _ _ (constrained D a)
  simp only [IOP.Valid,Payment.Pin3.relation,l,c]

theorem normalised : normal (Attempted.coeffWitness (logical (clean a))) := by
  unfold normal
  funext c
  simp only [Concrete.observe,LinearMap.pi_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,smul_eq_mul,
    Pi.zero_apply,ite_mul,one_mul,zero_mul]
  let σ := Equiv.ofBijective Payment.swapDigits Payment.involution.bijective
  rw [← Equiv.sum_comp σ]
  have cell (j : Fin 1024) :
      Attempted.coeffWitness (logical (clean a)) c (Payment.number.symm (σ j)) = clean a c j := by
    simp only [Attempted.coeffWitness,IOP.unpermute,logical,P15.perm_number_symm,
      Equiv.apply_symm_apply]
    exact congrArg _ (Payment.involution j)
  simp only [cell]
  change (∑ r : Fin 1024, if inactive r then clean a c r else 0) = 0
  rw [Fin.sum_univ_castSucc]
  have last : inactive (Fin.last 1023) = true := by decide
  simp only [clean,last,Fin.val_last,Fin.val_castSucc,Fin.isLt,lt_self_iff_false,
    ite_true,ite_false,add_neg_cancel]

variable (e : Fin orderF ≃ F) (x : PublicPayment)
def admissible (u : InputPair) :=
  Trace24WF u.trace ∧ IOP.Valid (Payment.Pin3.relation (statement x).statement D) (logical (raw u.trace))

def construct (u : InputPair) (h : admissible D x u) : Online.Witness (statement x) :=
  let v := logical (clean (raw u.trace))
  let t := Attempted.coeffWitness v
  ⟨D,⟨v,(validity D _ _).mpr h.2⟩,
    fun _ _ _ _ => ⟨0,0,0,((0,0),(0,0)),0,0,0⟩,
    realArith e (statement x) t (Helper3.rustActOf (statement x).statement t)⟩

theorem correspondence (u : InputPair) (h : admissible D x u) (c : Fin 27) (r : Fin 1024) :
    Attempted.coeffWitness (construct D e x u h).2.1.1 c (Payment.rowOrder r) =
      clean (raw u.trace) c r := by
  change logical (clean (raw u.trace)) c (Payment.perm (Payment.perm (Payment.number.symm r))) = _
  rw [P15.perm_number_symm,P15.perm_number_symm,Payment.involution,logical,Equiv.apply_symm_apply]

theorem masked {I : Type} (family : I → PublicPayment) (input : I → InputPair)
    (h : ∀ i, admissible D (family i) (input i)) :
    Masked e family (fun i => construct D e _ _ (h i)) := by
  intro i
  simp only [construct,IsRealMasked,normalised,and_self]

#print axioms validity
#print axioms normalised
#print axioms correspondence
#print axioms V2.Coupling.R3.Witness.masked
end V2.Coupling.R3.Witness
