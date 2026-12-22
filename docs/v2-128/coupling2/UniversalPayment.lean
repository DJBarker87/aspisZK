import UniversalTerminal
import UniversalCheckpoint

noncomputable section
namespace V2.Coupling.Universal
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine3 ProverRefine4 ProverRefine5 Prover8.Term
open aspis_statement.pool_v1.f5w24_types
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

structure PublicFields (x : Wire.PublicPayment) (pub : PairForestTerminalStatement24) : Prop where
  fields : StatementMatch pub x.data.toStatement
  valid : PaymentPublic24Valid pub.payment
  transition : TransitionOK pub
  encoding : ∃ v, pub.encode_public_bytes = .ok (.Ok v) ∧
    ProverRefine2.bytes (alloc.vec.Vec.deref v).val = Exchange.Strict.Run.publicBytes x.data x.envelope
  fingerprints : x.fingerprints = pinnedFingerprints

def pair (pub : PairForestTerminalStatement24) (a : Prover7.Rows) : InputPair :=
  ⟨pub,Prover7.trace a⟩

variable {x : Wire.PublicPayment} {pub : PairForestTerminalStatement24}

theorem payment (f : PublicFields x pub) (a : Prover7.Rows) : Payment x (pair pub a) := by
  refine ⟨f.valid,?_,f.fingerprints,?_,f.fields.append_index.symm,Prover7.traceWF a⟩
  · intro v h
    obtain ⟨v',eq,b⟩ := f.encoding
    change pub.encode_public_bytes = _ at h
    rw [eq] at h
    have eqv := core.result.Result.Ok.inj (Result.ok_injective h)
    subst v
    exact b.trans (Wire.statementBytes x).symm
  · have h := f.fields.payment_variant
    simp only [pair]
    cases hp : pub.payment <;> rw [hp] at h <;> simp only [rustVariantOf,h.1] <;> rfl

def representative (a : Prover7.Rows) := Prover7.witness (Prover7.clean a)
def logical (a : Prover7.Rows) := Wire.Attempted.coeffWitness (representative a)

theorem correspondence (a : Prover7.Rows) :
    Wire.Attempted.coeffWitness (logical a) = representative a :=
  Wire.Attempted.unpermute_perm_invol _

theorem inactive (a : Prover7.Rows) : normal (representative a) := by
  unfold normal
  funext c
  simp only [ZK3.Concrete.observe,LinearMap.pi_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,smul_eq_mul,
    Pi.zero_apply,ite_mul,one_mul,zero_mul]
  let σ := Equiv.ofBijective IOP.Payment.swapDigits IOP.Payment.involution.bijective
  rw [← Equiv.sum_comp σ]
  refine Eq.trans ?_ (Prover7.clean_balance a c)
  apply Finset.sum_congr rfl
  intro r _
  have eq : IOP.Payment.rowOrder r = IOP.Payment.number.symm (σ r) := by
    apply IOP.Payment.number.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    rw [IOP.Payment.rowNumber]
    rfl
  rw [← eq,representative,Prover7.witness,Equiv.symm_apply_apply]
  rfl

variable (e : Fin orderF ≃ F) (a : Prover7.Rows)

def canonical (w : Online.Witness (Wire.statement x)) : Online.Witness (Wire.statement x) :=
  let t := Wire.Attempted.coeffWitness w.2.1.1
  ⟨w.1,w.2.1,w.2.2.1,realArith e (Wire.statement x) t
    (Helper3.rustActOf (Wire.statement x).statement t)⟩

theorem arithmetic (w : Online.Witness (Wire.statement x)) (eq : w.2.1.1 = logical a) :
    let t := Wire.Attempted.coeffWitness w.2.1.1
    IsRealMasked e (Wire.statement x) t (Helper3.rustActOf (Wire.statement x).statement t)
      (canonical e w).2.2.2 := by
  refine ⟨?_,rfl⟩
  rw [eq,correspondence]
  exact inactive a

#print axioms payment
#print axioms correspondence
#print axioms inactive
#print axioms arithmetic
end V2.Coupling.Universal
