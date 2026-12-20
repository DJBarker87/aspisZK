import F2AverageSourceContext

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Average.Checked
open Aeneas Aeneas.Std ProverAspis PTOP.R2L
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisRefine AspisRefine.G37 AspisRefine.PublicWitnessW14
open AspisR1 SpendRelation
open F2Night F2Morning Live Provider
open ManySpend.Multi (CompiledPayment)
open AspisV8R15.ExactTowerBase (M31Exact)
open F2CountExt
open WitnessHardnessN1 (Key)
open R0P (poseidonPermutation nullifierHash)
attribute [local irreducible] R0P.poseidonPermutation buildTypedDelivery finishForestSnapshot
open Classical
open F2Fac (Words)

structure Fields where
  pool : ExactBytes 32
  domain : ExactBytes 32
  recipient : Option Words
  change : Words

def bytes (a : Array U8 32#usize) : ExactBytes 32 := ⟨a.val,a.property⟩

def fields : Source.Request → Fields
  | .transfer p _ => ⟨bytes p.pool,bytes p.deployment_domain,
      some p.recipient_commitment,p.change_commitment⟩
  | .withdraw p _ => ⟨bytes p.pool,bytes p.deployment_domain,none,p.change_commitment⟩

def encoded (cm : Words) : ExactBytes 32 :=
  ⟨Compile.encodeWords cm.val,by rw [Compile.encode_words_length, Array.property]; rfl⟩

def canonicalBytes (b : ExactBytes 32) : Prop :=
  (PublicByteCodec.decodeDigest (b.val.map AspisRefine.codecByte)).isSome

structure Opening where
  owner : ExactBytes 32
  value : U32
  asset : U32
  salt : ExactBytes 32

structure Job where
  q : Source.Input
  primitives : NoteSealPrimitives
  recipient : Option (Opening × ExactBytes 1216)
  change : Opening
  key : ExactBytes 32

inductive Refusal where
  | binding
  | commitment
  | value
  | opening

inductive Failure where
  | pair
  | shape
  | recipient (err : Refusal)
  | change (err : Refusal)
  | recipientSeal (err : SealFailure)
  | changeSeal (err : SealFailure)

/-- Context and opening conversion run before the corresponding fill. -/
def prepareNote (f : Fields) (leaf : Nat) (cm : Words) (o : Opening) :
    Except Refusal NoteSealInput :=
  if h : leaf < 1048576 then
    if f.pool.val = List.replicate 32 0#u8 ∨ f.domain.val = List.replicate 32 0#u8 ∨
        ¬ canonicalBytes (encoded cm) then .error .binding
    else if (cm[7]!).val = 0 then .error .commitment
    else if o.value.val ≥ 2^30 then .error .value
    else if ¬ canonicalBytes o.owner ∨ ¬ canonicalBytes o.salt ∨ o.asset.val ≥ 2147483647 then
      .error .opening
    else .ok ⟨o.owner,o.value,o.asset,o.salt,f.pool,f.domain,
      U64.ofNatCore leaf (by change leaf < 2^64; omega),encoded cm⟩
  else .error .binding

theorem prepared (f : Fields) (leaf : Nat) (cm : Words) (o : Opening) (x : NoteSealInput)
    (h : prepareNote f leaf cm o = .ok x) :
    leaf < 1048576 ∧ x.leaf.val = leaf ∧ x.pool = f.pool ∧ x.domain = f.domain ∧
      x.commitment = encoded cm ∧ x.openingOwner = o.owner ∧ x.openingValue = o.value ∧
      x.openingAsset = o.asset ∧ x.openingSalt = o.salt := by
  unfold prepareNote at h
  split at h <;> try contradiction
  rename_i hl
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨hl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem checked_mul (idx : Nat) (h : idx < 1048576) :
    2 * idx < 2^64 ∧ 2 * idx + 1 < 2^64 := by omega

#print axioms prepared
#print axioms checked_mul
end AspisE2E.F2Average.Checked
