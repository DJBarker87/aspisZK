import F2NightHonest
import R1PublicByteCodecLaws

/-! Context construction and sequencing for the v2 wallet sealing helper.
The callbacks start at opening validation after the context checks. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open R0P AspisR1 AspisR1.SpendRelation
open AspisR1.PublicByteCodec (Bytes encodeDigest decodeDigest)
open AspisE2E.IdealKeyRecovery AspisE2E.ExtractorCost AspisE2E.F2CountExt
open AspisE2E.F2WitnessIdeal (run_map qs_map)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisV8R15.ExactTowerBase (M31Exact)

structure SealContext where
  pool : Bytes
  domain : Bytes
  leaf : Nat
  commitment : Bytes

inductive SealCall where
  | recipient (context : SealContext)
  | change (context : SealContext)

def contextImageFields (pool domain : Bytes) (leaf : Nat) (cm : Key) : SealContext :=
  ⟨pool, domain, leaf, encodeDigest cm⟩

theorem context_commitment_roundtrip (pool domain : Bytes) (leaf : Nat) (cm : Key) :
    let c := contextImageFields pool domain leaf cm
    c.commitment.length = 32 ∧ decodeDigest c.commitment = some cm :=
  ⟨PublicByteCodec.encodeDigest_length cm, PublicByteCodec.decodeDigest_encode cm⟩

/-- The context constructor receives fixed-size identities from the Rust request.
The all-zero, leaf-index and top-limb checks precede opening validation. -/
def prepareSealContext (pool domain : Bytes) (leaf : Nat) (cm : Key) : Option SealContext :=
  if pool = List.replicate 32 0 ∨ domain = List.replicate 32 0 ∨
    1048576 ≤ leaf ∨ cm 7 = 0 then none
  else some (contextImageFields pool domain leaf cm)

private theorem prepareSealContext_valid (pool domain : Bytes) (leaf : Nat) (cm : Key)
    (hp : pool ≠ List.replicate 32 0) (hd : domain ≠ List.replicate 32 0)
    (hl : leaf < 1048576) (hc : cm 7 ≠ 0) :
    prepareSealContext pool domain leaf cm = some (contextImageFields pool domain leaf cm) := by
  rw [prepareSealContext, ite_eq_right]
  simp only [hp, hd, Nat.not_le.mpr hl, hc, or_self, not_false_eq_true]

private theorem prepareSealContext_full (pool domain : Bytes) (leaf : Nat) (cm : Key)
    (h : 1048576 ≤ leaf) : prepareSealContext pool domain leaf cm = none := by
  rw [prepareSealContext, ite_eq_left (Or.inr (Or.inr (Or.inl h)))]

private def sealChange {C : Type} (sealC : SealContext → Option C) (pool domain : Bytes)
    (idx : Nat) (cm : Key) : List SealCall × Option C :=
  match prepareSealContext pool domain idx cm with
  | none => ([], none)
  | some c => ([.change c], sealC c)

/-- Rejections after the first call retain that call in the trace. -/
def runSealOutputs {R C : Type} (sealR : SealContext → Option R) (sealC : SealContext → Option C)
    (pool domain : Bytes) (idx : Nat) (recipientPresent : Bool)
    (change : Key) (recipient : Option Key) : List SealCall × Option (Option R × C) :=
  if 1048576 ≤ idx ∨ recipientPresent ≠ recipient.isSome then ([], none)
  else
    let first := 2 * idx
    match recipient with
    | none =>
      let (cs, c) := sealChange sealC pool domain first change
      (cs, c.map fun out => (none, out))
    | some cm =>
      match prepareSealContext pool domain first cm with
      | none => ([], none)
      | some r =>
        match sealR r with
        | none => ([.recipient r], none)
        | some outR =>
          let (cs, c) := sealChange sealC pool domain (first + 1) change
          (.recipient r :: cs, c.map fun outC => (some outR, outC))

theorem seal_index_bounds (idx : Nat) (h : idx < 1048576) :
    2 * idx < 2^64 ∧ 2 * idx + 1 < 2^64 := by
  omega

theorem seal_leaf_bounds (idx : Nat) :
    (2 * idx < 1048576 ↔ idx < 524288) ∧
      (2 * idx + 1 < 1048576 ↔ idx < 524288) := by
  omega

theorem seal_presence_mismatch {R C : Type} (sealR : SealContext → Option R)
    (sealC : SealContext → Option C) (pool domain : Bytes) (idx : Nat) (present : Bool)
    (change : Key) (recipient : Option Key) (h : present ≠ recipient.isSome) :
    runSealOutputs sealR sealC pool domain idx present change recipient = ([], none) := by
  rw [runSealOutputs, ite_eq_left (Or.inr h)]

theorem seal_upper_half {R C : Type} (sealR : SealContext → Option R)
    (sealC : SealContext → Option C) (pool domain : Bytes) (idx : Nat)
    (h : 524288 ≤ idx) (present : Bool) (change : Key) (recipient : Option Key) :
    runSealOutputs sealR sealC pool domain idx present change recipient = ([], none) := by
  have hi : 1048576 ≤ 2 * idx := by omega
  unfold runSealOutputs
  split
  · rfl
  · cases recipient <;>
      simp [sealChange, prepareSealContext_full pool domain (2 * idx) _ hi]

theorem seal_withdrawal {R C : Type} (sealR : SealContext → Option R)
    (sealC : SealContext → Option C) (pool domain : Bytes) (idx : Nat) (cm : Key)
    (hp : pool ≠ List.replicate 32 0) (hd : domain ≠ List.replicate 32 0)
    (hi : idx < 524288) (hc : cm 7 ≠ 0) :
    let c := contextImageFields pool domain (2 * idx) cm
    runSealOutputs sealR sealC pool domain idx false cm none =
      ([.change c], (sealC c).map fun out => (none, out)) := by
  have hpair : ¬1048576 ≤ idx := by omega
  have hleaf : 2 * idx < 1048576 := by omega
  simp [runSealOutputs, sealChange, hpair, prepareSealContext_valid pool domain _ _ hp hd hleaf hc]

theorem seal_transfer {R C : Type} (sealR : SealContext → Option R)
    (sealC : SealContext → Option C) (pool domain : Bytes) (idx : Nat) (cm rm : Key)
    (hp : pool ≠ List.replicate 32 0) (hd : domain ≠ List.replicate 32 0)
    (hi : idx < 524288) (hc : cm 7 ≠ 0) (hr : rm 7 ≠ 0) :
    let r := contextImageFields pool domain (2 * idx) rm
    let c := contextImageFields pool domain (2 * idx + 1) cm
    runSealOutputs sealR sealC pool domain idx true cm (some rm) =
      match sealR r with
      | none => ([.recipient r], none)
      | some outR => ([.recipient r, .change c], (sealC c).map fun outC => (some outR, outC)) := by
  have hpair : ¬1048576 ≤ idx := by omega
  have hfirst : 2 * idx < 1048576 := by omega
  have hsecond : 2 * idx + 1 < 1048576 := by omega
  simp [runSealOutputs, sealChange, hpair, prepareSealContext_valid pool domain _ _ hp hd hfirst hr,
    prepareSealContext_valid pool domain _ _ hp hd hsecond hc]

theorem seal_transfer_zero_change_limb {R C : Type} (sealR : SealContext → Option R)
    (sealC : SealContext → Option C) (pool domain : Bytes) (idx : Nat) (cm rm : Key)
    (hp : pool ≠ List.replicate 32 0) (hd : domain ≠ List.replicate 32 0)
    (hi : idx < 524288) (hc : cm 7 = 0) (hr : rm 7 ≠ 0) :
    let r := contextImageFields pool domain (2 * idx) rm
    runSealOutputs sealR sealC pool domain idx true cm (some rm) = ([.recipient r], none) := by
  have hpair : ¬1048576 ≤ idx := by omega
  have hfirst : 2 * idx < 1048576 := by omega
  have hchange : prepareSealContext pool domain (2 * idx + 1) cm = none := by
    rw [prepareSealContext, ite_eq_left (Or.inr (Or.inr (Or.inr hc)))]
  simp [runSealOutputs, hpair, prepareSealContext_valid pool domain _ _ hp hd hfirst hr] <;>
    split <;> simp [sealChange, hchange]

theorem seal_transfer_last_pair :
    let pool : Bytes := List.replicate 32 1
    let domain : Bytes := List.replicate 32 2
    let cm : Key := fun _ => 1
    runSealOutputs (fun _ => some ()) (fun _ => some ()) pool domain 524287 true cm (some cm) =
      ([.recipient (contextImageFields pool domain 1048574 cm),
        .change (contextImageFields pool domain 1048575 cm)], some (some (), ())) := by
  dsimp only
  exact seal_transfer _ _ _ _ 524287 _ _ (by decide) (by decide)
    (by decide) (one_ne_zero) (one_ne_zero)

def buildWithSealContexts {R C : Type} (sealR : SealContext → Option R)
    (sealC : SealContext → Option C) (pool domain : Bytes) (idx : Nat)
    (present : Bool) (pk nf : Key) (inputs : FieldInputs) :
    PermQ M31Exact (List SealCall × Option (Option R × C)) :=
  (buildFields pk nf inputs).map fun f =>
    runSealOutputs sealR sealC pool domain idx present f.change f.recipient

theorem buildWithSealContexts_spend {R C : Type} (sealR : SealContext → Option R)
    (sealC : SealContext → Option C) (present : Bool)
    (pub : Public M31Exact) (w : Wspend) (h : Rspend pub w) :
    run poseidonPermutation (buildWithSealContexts sealR sealC pub.pool pub.deploymentDomain
      pub.nextPairIndex present (ownerKey w.sk) (nullifierHash w.sk w.salt) (fromSpend pub w)) =
      runSealOutputs sealR sealC pub.pool pub.deploymentDomain pub.nextPairIndex present
        pub.change pub.recipient := by
  rw [buildWithSealContexts, run_map, buildFields_spend pub w h]

/-- This count covers the explicit field program. The PQ callbacks have their own cost. -/
theorem buildWithSealContexts_field_count {R C : Type} (F : PState → PState)
    (sealR : SealContext → Option R) (sealC : SealContext → Option C)
    (pool domain : Bytes) (idx : Nat) (present : Bool) (pk nf : Key) (a : FieldInputs) :
    (qs F (buildWithSealContexts sealR sealC pool domain idx present pk nf a)).length =
      30 + (if a.recipient.isSome then 3 else 0) := by
  rw [buildWithSealContexts, qs_map, buildFields_count]

#print axioms context_commitment_roundtrip
#print axioms seal_index_bounds
#print axioms seal_leaf_bounds
#print axioms seal_presence_mismatch
#print axioms seal_upper_half
#print axioms seal_withdrawal
#print axioms seal_transfer
#print axioms seal_transfer_zero_change_limb
#print axioms seal_transfer_last_pair
#print axioms buildWithSealContexts_spend
#print axioms buildWithSealContexts_field_count

end AspisE2E.F2Night
