import F2NightSealContext

/-! Counted Poseidon2 prefix of v2 sealing. Entropy and post-comparison
encryption outcomes are inputs to this prefix model. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open R0P AspisR1
open AspisR1.PublicByteCodec (Bytes encodeDigest decodeDigest)
open AspisE2E.IdealKeyRecovery AspisE2E.ExtractorCost AspisE2E.F2CountExt
open AspisE2E.F2WitnessIdeal (run_bind run_map qs_bind qs_map)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisV8R15.ExactTowerBase (M31Exact)

structure SealOpeningBytes where
  owner : Bytes
  value : Nat
  asset : Nat
  salt : Bytes

/-- The arguments copied by the wallet's conversion to a PQ opening. -/
def sealOpeningBytes (asset : M31Exact) (opening : OutputOpening) : SealOpeningBytes :=
  ⟨encodeDigest opening.owner, opening.value.val, asset.val, encodeDigest opening.salt⟩

def recomputeCommitment (o : SealOpeningBytes) : PermQ M31Exact (Option Bytes) :=
  match decodeDigest o.owner, decodeDigest o.salt with
  | some owner, some salt =>
    if o.value < 2^30 ∧ o.asset < 2147483647 then
      (noteCommitmentQ owner (o.value : M31Exact) (o.asset : M31Exact) salt).map
        (some ∘ encodeDigest)
    else .ret none
  | _, _ => .ret none

private theorem output_count (F : PState → PState) (asset : M31Exact) (o : OutputOpening) :
    (qs F (outputCommitment asset o)).length = 3 :=
  (congrArg Prod.snd (eval_noteCommitment F o.owner o.value asset o.salt)).trans
    (noteCommitmentP_snd F o.owner o.value asset o.salt)

theorem recompute_canonical (asset : M31Exact) (o : OutputOpening)
    (hv : o.value.val < 2^30) :
    recomputeCommitment (sealOpeningBytes asset o) =
      (outputCommitment asset o).map (some ∘ encodeDigest) := by
  have ha : asset.val < 2147483647 := ZMod.val_lt asset
  simp only [recomputeCommitment, sealOpeningBytes, PublicByteCodec.decodeDigest_encode,
    hv, ha, and_self, ite_true, ZMod.natCast_zmod_val, outputCommitment]

theorem recompute_count_le (F : PState → PState) (o : SealOpeningBytes) :
    (qs F (recomputeCommitment o)).length ≤ 3 := by
  unfold recomputeCommitment
  split
  · rename_i owner salt _ _
    split
    · rw [qs_map]
      exact (output_count F (o.asset : M31Exact) ⟨owner, (o.value : M31Exact), salt⟩).le
    · simp [qs]
  · simp [qs]

/-- The post-comparison continuation accounts for the result of encryption.
Its operations and costs are outside this Poseidon2 prefix. -/
def sealCommitment {A : Type} (entropyOk : Bool) (finish : SealContext → Option A)
    (o : SealOpeningBytes) (c : SealContext) : PermQ M31Exact (Option A) :=
  if entropyOk then
    (recomputeCommitment o).map fun computed =>
      if computed = some c.commitment then finish c else none
  else .ret none

theorem seal_commitment_canonical {A : Type} (F : PState → PState)
    (finish : SealContext → Option A) (pool domain : Bytes) (leaf : Nat)
    (asset : M31Exact) (o : OutputOpening) (hv : o.value.val < 2^30) :
    let c := contextImageFields pool domain leaf (run F (outputCommitment asset o))
    let p := sealCommitment true finish (sealOpeningBytes asset o) c
    run F p = finish c ∧ qs F p = qs F (outputCommitment asset o) := by
  simp [sealCommitment, recompute_canonical asset o hv, run_map, qs_map, contextImageFields,
    Function.comp_def]

theorem seal_commitment_entropy_failure {A : Type} (F : PState → PState)
    (finish : SealContext → Option A) (o : SealOpeningBytes) (c : SealContext) :
    (run F (sealCommitment false finish o c), qs F (sealCommitment false finish o c)) =
      (none, []) := rfl

theorem seal_commitment_mismatch {A : Type} (F : PState → PState)
    (finish : SealContext → Option A) (c : SealContext) (asset : M31Exact) (o : OutputOpening)
    (hv : o.value.val < 2^30)
    (h : encodeDigest (run F (outputCommitment asset o)) ≠ c.commitment) :
    let p := sealCommitment true finish (sealOpeningBytes asset o) c
    run F p = none ∧ qs F p = qs F (outputCommitment asset o) ∧ (qs F p).length = 3 := by
  simp [sealCommitment, recompute_canonical asset o hv, run_map, qs_map, Function.comp_def,
    h, output_count]

theorem seal_commitment_count_le {A : Type} (F : PState → PState) (ok : Bool)
    (finish : SealContext → Option A) (o : SealOpeningBytes) (c : SealContext) :
    (qs F (sealCommitment ok finish o c)).length ≤ 3 := by
  cases ok
  · simp [sealCommitment, qs]
  · simpa only [sealCommitment, ite_true, qs_map] using recompute_count_le F o

private def countedChange {C : Type} (ok : Bool) (finish : SealContext → Option C)
    (pool domain : Bytes) (leaf : Nat) (o : SealOpeningBytes) (cm : Key) :
    PermQ M31Exact (Option C) :=
  match prepareSealContext pool domain leaf cm with
  | none => .ret none
  | some c => sealCommitment ok finish o c

/-- A rejected recipient cannot trigger change, even when the rejection
arrives after the recipient's Poseidon2 queries. -/
def runSealCommitments {R C : Type} (okR okC : Bool) (finishR : SealContext → Option R)
    (finishC : SealContext → Option C) (pool domain : Bytes) (idx : Nat)
    (change : SealOpeningBytes × Key) (recipientOpening : Option SealOpeningBytes)
    (recipientCommitment : Option Key) : PermQ M31Exact (Option (Option R × C)) :=
  if 1048576 ≤ idx ∨ recipientOpening.isSome ≠ recipientCommitment.isSome then .ret none
  else
    match recipientOpening, recipientCommitment with
    | none, none =>
      (countedChange okC finishC pool domain (2 * idx) change.1 change.2).map
        (Option.map fun c => (none, c))
    | some opening, some cm =>
      match prepareSealContext pool domain (2 * idx) cm with
      | none => .ret none
      | some c =>
        (sealCommitment okR finishR opening c).bind fun r =>
          match r with
          | none => .ret none
          | some out =>
            (countedChange okC finishC pool domain (2 * idx + 1) change.1 change.2).map
              (Option.map fun c => (some out, c))
    | _, _ => .ret none

private theorem countedChange_count_le {C : Type} (F : PState → PState) (ok : Bool)
    (finish : SealContext → Option C) (pool domain : Bytes) (leaf : Nat)
    (o : SealOpeningBytes) (cm : Key) :
    (qs F (countedChange ok finish pool domain leaf o cm)).length ≤ 3 := by
  unfold countedChange
  split
  · simp [qs]
  · apply seal_commitment_count_le

theorem seal_commitments_count_le {R C : Type} (F : PState → PState) (okR okC : Bool)
    (finishR : SealContext → Option R) (finishC : SealContext → Option C)
    (pool domain : Bytes) (idx : Nat) (change : SealOpeningBytes × Key)
    (opening : Option SealOpeningBytes) (cm : Option Key) :
    (qs F (runSealCommitments okR okC finishR finishC pool domain idx change opening cm)).length ≤
      3 + (if opening.isSome then 3 else 0) := by
  unfold runSealCommitments
  split
  · simp [qs]
  · split
    · rw [qs_map]
      exact countedChange_count_le F _ _ _ _ _ _ _
    · split
      · simp [qs]
      · rw [qs_bind, List.length_append]
        apply Nat.add_le_add (seal_commitment_count_le F _ _ _ _)
        split
        · simp [qs]
        · rw [qs_map]
          exact countedChange_count_le F _ _ _ _ _ _ _
    · simp [qs]

private theorem prepared (pool domain : Bytes) (leaf : Nat) (cm : Key)
    (hp : pool ≠ List.replicate 32 0) (hd : domain ≠ List.replicate 32 0)
    (hl : leaf < 1048576) (hc : cm 7 ≠ 0) :
    prepareSealContext pool domain leaf cm = some (contextImageFields pool domain leaf cm) := by
  simp only [prepareSealContext, hp, hd, Nat.not_le.mpr hl, hc, or_self, ite_false]

theorem withdrawal_commitment_trace {R C : Type} (F : PState → PState)
    (finishR : SealContext → Option R) (finishC : SealContext → Option C)
    (pool domain : Bytes) (idx : Nat) (asset : M31Exact) (change : OutputOpening)
    (hp : pool ≠ List.replicate 32 0) (hd : domain ≠ List.replicate 32 0)
    (hi : idx < 524288) (hv : change.value.val < 2^30)
    (hc : (run F (outputCommitment asset change)) 7 ≠ 0) :
    let cm := run F (outputCommitment asset change)
    let c := contextImageFields pool domain (2 * idx) cm
    let p := runSealCommitments false true finishR finishC pool domain idx
      (sealOpeningBytes asset change, cm) none none
    run F p = (finishC c).map (fun out => (none, out)) ∧
      qs F p = qs F (outputCommitment asset change) ∧ (qs F p).length = 3 := by
  dsimp only
  have hpair : ¬1048576 ≤ idx := by omega
  have hleaf : 2 * idx < 1048576 := by omega
  obtain ⟨hrun, hqs⟩ := seal_commitment_canonical F finishC pool domain (2 * idx) asset change hv
  simp only [runSealCommitments, hpair, Option.isSome, ne_eq, not_true_eq_false, or_self,
    ite_false, countedChange, prepared pool domain _ _ hp hd hleaf hc, run_map, qs_map]
  rw [hrun, hqs, output_count]
  exact ⟨rfl, rfl, rfl⟩

theorem transfer_commitment_trace {R C : Type} (F : PState → PState)
    (finishR : SealContext → Option R) (finishC : SealContext → Option C)
    (pool domain : Bytes) (idx : Nat) (asset : M31Exact) (recipient change : OutputOpening)
    (hp : pool ≠ List.replicate 32 0) (hd : domain ≠ List.replicate 32 0)
    (hi : idx < 524288) (hvR : recipient.value.val < 2^30) (hvC : change.value.val < 2^30)
    (hr : (run F (outputCommitment asset recipient)) 7 ≠ 0)
    (hc : (run F (outputCommitment asset change)) 7 ≠ 0) :
    let rm := run F (outputCommitment asset recipient)
    let cm := run F (outputCommitment asset change)
    let r := contextImageFields pool domain (2 * idx) rm
    let c := contextImageFields pool domain (2 * idx + 1) cm
    let p := runSealCommitments true true finishR finishC pool domain idx
      (sealOpeningBytes asset change, cm) (some (sealOpeningBytes asset recipient)) (some rm)
    (run F p, qs F p) = match finishR r with
      | none => (none, qs F (outputCommitment asset recipient))
      | some out => ((finishC c).map (fun a => (some out, a)),
          qs F (outputCommitment asset recipient) ++ qs F (outputCommitment asset change)) := by
  dsimp only
  have hpair : ¬1048576 ≤ idx := by omega
  have hfirst : 2 * idx < 1048576 := by omega
  have hsecond : 2 * idx + 1 < 1048576 := by omega
  obtain ⟨hrun, hqs⟩ := seal_commitment_canonical F finishR pool domain (2 * idx) asset recipient hvR
  obtain ⟨crun, cqs⟩ := seal_commitment_canonical F finishC pool domain (2 * idx + 1) asset change hvC
  simp only [runSealCommitments, hpair, Option.isSome, ne_eq, not_true_eq_false, or_self,
    ite_false, prepared pool domain _ _ hp hd hfirst hr, run_bind, qs_bind, hrun, hqs]
  split
  · simp [run, qs]
  · simp only [countedChange, prepared pool domain _ _ hp hd hsecond hc, run_map, qs_map, crun, cqs]

#print axioms recompute_canonical
#print axioms recompute_count_le
#print axioms seal_commitment_canonical
#print axioms seal_commitment_entropy_failure
#print axioms seal_commitment_mismatch
#print axioms seal_commitment_count_le
#print axioms seal_commitments_count_le
#print axioms withdrawal_commitment_trace
#print axioms transfer_commitment_trace

end AspisE2E.F2Night
