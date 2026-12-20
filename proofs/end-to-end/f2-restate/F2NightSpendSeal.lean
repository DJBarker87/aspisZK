import F2NightSealCommit

/-! The challenge-driven field program followed by the Poseidon2 prefix of
wallet sealing. The two phases retain their original query order. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open R0P AspisR1 AspisR1.SpendRelation
open AspisR1.PublicByteCodec (Bytes)
open AspisE2E.IdealKeyRecovery AspisE2E.ExtractorCost AspisE2E.F2CountExt
open AspisE2E.F2WitnessIdeal (run_bind qs_bind)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisV8R15.ExactTowerBase (M31Exact)

def sealFields {R C : Type} (okR okC : Bool) (finishR : SealContext → Option R)
    (finishC : SealContext → Option C) (pool domain : Bytes) (idx : Nat)
    (a : FieldInputs) (f : HonestFields) : PermQ M31Exact (Option (Option R × C)) :=
  runSealCommitments okR okC finishR finishC pool domain idx
    (sealOpeningBytes a.asset a.change, f.change)
    (a.recipient.map (sealOpeningBytes a.asset)) f.recipient

def buildWithSeal {R C : Type} (okR okC : Bool) (finishR : SealContext → Option R)
    (finishC : SealContext → Option C) (pool domain : Bytes) (idx : Nat)
    (pk nf : Key) (a : FieldInputs) : PermQ M31Exact (Option (Option R × C)) :=
  (buildFields pk nf a).bind (sealFields okR okC finishR finishC pool domain idx a)

theorem buildWithSeal_count_le {R C : Type} (F : PState → PState) (okR okC : Bool)
    (finishR : SealContext → Option R) (finishC : SealContext → Option C)
    (pool domain : Bytes) (idx : Nat) (pk nf : Key) (a : FieldInputs) :
    (qs F (buildWithSeal okR okC finishR finishC pool domain idx pk nf a)).length ≤
      (if a.recipient.isSome then 39 else 33) := by
  rw [buildWithSeal, qs_bind, List.length_append, buildFields_count]
  have h := seal_commitments_count_le F okR okC finishR finishC pool domain idx
    (sealOpeningBytes a.asset a.change, (run F (buildFields pk nf a)).change)
    (a.recipient.map (sealOpeningBytes a.asset)) (run F (buildFields pk nf a)).recipient
  simp only [Option.isSome_map] at h
  change _ + (qs F (runSealCommitments okR okC finishR finishC pool domain idx
    (sealOpeningBytes a.asset a.change, (run F (buildFields pk nf a)).change)
    (a.recipient.map (sealOpeningBytes a.asset)) (run F (buildFields pk nf a)).recipient)).length ≤ _
  split <;> simp_all <;> omega

theorem buildWithSeal_spend {R C : Type} (okR okC : Bool) (finishR : SealContext → Option R)
    (finishC : SealContext → Option C) (pub : Public M31Exact) (w : Wspend) (h : Rspend pub w) :
    let F := poseidonPermutation
    let a := fromSpend pub w
    let fields := buildFields (ownerKey w.sk) (nullifierHash w.sk w.salt) a
    let whole := buildWithSeal okR okC finishR finishC pub.pool pub.deploymentDomain pub.nextPairIndex
      (ownerKey w.sk) (nullifierHash w.sk w.salt) a
    let suffix := sealFields okR okC finishR finishC pub.pool pub.deploymentDomain pub.nextPairIndex
      a ⟨pub.nullifier, pub.anchor, pub.change, pub.recipient⟩
    (run F whole, qs F whole) = (run F suffix, qs F fields ++ qs F suffix) := by
  dsimp only
  rw [buildWithSeal, run_bind, qs_bind, buildFields_spend pub w h]

private theorem val_of_bounded (v : Fin (2^30)) :
    (v.val : M31Exact).val = v.val := by
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (show v.val < 2147483647 from v.isLt.trans (by decide))

private theorem output_run (asset : M31Exact) (o : OutputOpening) :
    run poseidonPermutation (outputCommitment asset o) =
      noteCommitment o.owner o.value asset o.salt :=
  (congrArg Prod.fst (eval_noteCommitment poseidonPermutation o.owner o.value asset o.salt)).trans
    (noteCommitmentP_fst o.owner o.value asset o.salt)

private theorem output_len (F : PState → PState) (asset : M31Exact) (o : OutputOpening) :
    (qs F (outputCommitment asset o)).length = 3 :=
  (congrArg Prod.snd (eval_noteCommitment F o.owner o.value asset o.salt)).trans
    (noteCommitmentP_snd F o.owner o.value asset o.salt)

theorem spend_change_opening (pub : Public M31Exact) (w : Wspend) (h : Rspend pub w) :
    let a := fromSpend pub w
    a.change.value.val < 2^30 ∧ run poseidonPermutation (outputCommitment a.asset a.change) = pub.change := by
  refine ⟨?_, ?_⟩
  · change ((w.changeValue.val : M31Exact).val) < 2^30
    rw [val_of_bounded]
    exact w.changeValue.isLt
  · rw [output_run]
    exact h.2.2.2.1.symm

theorem spend_recipient_opening (pub : Public M31Exact) (w : Wspend) (h : Rspend pub w)
    (hv : pub.variant = .privateTransfer) :
    let a := fromSpend pub w
    let r : OutputOpening := ⟨w.recipientOwner, (w.outputValue.val : M31Exact), w.recipientSalt⟩
    a.recipient = some r ∧ r.value.val < 2^30 ∧
      pub.recipient = some (run poseidonPermutation (outputCommitment a.asset r)) := by
  refine ⟨by simp [fromSpend, hv], ?_, ?_⟩
  · change ((w.outputValue.val : M31Exact).val) < 2^30
    rw [val_of_bounded]
    exact w.outputValue.isLt
  · rw [output_run]
    have hout := h.2.2.2.2.1
    rw [variantOutput, hv] at hout
    exact hout

theorem withdrawal_spend_trace {R C : Type} (finishR : SealContext → Option R)
    (finishC : SealContext → Option C) (pub : Public M31Exact) (w : Wspend) (h : Rspend pub w)
    (hv : pub.variant = .withdrawal) (hp : pub.pool ≠ List.replicate 32 0)
    (hd : pub.deploymentDomain ≠ List.replicate 32 0) (hi : pub.nextPairIndex < 524288)
    (hc : pub.change 7 ≠ 0) :
    let F := poseidonPermutation
    let a := fromSpend pub w
    let fields := buildFields (ownerKey w.sk) (nullifierHash w.sk w.salt) a
    let whole := buildWithSeal false true finishR finishC pub.pool pub.deploymentDomain
      pub.nextPairIndex (ownerKey w.sk) (nullifierHash w.sk w.salt) a
    let c := contextImageFields pub.pool pub.deploymentDomain (2 * pub.nextPairIndex) pub.change
    run F whole = (finishC c).map (fun out => ((none : Option R), out)) ∧
      qs F whole = qs F fields ++ qs F (outputCommitment a.asset a.change) ∧
      (qs F whole).length = 33 := by
  dsimp only
  have ha : (fromSpend pub w).recipient = none := by simp [fromSpend, hv]
  have hs := h.1
  simp only [PublicOptionShape.canonical, hv] at hs
  have hr : pub.recipient = none := Option.isNone_iff_eq_none.mp hs.1
  obtain ⟨hval, hcm⟩ := spend_change_opening pub w h
  have ht := withdrawal_commitment_trace poseidonPermutation finishR finishC pub.pool
    pub.deploymentDomain pub.nextPairIndex (fromSpend pub w).asset (fromSpend pub w).change
    hp hd hi hval (by rw [hcm]; exact hc)
  dsimp only at ht
  rw [hcm] at ht
  have hj := buildWithSeal_spend false true finishR finishC pub w h
  simp only [sealFields, ha, Option.map_none, hr] at hj
  obtain ⟨hresult, htrace, hlen⟩ := ht
  obtain ⟨hjRun, hjQs⟩ := Prod.mk.inj hj
  refine ⟨hjRun.trans hresult, ?_, ?_⟩
  · rw [hjQs, htrace]
  · rw [hjQs, List.length_append, buildFields_count, hlen, ha] <;> rfl

theorem transfer_spend_trace {R C : Type} (finishR : SealContext → Option R)
    (finishC : SealContext → Option C) (pub : Public M31Exact) (w : Wspend) (h : Rspend pub w)
    (hv : pub.variant = .privateTransfer) (hp : pub.pool ≠ List.replicate 32 0)
    (hd : pub.deploymentDomain ≠ List.replicate 32 0) (hi : pub.nextPairIndex < 524288)
    (hc : pub.change 7 ≠ 0) (rm : Key) (hrm : pub.recipient = some rm) (hr : rm 7 ≠ 0) :
    let F := poseidonPermutation
    let a := fromSpend pub w
    let recipient : OutputOpening := ⟨w.recipientOwner, (w.outputValue.val : M31Exact), w.recipientSalt⟩
    let fields := buildFields (ownerKey w.sk) (nullifierHash w.sk w.salt) a
    let whole := buildWithSeal true true finishR finishC pub.pool pub.deploymentDomain
      pub.nextPairIndex (ownerKey w.sk) (nullifierHash w.sk w.salt) a
    let r := contextImageFields pub.pool pub.deploymentDomain (2 * pub.nextPairIndex) rm
    let c := contextImageFields pub.pool pub.deploymentDomain (2 * pub.nextPairIndex + 1) pub.change
    (run F whole, qs F whole, (qs F whole).length) = match finishR r with
    | none => (none, qs F fields ++ qs F (outputCommitment a.asset recipient), 36)
    | some out => ((finishC c).map (fun b => (some out, b)),
        qs F fields ++ (qs F (outputCommitment a.asset recipient) ++ qs F (outputCommitment a.asset a.change)), 39) := by
  dsimp only
  obtain ⟨hvalC, hcm⟩ := spend_change_opening pub w h
  obtain ⟨ha, hvalR, hrcm⟩ := spend_recipient_opening pub w h hv
  have heq := Option.some.inj (hrcm.symm.trans hrm)
  have ht := transfer_commitment_trace poseidonPermutation finishR finishC pub.pool
    pub.deploymentDomain pub.nextPairIndex (fromSpend pub w).asset
    ⟨w.recipientOwner, (w.outputValue.val : M31Exact), w.recipientSalt⟩ (fromSpend pub w).change
    hp hd hi hvalR hvalC (by rw [heq]; exact hr) (by rw [hcm]; exact hc)
  dsimp only at ht
  rw [heq, hcm] at ht
  have hj := buildWithSeal_spend true true finishR finishC pub w h
  simp only [sealFields, ha, Option.map_some, hrm] at hj
  obtain ⟨hjRun, hjQs⟩ := Prod.mk.inj hj
  rw [hjRun, hjQs]
  cases hs : finishR (contextImageFields pub.pool pub.deploymentDomain (2 * pub.nextPairIndex) rm) <;>
    rw [hs] at ht <;>
    obtain ⟨htRun, htQs⟩ := Prod.mk.inj ht <;>
    rw [htRun, htQs] <;>
    simp only [List.length_append, buildFields_count, ha, output_len, Option.isSome, ite_true]

#print axioms buildWithSeal_count_le
#print axioms buildWithSeal_spend
#print axioms spend_change_opening
#print axioms spend_recipient_opening
#print axioms withdrawal_spend_trace
#print axioms transfer_spend_trace

end AspisE2E.F2Night
