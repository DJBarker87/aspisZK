import iff.TopIff
import compose.Batch

open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

namespace V2.Compose
open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe f5w24_one_tx f5w24_verify
open aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Fwd8
open V2.Cost2 V2.Campaign V2.Refine.Iff V2.Refine.Rev

/-- The recorded-handler conclusion of TopIff, on the native PIN-5 grammar. -/
def VerifierRefinesModel5 : Prop :=
  ∀ {Q : ℕ} {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {pay : Payment.Public} {env : Envelope}
    {b : Slice U8} {s : SolanaDigest} {z : Exchange.Trace},
    VerifierAllocations → CommonCaller pub o pay env → CleanTrace Q z →
    (verify_unobserved_with_slices (pureDispatch (recordedHandler z)) pub o b s = Result.ok (.Ok ()) ↔
      ModelAccepted pay env Q z (bytes b.val))

theorem verifier_checked : VerifierRefinesModel5 :=
  @V2.Refine.Iff.verify_iff_model_recorded_pure

#print axioms verifier_checked

local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry
local notation "m" => Record.excluded

theorem hygiene {Q : ℕ} {u : User} {z : Exchange.Trace}
    (ok : Pin3.covered u Q z) : CleanTrace Q z := by
  obtain ⟨_,⟨v⟩,h⟩ := ok
  have c := RO.unmarked h
  exact ⟨lift_consistent v,
    ⟨lift_length v, fun hx => freshAt_of_lookup (lift_length v) (lift_consistent v) hx,
      clean_lift_separate v c, clean_lift_earlier v c⟩,
    uncontested_of_consistent (lift_length v) (lift_consistent v),
    clean_lift_leaf_injective v c⟩


private abbrev Pack (e : Fin orderF ≃ F) := Packing (v2 e) (Game v2Geometry m)

set_option maxHeartbeats 65000 in
theorem comp_eq :
    (⟨v2EquivF_comp, v2Packing_comp⟩ : Sigma Pack) = ⟨v2EquivFDec,v2PackingDec⟩ := by
  let K := fun e : Fin orderF ≃ F => Packing (v2 e) (Game v2Geometry Record.excluded)
  have he : v2EquivF_comp = v2EquivFDec := Equiv.ext Referee.v2EquivF_comp_eq_v2EquivFDec
  have hp : HEq v2Packing_comp v2PackingDec := by
    have aux : ∀ (e f : Fin orderF ≃ F) (p : K e) (q : K f), e = f →
        (∀ i, HEq (p i) (q i)) → HEq p q := by
      rintro e _ p q rfl h
      exact heq_of_eq (funext fun i => eq_of_heq (h i))
    refine aux _ _ _ _ he ?_
    intro i
    have hh := Referee.v2Packing_comp_eq_v2PackingDec i
    cases i <;> apply heq_of_eq <;> apply Equiv.ext <;> exact congrFun hh
  have eq : (⟨v2EquivF_comp, v2Packing_comp⟩ : Sigma K) = ⟨v2EquivFDec, v2PackingDec⟩ :=
    Sigma.ext he hp
  exact eq

private theorem affineEquiv_eq_affineBatchEquiv :
    OnlineProof.affineEquiv = GeomDec.affineBatchEquiv := by
  apply Equiv.ext; intro f; funext j
  rw [OnlineProof.affineEquiv_apply]
  change _ = decicBasis.symm ![f ⟨2 * j.val, by omega⟩, f ⟨2 * j.val + 1, by omega⟩]
  unfold decicBasis
  rw [basis_value, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_comm (algebraMap F G _)]

private def v2PackingGen (e : Fin orderF ≃ F) : Packing (v2 e) (Game v2Geometry m)
  | .copy => OnlineProof.copyEquiv
  | .theta => OnlineProof.fin1Equiv F
  | .equality => Equiv.refl (Fin 10 → F)
  | .mu => OnlineProof.fin1Equiv F
  | .eta => OnlineProof.fin1Equiv F
  | .masked => Equiv.refl (Fin 10 → F)
  | .ood => OnlineProof.oodEquiv
  | .affineBatch => OnlineProof.affineEquiv
  | .kappa => OnlineProof.fin1Equiv F
  | .fold₀ => OnlineProof.decicPair
  | .fold₁ => OnlineProof.decicPair
  | .queries => OnlineProof.fin1Equiv Sample
  | .residual => OnlineProof.fin1Equiv F
  | .finalBatch => OnlineProof.fin1Equiv F
  | .finalRounds => Equiv.refl (Fin 6 → F)

private theorem pack_dec : v2PackingGen v2EquivFDec = v2PackingDec := by
  funext i
  cases i with
  | copy => exact Equiv.ext fun _ => rfl
  | theta => exact Equiv.ext fun _ => rfl
  | equality => rfl
  | mu => exact Equiv.ext fun _ => rfl
  | eta => exact Equiv.ext fun _ => rfl
  | masked => rfl
  | ood => exact Equiv.ext fun _ => rfl
  | affineBatch => exact affineEquiv_eq_affineBatchEquiv
  | kappa => exact Equiv.ext fun _ => rfl
  | fold₀ => exact decicPair_eq_foldEquiv
  | fold₁ => exact decicPair_eq_foldEquiv
  | queries => exact Equiv.ext fun _ => rfl
  | residual => exact Equiv.ext fun _ => rfl
  | finalBatch => exact Equiv.ext fun _ => rfl
  | finalRounds => rfl


theorem basis_eq : (⟨bF,pack₀⟩ : Sigma Pack) = ⟨v2EquivFDec,v2PackingDec⟩ := by
  have eq : pack₀ = v2PackingGen bF := by funext i; cases i <;> rfl
  rw [eq, ← pack_dec]
  exact congrArg (fun e => (⟨e, v2PackingGen e⟩ : Sigma Pack)) basisF_eq_v2EquivFDec

theorem pack_eq :
    (⟨v2EquivF_comp, v2Packing_comp⟩ : Sigma Pack) = ⟨bF, pack₀⟩ :=
  comp_eq.trans basis_eq.symm

theorem toBatch {pay : Payment.Public} {env : Envelope} {Q : ℕ}
    {z : Exchange.Trace} {x : Bytes} (valid : Payment.validate pay = some pay.toStatement)
    (acc : ModelAccepted pay env Q z x) :
    ∃ claims order stops, Pin3.B3.accepts Q z ⟨pay,env,x,claims,order,stops⟩ := by
  obtain ⟨l,log,success,leaves,claims,stops,hwire⟩ := acc
  let z' := z
  let r := Online.attempt bF v2Geometry pack₀ z' log success leaves
  let ord := OnlineV2.ordOf z' log (r.w .queries)
  have ⟨⟨hparse, hnodes, hcl0, hcl1, haccOrd⟩, _, _⟩ := hwire
  have hq : Partial.scan 64
      (Partial.unpack (probe bF z' (script log .queries 0).pos .queries (0 : Fin 1))) ∅ =
      some (r.w .queries : Sample).val :=
    (Online.execution bF v2Geometry pack₀ z' log success leaves).groups .queries (by decide) (by decide)
  obtain ⟨L, hscanL, hndL, hsetL⟩ :=
    partial_scan_implies_scanList 64 _ [] (r.w .queries : Sample).val List.nodup_nil hq
  have hlenL : L.length = 21 := by
    rw [← List.toFinset_card_of_nodup hndL, hsetL]
    exact sample_card (r.w .queries)
  have hps : partialScanOrdered 64
      (Partial.unpack (probe bF z' (script log .queries 0).pos .queries (0 : Fin 1))) [] = some L := by
    rw [← scanList_eq_partialScanOrdered]; exact hscanL
  have htuple : traceScanTuple bF z' (script log .queries 0).pos = some (fun i => (ord i).val) := by
    unfold traceScanTuple
    rw [hps]
    simp only [hlenL, ↓reduceDIte]
    congr 1; funext i
    exact (scanOrderOrDefault_eq_list _ (r.w .queries) L hscanL hsetL i).symm
  have hbase : Fwd8.Pin3.orderedScaledOnlineAccepted v2Geometry bF pack₀ v2ScaledLayout
      z' log success leaves pay env x claims stops (fun i => (ord i).val) :=
    ⟨hparse, htuple, hnodes, hcl0, hcl1,
      ⟨haccOrd.semantic, haccOrd.distinct, haccOrd.first, haccOrd.second, haccOrd.check, haccOrd.final⟩⟩

  refine ⟨claims,fun i => (ord i).val,stops,?_⟩
  let test := fun ef : Sigma Pack => Pin3.acceptedAt ef.1 v2Geometry ef.2 v2ScaledLayout
    pay env x claims (fun i => (ord i).val) stops Q z
  change test ⟨v2EquivF_comp,v2Packing_comp⟩
  rw [pack_eq]
  exact ⟨valid,l,log,success,leaves,hbase⟩

/-- Recovery runs on the proof bytes and their own complete recorded trace. -/
def Extracts (pay : Payment.Public) (env : Envelope) (Q : ℕ)
    (z : Exchange.Trace) (x : Bytes) (w : Witness M) : Prop :=
  ∃ claims order stops,
    let a : Offer := ⟨pay,env,x,claims,order,stops⟩
    Pin3.B3.accepts Q z a ∧
    (Pin3.runBatch z (fun _ : Fin 1 => a)).val 0 = some w ∧
    V2Model.D1AirRelation pay.toStatement v2Geometry w ∧ SpendHolds pay w

theorem recover {Q : ℕ} {u : User} {z : Exchange.Trace}
    {pay : Payment.Public} {env : Envelope} {x : Bytes}
    (ok : Pin3.covered u Q z) (valid : Payment.validate pay = some pay.toStatement)
    (acc : ModelAccepted pay env Q z x) : ∃ w, Extracts pay env Q z x w := by
  obtain ⟨c,o,s,h⟩ := toBatch valid acc
  have batch := Pin3.B3.recoverBatch ok (fun _ : Fin 1 => ⟨pay,env,x,c,o,s⟩) (fun _ => h)
  obtain ⟨w,r,a,b⟩ := (batch.1 0).2
  exact ⟨w,c,o,s,h,r,a,b⟩

#print axioms hygiene
#print axioms toBatch
#print axioms recover
end V2.Compose
