import AspisRRBlitzB2cW2Final

/-! Exact boundary of prefix decoding. The observed key contains no inventory;
that inventory must be determined by the eligible histories of the provider. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2cW3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR.BlitzB2c AspisRR.BlitzB2cW2 AspisRR.RealCaseR
open AspisR1 AspisR1.OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- Exactly the information available to the raw selector. -/
def prefixKey {O : Type} (v : View Bytes State O) (w : RootData) :
    List (Bytes × State) × Bytes :=
  (v.1.take (canonicalCut v w).cut, (canonicalCut v w).read.1)

/-- Changing the proposed inventory does not change the model execution,
its squeeze states, its first-squeeze cut, or any byte the selector receives. -/
theorem model_key_inventory_independent {O : Type}
    (D : LiteralByteProtocol.Decoder) (P : Prover) (K : Bytes → State)
    (v : View Bytes State O) (i j : Finset (Fin (2^18))) :
    prefixKey v (modelRootData D P K i) = prefixKey v (modelRootData D P K j) := rfl

/-- Even for a fixed accepted model verifier, two distinct inventories cannot
both decode from its identical prefix. This is an interface obstruction, not
a payment attack or a claim about a fully specified provider. -/
theorem model_only_decoder_impossible {O : Type}
    (D : LiteralByteProtocol.Decoder) (P : Prover) (K : Bytes → State)
    (v : View Bytes State O) (i j : Finset (Fin (2^18))) (different : i ≠ j) :
    ¬ ∃ raw, PrefixDecodeResidual raw v (modelRootData D P K i) ∧
      PrefixDecodeResidual raw v (modelRootData D P K j) := by
  rintro ⟨raw, hi, hj⟩
  have same := model_key_inventory_independent D P K v i j
  change raw (prefixKey v (modelRootData D P K i)).1
    (prefixKey v (modelRootData D P K i)).2 = some (modelRootData D P K i).req at hi
  change raw (prefixKey v (modelRootData D P K j)).1
    (prefixKey v (modelRootData D P K j)).2 = some (modelRootData D P K j).req at hj
  rw [same] at hi
  exact different (congrArg Req.inv (Option.some.inj (hi.symm.trans hj)))

/-- Exact necessary and sufficient condition for a family of candidate requests
to be decodable. This is a diagnostic characterization, not a discharged
provider premise and not a replacement assumption in hRt. -/
def PrefixFunctional {R : Type} (eligible : R → Prop)
    (key : R → List (Bytes × State) × Bytes) (request : R → Req) : Prop :=
  ∀ r s, eligible r → eligible s → key r = key s → request r = request s

def familyDecoder {R : Type} (eligible : R → Prop)
    (key : R → List (Bytes × State) × Bytes) (request : R → Req)
    (log : List (Bytes × State)) (a : Bytes) : Option Req :=
  if h : ∃ r, eligible r ∧ key r = (log,a) then some (request h.choose) else none

theorem prefix_decoder_iff {R : Type} (eligible : R → Prop)
    (key : R → List (Bytes × State) × Bytes) (request : R → Req) :
    (∃ raw : List (Bytes × State) → Bytes → Option Req,
      ∀ r, eligible r → raw (key r).1 (key r).2 = some (request r)) ↔
      PrefixFunctional eligible key request := by
  constructor
  · rintro ⟨raw, decodes⟩ r s hr hs same
    have a := decodes r hr
    have b := decodes s hs
    rw [same] at a
    exact Option.some.inj (a.symm.trans b)
  · intro functional
    refine ⟨familyDecoder eligible key request, ?_⟩
    intro r hr
    have witness : ∃ s, eligible s ∧ key s = ((key r).1, (key r).2) := ⟨r, hr, rfl⟩
    simp only [familyDecoder, dif_pos witness]
    congr 1
    exact functional _ r witness.choose_spec.1 hr witness.choose_spec.2

#check @model_key_inventory_independent
#print axioms model_key_inventory_independent
#check @model_only_decoder_impossible
#print axioms model_only_decoder_impossible
#check @prefix_decoder_iff
#print axioms prefix_decoder_iff
end AspisRR.BlitzB2cW3
end
