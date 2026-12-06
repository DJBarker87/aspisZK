import AspisPrivacyCertificate62t0

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate58cP PTOP.AspisPrivacyCertificate56bP
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
attribute [local irreducible] gameTree62

/-- Finite recoding preserves the entire observation on every supported output. -/
def gameFinite62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi) (c : PC50) :=
  mapTree62 (encodeObs62 s0 store publish0) (gameTree62 s0 store publish0 c)

def gmFinite62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (pc : (↥(AD57 s0 store) → State) × PC50) (y : Y58 s0 store) : Obs62 s0 store publish0 :=
  encodeObs62 s0 store publish0 (gm62 s0 store publish0 pc y)

def detFinite62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (o : Obs62 s0 store publish0) (a : ↥(AD57 s0 store)) : Option State := detGame62 s0 store o.val a

def markFinite62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (o : Obs62 s0 store publish0) (a : ↥(AD57 s0 store)) : Prop := markGame62 s0 store o.val a

/-- B1 on the genuine finite observation carrier; no lane premise is added. -/
theorem b1_finite62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (c : PC50) (cf : (↥(S57 s0 store) → State) → (Fin 28427056 → State) → Prop) :
    B1cf56 (S57 s0 store) (gameFinite62 s0 store publish0 c)
      (markFinite62 s0 store publish0) (detFinite62 s0 store publish0) cf := by
  intro sigma u hcf a b hd
  have val := encodeObs_val62 s0 store publish0
    (fresh (S57 s0 store) (gameTree62 s0 store publish0 c) (fun _ => none) u sigma).output
    (fresh_supported62 s0 store publish0 c (fun _ => none) u sigma)
  simp only [gameFinite62,markFinite62,detFinite62,fresh_map62] at hd ⊢
  rw [val] at hd ⊢
  exact b1_extended62 s0 store publish0 c cf sigma u hcf a b hd

theorem alias_finite62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (x : Space ↥(AD57 s0 store) State PC50 28427056) :
    PrivacyGame.Chain.Alias (S57 s0 store) (gameFinite62 s0 store publish0) x ↔
      PrivacyGame.Chain.Alias (S57 s0 store) (gameTree62 s0 store publish0) x := by
  simp only [PrivacyGame.Chain.Alias,freshRun,gameFinite62,fresh_map62]

/-- ADDED named premise `source_supported_added` is discharged by fresh and
model support in the finite law. This compares atoms without assuming lists finite. -/
theorem option_encode_atom62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (o : Option (Observation31 (Pi × List (Bytes × State))))
    (source_supported_added : ∀ v, o = some v → v ∈ observationSupport62 s0 store publish0)
    (z : Option (Obs62 s0 store publish0)) :
    o.map (encodeObs62 s0 store publish0) = z ↔ o = z.map Subtype.val := by
  cases o with
  | none => cases z <;> simp
  | some o =>
    have val := encodeObs_val62 s0 store publish0 o (source_supported_added o rfl)
    cases z with
    | none => simp
    | some z =>
      simp only [Option.map_some,Option.some.injEq]
      constructor
      · intro h
        have hv := congrArg Subtype.val h
        rw [val] at hv
        exact hv
      · intro h
        apply Subtype.ext
        rw [val,h]

/-- ADDED named premise `outputs_added` is a generic supported-output statement. -/
theorem kill_supported62 {X O : Type} (bad : X → Prop) (output : X → O) (support : O → Prop)
    (outputs_added : ∀ x, support (output x)) (x : X) :
    ∀ o, PTOP.ComposeCollision30P.kill30 bad output x = some o → support o := by
  intro o ho
  by_cases hb : bad x
  · have impossible : (none : Option O) = some o := by
      simpa only [PTOP.ComposeCollision30P.kill30,hb,ite_true] using ho
    cases impossible
  · have equal : some (output x) = some o := by
      simpa only [PTOP.ComposeCollision30P.kill30,hb,ite_false] using ho
    rw [← Option.some.inj equal]
    exact outputs_added x

#print axioms b1_finite62
#print axioms alias_finite62
#print axioms option_encode_atom62
#print axioms kill_supported62
end PTOP.AspisPrivacyCertificate62
