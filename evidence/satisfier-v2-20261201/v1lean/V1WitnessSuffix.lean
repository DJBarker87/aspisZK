import V1WitnessPrelude

noncomputable section
open Classical
namespace V1Close
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin AspisRR.Repaired
open PVSim.Round23.Provenance
open PTOP.ComposeFactor33P
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 800000
attribute [local irreducible] preludeCode treeCode semanticCode

def eraseOpeningWitness (m : Material5) : Material5 :=
  {m with material := eraseMaterialWitness m.material}

theorem restrict_eraseMaterial (m : Material4) :
    restrictMaterial4 (eraseMaterialWitness m) = eraseMaterialWitness (restrictMaterial4 m) := rfl

theorem restrict_eraseOpening (m : Material5) :
    restrictMaterial5 (eraseOpeningWitness m) = eraseOpeningWitness (restrictMaterial5 m) := rfl

theorem afterPrefix4_eraseWitness {C : Type} (a : Arith4 C)
    (hc : ∀ m, a.columns (eraseMaterialWitness m) = a.columns m)
    (d : AttemptData) (he : eraseEncoder d.encoder d.witness = eraseEncoder d.encoder [])
    (x : AspisRR.Public) (helper : PVSim.Semantic.Helper) (pad : PVSim.Semantic.Padding)
    (enc : PVSim.Semantic.EncodeC2) (mask : PVSim.Semantic.MaskSum)
    (p : List (Bytes × State) × JointCall SRun) :
    afterPrefix4 a (eraseDataWitness d) x helper pad enc mask p =
      afterPrefix4 a d x helper pad enc mask p := by
  unfold afterPrefix4
  rw [prefixMaterial4_eraseWitness d he]
  cases prefixMaterial4 d x p.1 helper pad enc mask with
  | none => rfl
  | some m =>
    simp only [Option.map_some, restrict_eraseMaterial, hc]
    rfl

theorem openingMaterial6_eraseWitness (d : AttemptData)
    (he : eraseEncoder d.encoder d.witness = eraseEncoder d.encoder [])
    (x : AspisRR.Public) (rs : List (Bytes × State))
    (helper : PVSim.Semantic.Helper) (pad : PVSim.Semantic.Padding)
    (enc : PVSim.Semantic.EncodeC2) (mask : PVSim.Semantic.MaskSum) (o : Result4) :
    openingMaterial6 (eraseDataWitness d) x rs helper pad enc mask o =
      (openingMaterial6 d x rs helper pad enc mask o).map
        (fun z => (eraseOpeningWitness z.1,z.2)) := by
  unfold openingMaterial6
  rw [prefixMaterial4_eraseWitness d he]
  dsimp only [eraseDataWitness]
  cases o.cut <;> cases o.sumcheck <;> cases o.circle <;>
    cases prefixMaterial4 d x rs helper pad enc mask <;>
    cases getSecrets d.coins d.available <;> rfl

/-- Material is not read by the suffix after the first opening challenge. -/
theorem afterAlpha06_material {C : Type} (a : Arith5 C) (m0 m1 : Material5)
    (x : AspisRR.Public) (attempt : Nat) (ctx : Context) (seed : State)
    (q w : Vector5 1024) (o : OpeningResult6) (b : Block5) :
    afterAlpha06 a m0 x attempt ctx seed q w o b =
      afterAlpha06 a m1 x attempt ctx seed q w o b := rfl

theorem openingCode_eraseWitness {C : Type} (a : Arith5 C)
    (hc : ∀ m, a.columns (eraseOpeningWitness m) = a.columns m)
    (hi : ∀ q m, a.inactive q (eraseOpeningWitness m) = a.inactive q m)
    (hw : ∀ m k, a.weights (eraseOpeningWitness m) k = a.weights m k)
    (m : Material5) (x : AspisRR.Public) (v : Fin 256) (s : State)
    (attempt : Nat) (ctx : Context) (seed : State) :
    openingCode a (eraseOpeningWitness m) x v s attempt ctx seed =
      openingCode a m x v s attempt ctx seed := by
  simp only [openingCode, restrict_eraseOpening, hc, hi, hw]
  by_cases hv : v ≠ 2
  · simp only [if_pos hv]
  · simp only [if_neg hv]
    apply congrArg (AspisV8R19.MemoizedProgramLaw.Program.ask _)
    funext ans
    apply congrArg (bind _)
    funext g
    apply congrArg (bind _)
    funext k
    cases a.weights (restrictMaterial5 m) (ordinarySample5 k.squeezed) with
    | none => rfl
    | some w =>
      apply congrArg (bind _)
      funext b
      exact afterAlpha06_material a _ _ x attempt ctx seed _ _ _ b

theorem afterPrefix6_eraseWitness {C : Type} (a : Arith5 C)
    (hc : ∀ m, a.columns (eraseOpeningWitness m) = a.columns m)
    (hi : ∀ q m, a.inactive q (eraseOpeningWitness m) = a.inactive q m)
    (hw : ∀ m k, a.weights (eraseOpeningWitness m) k = a.weights m k)
    (d : AttemptData) (he : eraseEncoder d.encoder d.witness = eraseEncoder d.encoder [])
    (x : AspisRR.Public) (helper : PVSim.Semantic.Helper) (pad : PVSim.Semantic.Padding)
    (enc : PVSim.Semantic.EncodeC2) (mask : PVSim.Semantic.MaskSum)
    (p : List (Bytes × State) × Result4) :
    afterPrefix6 a (eraseDataWitness d) x helper pad enc mask p =
      afterPrefix6 a d x helper pad enc mask p := by
  unfold afterPrefix6
  rw [openingMaterial6_eraseWitness d he]
  cases openingMaterial6 d x p.1 helper pad enc mask p.2 with
  | none => rfl
  | some z =>
    rcases z with ⟨m,ctx,seed,s⟩
    simp only [Option.map_some]
    rw [openingCode_eraseWitness a hc hi hw]
    rfl

#print axioms afterPrefix4_eraseWitness
#print axioms openingMaterial6_eraseWitness
#print axioms afterAlpha06_material
#print axioms openingCode_eraseWitness
#print axioms afterPrefix6_eraseWitness
end V1Close
