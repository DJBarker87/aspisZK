import V1SymbolicMaterial

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeInstance44P PTOP.ComposeFactor33P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
attribute [local irreducible] roleSet33 saltsCode

/-- Definitional identification only: the source's three counts are passed
to the symbolic proof helper; no source recurrence is evaluated. -/
theorem material_symbolic (a : Nat) (enc : Encoder480) (w : Witness)
    (c : Context) (s : Secrets) (store : Store) :
    material33 a enc w c s store = symbolicMaterial 21375 4096 (2^18) a enc w c s store := rfl

theorem material_binding_roles (a : Nat) (enc : Encoder480) (w : Witness)
    (c : Context) (s : Secrets) (store : Store) (i : Nat) (hi : i < 2) :
    (a,Block33.sourceBinding,i) ∈ roleSet33 (material33 a enc w c s store) := by
  rw [material_symbolic]
  exact symbolic_material_binding_roles 21375 4096 (2^18) a (by norm_num) (by norm_num)
    enc w c s store i hi

theorem material_salt_continuation (a : Nat) (enc : Encoder480) (w : Witness)
    (c : Context) (s : Secrets) (store : Store) :
    ∃ f : (List State × Prelude.Trace) → (List State × Prelude.Trace) → Prelude.Result,
      roleSet33 (bind (mark33 a .c1Salts (saltsCode c s.saltSeed 0x71 (List.range (2^18))) 0)
        (fun x => bind (mark33 a .c2Salts (saltsCode c s.saltSeed 0xf1 (List.range (2^18))) 0)
          (fun y => .done (f x y)))) ⊆ roleSet33 (material33 a enc w c s store) := by
  rw [material_symbolic]
  exact symbolic_material_salt_continuation 21375 4096 (2^18) a (by norm_num) (by norm_num)
    enc w c s store

#print axioms material_symbolic
#print axioms material_binding_roles
#print axioms material_salt_continuation
end V1Close
