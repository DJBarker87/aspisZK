import V1InitialStreamPath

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

theorem material_binding_roles (a : Nat) (enc : Encoder480) (w : Witness)
    (c : Context) (s : Secrets) (store : Store) (i : Nat) (hi : i < 2) :
    (a,Block33.sourceBinding,i) ∈ roleSet33 (material33 a enc w c s store) := by
  let z : State := zero44
  obtain ⟨om,hm,hmSome⟩ := initial_stream_path false (answerAt [z] 0) 21375 (by norm_num)
  obtain ⟨ms,hms⟩ := Option.isSome_iff_exists.mp hmSome
  have two : PPath (askAll [(Prelude.sourceFrame c s.root).address,(bindingFrame c).address]
      Program.done) 2 [z,z] := PPath_askAll44 _ Program.done [z,z] rfl (PPath.done [z,z])
  unfold material33
  apply roleSet_bind_cont44 (ask_one_path44 a .maskSeed _)
  apply roleSet_bind_cont44 (PPath_mark44 a .maskStream hm 0)
  simp only [hms]
  apply roleSet_bind_left44
  simpa only [Nat.zero_add] using mark_roles44 a .sourceBinding two 0 i hi

/-- Abstract the return continuation before proving any concrete salt index.
This proof never inspects either salt execution or substitutes its output. -/
theorem material_salt_continuation (a : Nat) (enc : Encoder480) (w : Witness)
    (c : Context) (s : Secrets) (store : Store) :
    ∃ f : (List State × Prelude.Trace) → (List State × Prelude.Trace) → Prelude.Result,
      roleSet33 (bind (mark33 a .c1Salts (saltsCode c s.saltSeed 0x71 (List.range (2^18))) 0)
        (fun x => bind (mark33 a .c2Salts (saltsCode c s.saltSeed 0xf1 (List.range (2^18))) 0)
          (fun y => .done (f x y)))) ⊆ roleSet33 (material33 a enc w c s store) := by
  let z : State := zero44
  obtain ⟨om,hm,hmSome⟩ := initial_stream_path false (answerAt [z] 0) 21375 (by norm_num)
  obtain ⟨ms,hms⟩ := Option.isSome_iff_exists.mp hmSome
  obtain ⟨od,hd,hdSome⟩ := initial_stream_path true (answerAt [z] 0) 4096 (by norm_num)
  obtain ⟨ds,hds⟩ := Option.isSome_iff_exists.mp hdSome
  have two : PPath (askAll [(Prelude.sourceFrame c s.root).address,(bindingFrame c).address]
      Program.done) 2 [z,z] := PPath_askAll44 _ Program.done [z,z] rfl (PPath.done [z,z])
  let before := maskFrame c s.root :: om.trace ++
    [Prelude.sourceFrame c s.root,bindingFrame c,ExtraFrame.dSeed (answerAt [z,z] 1) (answerAt [z,z] 0)] ++ od.trace
  let f (x y : List State × Prelude.Trace) : Prelude.Result :=
    ⟨.Accepted ⟨eraseEncoder enc w ⟨ms⟩ ds,answerAt x.1,answerAt y.1,ms,ds⟩,
      store,before ++ x.2 ++ y.2⟩
  refine ⟨f,?_⟩
  intro occurrence member
  unfold material33
  apply roleSet_bind_cont44 (ask_one_path44 a .maskSeed _)
  apply roleSet_bind_cont44 (PPath_mark44 a .maskStream hm 0)
  simp only [hms]
  apply roleSet_bind_cont44 (PPath_mark44 a .sourceBinding two 0)
  apply roleSet_bind_cont44 (ask_one_path44 a .dSeed _)
  apply roleSet_bind_cont44 (PPath_mark44 a .dStream hd 0)
  simp only [hds]
  exact member

#print axioms material_binding_roles
#print axioms material_salt_continuation
end V1Close
