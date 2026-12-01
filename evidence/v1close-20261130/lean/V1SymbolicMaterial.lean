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

def symbolicMaterial (nMask nD nSalt a : Nat) (enc : Encoder480) (w : Witness) (c : Context)
    (s : Secrets) (store : Store) : Code33 Prelude.Result :=
  let mf := maskFrame c s.root
  bind (mark33 a .maskSeed (askAll [mf.address] .done) 0) fun mv =>
  bind (mark33 a .maskStream (streamCode false (answerAt mv 0) nMask initial) 0) fun m =>
    match m.value with
    | none => .done ⟨.Rejected .maskExhausted,store,mf :: m.trace⟩
    | some ms =>
      let sf := Prelude.sourceFrame c s.root
      let af := bindingFrame c
      bind (mark33 a .sourceBinding (askAll [sf.address,af.address] .done) 0) fun sv =>
      let df := ExtraFrame.dSeed (answerAt sv 1) (answerAt sv 0)
      bind (mark33 a .dSeed (askAll [df.address] .done) 0) fun dv =>
      bind (mark33 a .dStream (streamCode true (answerAt dv 0) nD initial) 0) fun d =>
      let before := mf :: m.trace ++ [sf,af,df] ++ d.trace
      match d.value with
      | none => .done ⟨.Rejected .dExhausted,store,before⟩
      | some ds =>
        bind (mark33 a .c1Salts (saltsCode c s.saltSeed 0x71 (List.range nSalt)) 0) fun c1 =>
        bind (mark33 a .c2Salts (saltsCode c s.saltSeed 0xf1 (List.range nSalt)) 0) fun c2 =>
        .done ⟨.Accepted ⟨eraseEncoder enc w ⟨ms⟩ ds,answerAt c1.1,answerAt c2.1,ms,ds⟩,
          store,before ++ c1.2 ++ c2.2⟩

theorem symbolic_material_binding_roles (nMask nD nSalt a : Nat) (maskBound : 2*nMask < 2^64)
    (dBound : 2*nD < 2^64) (enc : Encoder480) (w : Witness)
    (c : Context) (s : Secrets) (store : Store) (i : Nat) (hi : i < 2) :
    (a,Block33.sourceBinding,i) ∈ roleSet33 (symbolicMaterial nMask nD nSalt a enc w c s store) := by
  let z : State := zero44
  obtain ⟨om,hm,hmSome⟩ := initial_stream_path false (answerAt [z] 0) nMask maskBound
  obtain ⟨ms,hms⟩ := Option.isSome_iff_exists.mp hmSome
  have two : PPath (askAll [(Prelude.sourceFrame c s.root).address,(bindingFrame c).address]
      Program.done) 2 [z,z] := PPath_askAll44 _ Program.done [z,z] rfl (PPath.done [z,z])
  unfold symbolicMaterial
  apply roleSet_bind_cont44 (ask_one_path44 a .maskSeed _)
  apply roleSet_bind_cont44 (PPath_mark44 a .maskStream hm 0)
  simp only [hms]
  apply roleSet_bind_left44
  simpa only [Nat.zero_add] using mark_roles44 a .sourceBinding two 0 i hi

/-- Abstract the return continuation before proving any concrete salt index.
This proof never inspects either salt execution or substitutes its output. -/
theorem symbolic_material_salt_continuation (nMask nD nSalt a : Nat) (maskBound : 2*nMask < 2^64)
    (dBound : 2*nD < 2^64) (enc : Encoder480) (w : Witness)
    (c : Context) (s : Secrets) (store : Store) :
    ∃ f : (List State × Prelude.Trace) → (List State × Prelude.Trace) → Prelude.Result,
      roleSet33 (bind (mark33 a .c1Salts (saltsCode c s.saltSeed 0x71 (List.range nSalt)) 0)
        (fun x => bind (mark33 a .c2Salts (saltsCode c s.saltSeed 0xf1 (List.range nSalt)) 0)
          (fun y => .done (f x y)))) ⊆ roleSet33 (symbolicMaterial nMask nD nSalt a enc w c s store) := by
  let z : State := zero44
  obtain ⟨om,hm,hmSome⟩ := initial_stream_path false (answerAt [z] 0) nMask maskBound
  obtain ⟨ms,hms⟩ := Option.isSome_iff_exists.mp hmSome
  obtain ⟨od,hd,hdSome⟩ := initial_stream_path true (answerAt [z] 0) nD dBound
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
  unfold symbolicMaterial
  apply roleSet_bind_cont44 (ask_one_path44 a .maskSeed _)
  apply roleSet_bind_cont44 (PPath_mark44 a .maskStream hm 0)
  simp only [hms]
  apply roleSet_bind_cont44 (PPath_mark44 a .sourceBinding two 0)
  apply roleSet_bind_cont44 (ask_one_path44 a .dSeed _)
  apply roleSet_bind_cont44 (PPath_mark44 a .dStream hd 0)
  simp only [hds]
  exact member

#print axioms symbolic_material_binding_roles
#print axioms symbolic_material_salt_continuation
end V1Close
