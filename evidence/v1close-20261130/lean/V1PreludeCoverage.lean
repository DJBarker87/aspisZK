import V1ArithmeticRoles

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeInstance44P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2048
attribute [local irreducible] preludeCode treeCode semanticCode saltsCode

def MaterialPublicationSlot (b : Block33) (i : Nat) : Prop :=
  (b = .sourceBinding ∧ i < 2) ∨ ((b = .c1Salts ∨ b = .c2Salts) ∧ i < 2*2^18)

/-- Source binding and BOTH complete salt arrays are in the syntactic role
cover after the two samplers. No helper or arithmetic reachability is needed. -/
theorem material_publication_roles (a : Nat) (enc : Encoder480) (w : Witness)
    (c : Context) (s : Secrets) (store : Store) (b : Block33) (i : Nat)
    (slot : MaterialPublicationSlot b i) :
    (a,b,i) ∈ roleSet33 (material33 a enc w c s store) := by
  let z : State := zero44
  obtain ⟨om,hm,hmSome,_,_⟩ := stream_path44 false (answerAt [z] 0) 21375 0 z (by norm_num)
  obtain ⟨ms,hms⟩ := Option.isSome_iff_exists.mp hmSome
  have two : PPath (askAll [(Prelude.sourceFrame c s.root).address,(bindingFrame c).address]
      Program.done) 2 [z,z] := PPath_askAll44 _ Program.done [z,z] rfl (PPath.done [z,z])
  unfold material33
  apply roleSet_bind_cont44 (ask_one_path44 a .maskSeed _)
  apply roleSet_bind_cont44 (PPath_mark44 a .maskStream hm 0)
  simp only [hms]
  rcases slot with ⟨rfl,hi⟩ | ⟨hb,hi⟩
  · apply roleSet_bind_left44
    simpa only [Nat.zero_add] using mark_roles44 a .sourceBinding two 0 i hi
  · apply roleSet_bind_cont44 (PPath_mark44 a .sourceBinding two 0)
    apply roleSet_bind_cont44 (ask_one_path44 a .dSeed _)
    obtain ⟨od,hd,hdSome,_,_⟩ := stream_path44 true (answerAt [z] 0) 4096 0 z (by norm_num)
    obtain ⟨ds,hds⟩ := Option.isSome_iff_exists.mp hdSome
    apply roleSet_bind_cont44 (PPath_mark44 a .dStream hd 0)
    simp only [hds]
    rcases hb with rfl | rfl
    · apply roleSet_bind_left44
      have hp := ppath_eval44 (fun _ => z) (saltsCode c s.saltSeed 0x71 (List.range (2^18)))
      rw [salts_native_length36s] at hp
      simpa only [Nat.zero_add] using mark_roles44 a .c1Salts hp 0 i hi
    · apply roleSet_bind_cont44 (PPath_mark44 a .c1Salts (ppath_eval44 (fun _ => z) _) 0)
      apply roleSet_bind_left44
      have hp := ppath_eval44 (fun _ => z) (saltsCode c s.saltSeed 0xf1 (List.range (2^18)))
      rw [salts_native_length36s] at hp
      simpa only [Nat.zero_add] using mark_roles44 a .c2Salts hp 0 i hi

def PreludePublicationSlot (b : Block33) (i : Nat) : Prop :=
  (b = .precommit ∧ i = 0) ∨ MaterialPublicationSlot b i

theorem prelude_publication_roles (a : Nat) (st : Statement) (w : Witness)
    (coins : Coins) (enc : Encoder480) (available : Fin 16 → Bool) (store : Store)
    (sec : Secrets) (hsec : getSecrets coins available = .ok sec)
    (hres : ¬ ∃ old ∈ store, old.2 = sec.nonce) (b : Block33) (i : Nat)
    (slot : PreludePublicationSlot b i) :
    (a,b,i) ∈ roleSet33 (prelude33 a st w coins enc available store) := by
  have hr : ∀ d : State, reserve d sec.nonce store = some (store ++ [(d,sec.nonce)]) := by
    intro d
    simp [reserve,hres]
  unfold prelude33
  rw [hsec]
  apply roleSet_bind_cont44 (ask_one_path44 a .statement _)
  rcases slot with ⟨rfl,rfl⟩ | slot
  · apply roleSet_bind_left44
    exact Or.inl rfl
  · apply roleSet_bind_cont44 (ask_one_path44 a .precommit _)
    simp only [answerAt,List.getElem?_cons_zero,Option.getD_some,hr]
    exact roleSet_bind_left44 _ _ (material_publication_roles _ _ _ _ _ _ b i slot)

theorem entered_prelude_publication_coverage {C D : Type} (s : CallInputs21 C D)
    (store : Store) (hpre : publicPrecheck21 s = true) (entry : EntersMaterial44 s store) :
    ∀ b i, PreludePublicationSlot b i → (b,i) ∈ indexCover33 (guarded33 s store) := by
  obtain ⟨sec,hsec,hres⟩ := env_none44 _ _ _ entry
  intro b i slot
  let d := attemptData7 (backbone21 s).data 0 store
  have hm := prelude_publication_roles 0 ⟨s.publicInput,d.variant⟩ d.witness d.coins
    d.encoder d.available d.store sec hsec hres b i slot
  apply index_mem33 _ (0,b,i)
  rw [mem_roles33]
  unfold guarded33
  rw [if_pos hpre]
  change (0,b,i) ∈ roleSet33 (call33 s (7+1) 0 store)
  unfold call33
  refine roleSet_bind_left44 _ _ (roleSet_record44 _ ?_)
  unfold attempt33
  exact roleSet_bind_left44 _ _ (roleSet_record44 _ hm)

#print axioms material_publication_roles
#print axioms prelude_publication_roles
#print axioms entered_prelude_publication_coverage
end V1Close
