import AspisPrivacyCertificate63_69cv
import AspisPrivacyCertificate63_69cz

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeCollision30P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] guarded33 sourceHash35

/-- A source first touch at an actual native read carries that read's
literal byte address. ADDED facts are the indexed read and source touch. -/
theorem native_touch_address69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State)
    (b : ↥(sourceAddresses35 (withCoins50 s0 (jointCoins62 u)) store))
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (touch_added : firstTouches30 (sourceShared35 (withCoins50 s0 (jointCoins62 u)) store)
      (PTOP.ComposeMemo29P.observationTree29 (enc38 (withCoins50 s0 (jointCoins62 u)) store)
        id (cut38 store) 28427056 (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store))
      (fun _ => none) (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) i = some b) :
    b.val = a.1.2 := by
  let s := withCoins50 s0 (jointCoins62 u)
  let sigma : ↥(sourceShared35 s store) → State := fun _ => x (anchor57 s0 store)
  let tape : Fin 28427056 → State := fun t => u (.inl t)
  let U : Nat → State := fun j => if h : j < 28427056 then tape ⟨j,h⟩ else zero
  obtain ⟨r,pos_added,history_added⟩ := source_position_native69 s0 store x u
  have tape_eq_added : tape = fun t : Fin 28427056 => U (0+t.val) := by
    funext t; simp [U,t.isLt]
  have run_added := pos_run38 (sourceShared35 s store) (enc38 s store) sigma U 28427056 0
    (guarded33 s store) (fun _ => none)
  rw [← tape_eq_added,pos_added] at run_added
  have indexed_added := read_added
  rw [history_added,List.getElem?_map] at indexed_added
  obtain ⟨e,event_added,equal_added⟩ := Option.map_eq_some_iff.mp indexed_added
  have raw_added : e.ra.2 = a.1.2 := congrArg (fun z : (Occurrence33 × Bytes) × State => z.1.2) equal_added
  have touches_added := (touch_run38 (sourceShared35 s store) sigma (enc38 s store) id (cut38 store)
    28427056 (guarded33 s store) (fun _ => none) tape r pos_added i).1
  rw [erase_honest38] at touches_added
  rw [touch_added] at touches_added
  obtain ⟨e',event'_added,_,address_added⟩ := (touchAt_some38 r.evs i.val b).mp touches_added.symm
  have event_equal_added : e' = e := Option.some.inj (event'_added.symm.trans event_added)
  subst e'
  have encoded_added := evs_addr38 (sourceShared35 s store) (enc38 s store)
    (fun t _ => U t) sigma _ _ _ _ r run_added.symm e (List.mem_of_getElem? event_added)
  have native_read_added := List.mem_of_getElem? read_added
  have raw_read_added := labelled_source_read36s (nativeHash68 s0 store x u) s store a native_read_added
  have member_added := source_cover35 s store (eval_address35 28427056 (honestCallGuarded21 s store)
    (nativeHash68 s0 store x u) (honestCallGuarded_slots21 _ s store) _ raw_read_added)
  change b.val = a.1.2
  rw [← address_added,encoded_added,raw_added]
  change a.1.2 ∈ sourceAddresses35 s store at member_added
  exact recode_val69 _ _ _ member_added

#print axioms native_touch_address69
end PTOP.AspisPrivacyCertificate62
