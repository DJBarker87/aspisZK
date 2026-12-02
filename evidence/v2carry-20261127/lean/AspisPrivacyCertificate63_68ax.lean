import AspisPrivacyCertificate63_68aw

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] guarded33 sourceHash35

/-- Attach a property of early draws to the actual native chronological
log, including shared reads and within-run cached producers. -/
theorem source_early_values68 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (tape : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (P : State → Prop) (L : Nat) (zero_added : P zero)
    (shared_added : ∀ a, P (sigma a))
    (tape_added : ∀ i, i.val < L → P (tape i)) :
    let H := sourceHash35 s store (cut38 store) tape sigma
    ∀ j a b, (eval H (honestCallGuarded21 s store)).1[j]? = some (a,b) → j < L → P b := by
  let H := sourceHash35 s store (cut38 store) tape sigma
  let U : Nat → State := fun j => if h : j < 28423216 then tape ⟨j,h⟩ else zero
  have tape_eq_added : tape = fun t : Fin 28423216 => U (0+t.val) := by
    funext t; simp [U,t.isLt]
  obtain ⟨r,pos_added⟩ := pos_total38 (s := s) (store := store) (sigma := sigma) tape
  have run_added := pos_run38 (sourceShared35 s store) (enc38 s store) sigma U 28423216 0
    (guarded33 s store) (fun _ => none)
  rw [← tape_eq_added,pos_added] at run_added
  have values_added : ∀ e ∈ r.evs, H e.ra.2 = e.val := by
    intro e member_added
    rw [show H e.ra.2 = _ from hash_cache38 s store sigma tape r pos_added e.ra.2]
    have cached_added := cache_events38 (sourceShared35 s store) (enc38 s store)
      (fun t _ => U t) sigma _ _ _ _ r (by intro a ha b hb; cases hb) run_added.symm e member_added
    have address_added := evs_addr38 (sourceShared35 s store) (enc38 s store)
      (fun t _ => U t) sigma _ _ _ _ r run_added.symm e member_added
    rw [← address_added,cached_added]
    rfl
  have native_added := eval_run38 (sourceShared35 s store) (enc38 s store) (fun t _ => U t)
    sigma H 28423216 0 (guarded33 s store) (fun _ => none) r run_added.symm values_added
  have erased_added := erase_eval36s H (guarded33 s store)
  rw [native_added,erase_honest38] at erased_added
  have log_added : (eval H (honestCallGuarded21 s store)).1 =
      r.evs.map (fun e => (e.ra.2,e.val)) := by
    simpa only [List.map_map,unlabelRead36s,Function.comp_def] using (congrArg Prod.fst erased_added)
  have property_added := run_prefix_property68 (sourceShared35 s store) (enc38 s store)
    sigma (fun t _ => U t) P L shared_added (by
      intro i bound_added role
      dsimp only [U]
      split
      · exact tape_added _ bound_added
      · exact zero_added) 28423216 0 (guarded33 s store) (fun _ => none) r
      (by intro a b h; cases h) run_added.symm
  change ∀ j a b, (eval H (honestCallGuarded21 s store)).1[j]? = some (a,b) → j < L → P b
  intro j a b read_added bound_added
  change (eval H (honestCallGuarded21 s store)).1[j]? = some (a,b) at read_added
  rw [log_added,List.getElem?_map] at read_added
  obtain ⟨e,index_added,equal_added⟩ := Option.map_eq_some_iff.mp read_added
  have value_added : e.val = b := congrArg Prod.snd equal_added
  rw [← value_added]
  exact property_added j e index_added (by omega)

/-- The chosen late tape does not alter the circle sampler's early-value
invariant. Native circle membership in this prefix is still to be attached. -/
theorem switched_early_rank68 {C D : Type} (s0 : CallInputs21 C D) (store : Store) (changed : Bool)
    (j : Nat) (a : Bytes) (b : State)
    (read_added : (eval (switchedHash68 s0 store changed)
      (honestCallGuarded21 (withCoins50 s0 (publicationCoins68 changed)) store)).1[j]? = some (a,b))
    (early_added : j < 2200000) : Semantic.rank b < 2147483647^2 := by
  exact source_early_values68 (withCoins50 s0 (publicationCoins68 changed)) store
    switchedTape68 (fun _ => zero) (fun b => Semantic.rank b < 2147483647^2) 2200000
    rank_zero_small68 (fun _ => rank_zero_small68) (by
      intro i bound_added
      simpa only [switchedTape68,if_pos bound_added] using rank_index_small68 i.val)
    j a b read_added early_added

#print axioms source_early_values68
#print axioms switched_early_rank68
end PTOP.AspisPrivacyCertificate62
