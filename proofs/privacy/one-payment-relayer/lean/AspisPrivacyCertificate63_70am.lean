import AspisPrivacyCertificate63_70al

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35

/-- Common byte-window version of the prelude reverse-use supplier. Every
possible prelude consumer of a tree digest has an address-specific coin
origin; the common inventory's tape branch explicitly excludes that origin. -/
theorem forest_prelude_window_coin70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (k : Nat) (target : Store)
    (reached_added : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store k target)
    (a : Bytes) (v : State)
    (read_added : (a,v) ∈ (eval (sourceHash35 s store cut u sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k target) s.publicInput)).1)
    (window_added : sourceHash35 s store cut u sigma (forestPointAddress36s p) ∈ windows56 s.publicInput.pubBytes.length a) :
    ∃ cn, CoinReadOrigin65 (sourceHash35 s store cut u sigma) s store a
      (sourceHash35 s store cut u sigma (forestPointAddress36s p)) cn := by
  obtain ⟨f,trace_added,address_added,_⟩ := prelude_log_mem50 (sourceHash35 s store cut u sigma)
    (attemptData7 (backbone21 s).data k target) s.publicInput a v read_added
  have public_added : PublicOperands35 s.publicInput f :=
    prelude_trace_public50 ⟨s.publicInput,(attemptData7 (backbone21 s).data k target).variant⟩
      _ _ _ _ _ _ f trace_added
  subst address_added
  obtain ⟨cn,origin_added⟩ := prelude_forest_operand_coin70 s store cut u sigma guard_added precheck_added
    k target reached_added f.address v read_added safe_added p _
    ((PTOP.AspisPrivacyCertificate56gP.windows56_iff_windows50 s.publicInput guard_added f public_added _).mp window_added) rfl
  exact ⟨cn,CoinReadOrigin65.prelude origin_added⟩

/-- A selected native tree producer cannot have any coin-free prelude
consumer. The ADDED coinfree_added is exactly the address-specific tag clause
in common_tape_selected_iff69, not a coin/value inequality hypothesis. -/
theorem native_selected_forest_no_prelude70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (selected_added : Sum.inl i ∈ commonInventory69 s0 store publish0 x u)
    (p : ForestPoint36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))))
    (address_added : a.1.2 = forestPointAddress36s p)
    (b : Bytes) (window_added : u (.inl i) ∈ windows56 s0.publicInput.pubBytes.length b)
    (coinfree_added : ¬∃ cn, CoinReadOrigin65 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) store b (u (.inl i)) cn)
    (k : Nat) (target : Store) (value : State)
    (reached_added : Reached35 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 8 0 store k target) :
    (b,value) ∉ (eval (nativeHash68 s0 store x u)
      (preludeProgram14m (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k target)
        s0.publicInput)).1 := by
  intro consumer_added
  have raw_added := labelled_source_read36s (nativeHash68 s0 store x u)
    (withCoins50 s0 (jointCoins62 u)) store a (List.mem_of_getElem? read_added)
  have value_added := eval_value65 (nativeHash68 s0 store x u)
    (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store) (a.1.2,a.2) raw_added
  rw [address_added,native_selected_value70 s0 store publish0 x u i a read_added selected_added] at value_added
  change nativeHash68 s0 store x u (forestPointAddress36s p) = u (.inl i) at value_added
  have origin_added := forest_prelude_window_coin70 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
    (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added
    (good_source_safe65 s0 store publish0 Dc67 x u good_added) p k target reached_added b value consumer_added
    (by change nativeHash68 s0 store x u (forestPointAddress36s p) ∈ windows56 s0.publicInput.pubBytes.length b
        rw [value_added]; exact window_added)
  apply coinfree_added
  change ∃ cn, CoinReadOrigin65 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store b
    (nativeHash68 s0 store x u (forestPointAddress36s p)) cn at origin_added
  simpa only [value_added] using origin_added

#print axioms forest_prelude_window_coin70
#print axioms native_selected_forest_no_prelude70
end PTOP.AspisPrivacyCertificate62
