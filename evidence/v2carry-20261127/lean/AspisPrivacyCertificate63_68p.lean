import AspisPrivacyCertificate63_68o

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem prefix_last_site68 (i : Nat) (lower_added : 4*2^18+5 ≤ i) :
    prefixSite33 i = .semantic (2+(i-(4*2^18+5))/3) ((i-(4*2^18+5))%3) := by
  have a_added : ¬i < 2*2^18-1 := by omega
  have b_added : i ≠ 2*2^18-1 := by omega
  have c_added : ¬i < 2*2^18+6 := by omega
  have d_added : ¬i < 4*2^18+5 := by omega
  simp only [prefixSite33,if_neg a_added,if_neg b_added,if_neg c_added,if_neg d_added]

/-- Pure converse to the prefix row bound; the ADDED input describes only
semantic rows occurring at this ordinal. -/
theorem prefix_ordinal68 (i : Nat)
    (rows_added : ∀ row phase, prefixSite33 i = .semantic row phase → row < 15) :
    i < 4*2^18+44 := by
  by_contra upper_added
  have last_added := prefix_last_site68 i (by omega)
  have row_added := rows_added _ _ last_added
  omega

/-- Actual material log ordinals satisfy the pure inversion contract. -/
theorem material_ordinals68 (H : Hash) (k : Nat) (enc : Encoder480) (w : Witness)
    (ctx : Context) (sec : Secrets) (store : Store) (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ (eval (nativeLabelHash36s H) (material33 k enc w ctx sec store)).1) :
    ValidOrdinal68 e.1.1.2.1 e.1.1.2.2 := by
  obtain ⟨i,bound_added,slot_added⟩ := labelled_material_slot36s H k enc w ctx sec store e read_added
  have index_added : e.1.1.2.2 = i := congrArg (fun z => z.1.1.2.2) slot_added
  rw [index_added]
  cases block_added : e.1.1.2.1 <;> simp only [ValidOrdinal68] <;> try trivial
  all_goals
    simp only [block_added,materialBlockReads36s,materialBlockReadsAt36s,materialBlockShape36s] at bound_added
    (repeat' split_ifs at bound_added) <;>
      simp only [List.length_cons,List.length_nil] at bound_added <;> omega

/-- Header reads have ordinal zero; every material case uses its native
slot theorem. This holds for every oracle and every reservation store. -/
theorem prelude_ordinals68 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (target : Store) (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ (eval (nativeLabelHash36s H) (labelledPrelude36s s k target)).1) :
    ValidOrdinal68 e.1.1.2.1 e.1.1.2.2 := by
  rcases labelled_prelude_paths36s H k (attemptData7 (backbone21 s).data k target) s.publicInput e read_added with
    ⟨role_added,_⟩ | ⟨sec,_,role_added,_⟩ | ⟨q,later_added⟩
  · simp only [role_added,ValidOrdinal68]
  · simp only [role_added,ValidOrdinal68]
  · exact material_ordinals68 H k _ _ _ _ _ e later_added

theorem empty_slot_false68 {A : Type} (i : Nat) (a : A)
    (slot_added : ([] : List A)[i]? = some a) : False := by
  simp only [List.getElem?_nil] at slot_added
  cases slot_added

/-- The actual after-prelude supplier; the prefix ordinal bound comes from
the existing source classifier's strict row-fifteen cut. -/
theorem after_ordinals68 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (k : Nat) (target : Store) (reached_added : Reached35 (sourceHash35 s store cut tape sigma) s 8 0 store k target)
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma))
      (labelledAfter36s (sourceHash35 s store cut tape sigma) s k target)).1) :
    ValidOrdinal68 e.1.1.2.1 e.1.1.2.2 := by
  by_cases prefix_added : e.1.1.2.1 = .prefixTranscript
  · obtain ⟨p,site_added,_,rows_added⟩ := labelled_after_prefix_point_lt15_36s s store cut tape sigma
      guard_added precheck_added c2width_added k target reached_added e read_added prefix_added
    rw [prefix_added]
    apply prefix_ordinal68
    intro row phase same_added
    apply rows_added row phase
    rw [site_added]
    change site33 e.1.1.2.1 e.1.1.2.2 = .semantic row phase
    rw [prefix_added]
    exact same_added
  · obtain ⟨i,_,slot_added⟩ := labelled_after_native_ordinal36s _ s k target e read_added
    cases block_added : e.1.1.2.1 <;> simp only [ValidOrdinal68] <;> try trivial
    all_goals first
      | exact False.elim (prefix_added block_added)
      | exact False.elim (empty_slot_false68 i (e.1.2,e.2)
          (by simpa only [block_added,nativeAfterBlock36s] using slot_added))

/-- The native ordinal contract is discharged, not retained as an added
construction premise. Existing input validity and c2 width are explicit. -/
theorem native_ordinals68 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1) :
    ValidOrdinal68 e.1.1.2.1 e.1.1.2.2 := by
  obtain ⟨_,target,reached_added,attempt_added⟩ := labelled_guarded_read_attempt36s
    (sourceHash35 s store cut tape sigma) s store e read_added
  rw [labelled_attempt_reads36s,List.mem_append] at attempt_added
  rcases attempt_added with prelude_added | after_added
  · exact prelude_ordinals68 _ s _ target e prelude_added
  · exact after_ordinals68 s store cut tape sigma guard_added precheck_added c2width_added
      _ target reached_added e after_added

#print axioms prefix_last_site68
#print axioms prefix_ordinal68
#print axioms material_ordinals68
#print axioms prelude_ordinals68
#print axioms empty_slot_false68
#print axioms after_ordinals68
#print axioms native_ordinals68
end PTOP.AspisPrivacyCertificate62
