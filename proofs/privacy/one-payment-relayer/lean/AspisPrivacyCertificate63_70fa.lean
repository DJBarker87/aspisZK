import AspisPrivacyCertificate63_70ev

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open AspisRR.Fixed AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35


/-- An original transcript producer cannot enter a phase window fed by
an original answer of another byte kind. Both whole-domain attachments and
literal shapes are retained; no history alignment is postulated. -/
theorem transcript_phase_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (address : Bytes) (domain_added : address ∈ sourceWhole35 s store cut u sigma)
    (kind : Kind35) (kind_added : kind ≠ p.kind)
    (shape_added : Shape35 s.publicInput.pubBytes.length kind address) (phase : Bool) :
    sourceHash35 s store cut u sigma (transcriptPointAddress70 p) ∉
      windows56 s.publicInput.pubBytes.length (phaseInput35 (sourceHash35 s store cut u sigma address) phase) := by
  intro window_added
  have same_added := phase_window_address70 _ (public_guard35 s.publicInput guard_added).1 _ _ phase window_added
  have equal_added := (phase_key35 _ _ phase phase same_added).1
  exact transcript_other_answer_ne70 s store cut u sigma guard_added safe_added p address domain_added kind kind_added
    shape_added equal_added.symm

/-- A semantic rail's nonzero phases consume absorb answers, so an advance
or a start answer can reach only its phase-zero predecessor window. -/
theorem transcript_semantic_nonzero_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (nonabsorb_added : ¬AbsorbKind70 p.kind)
    (q : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (row : Nat) (bound_added : row < q.cap) (phase : Fin 3) (nonzero_added : phase.val ≠ 0) :
    sourceHash35 s store cut u sigma (transcriptPointAddress70 p) ∉
      windows56 s.publicInput.pubBytes.length
        (rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s q row) phase) := by
  have shape_added := prefix_point_shape36s (sourceHash35 s store cut u sigma) s store _ (.row q row bound_added ⟨0,by omega⟩)
  change Shape35 s.publicInput.pubBytes.length (semanticKind35 row) (semanticAbsorb36s q row) at shape_added
  rw [rawPhase36s,if_neg nonzero_added]
  apply transcript_phase_not_window70 s store cut u sigma guard_added safe_added p _ (q.reads.2 row bound_added).1
    (semanticKind35 row) _ shape_added
  intro same_added
  exact nonabsorb_added (same_added ▸ semantic_kind_absorb70 row)

/-- The matching nonzero opening phases are excluded by their original
row-specific absorb shape and domain. -/
theorem transcript_opening_nonzero_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (nonabsorb_added : ¬AbsorbKind70 p.kind)
    (q : OpeningRowPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (nonzero_added : q.phase.val ≠ 0) :
    sourceHash35 s store cut u sigma (transcriptPointAddress70 p) ∉
      windows56 s.publicInput.pubBytes.length (openingPointAddress36s q) := by
  let z : OpeningRowPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) :=
    ⟨q.rail,q.row,q.bound,⟨0,by omega⟩⟩
  have shape_added := opening_point_shape36s (sourceHash35 s store cut u sigma) s store _ z
  change Shape35 s.publicInput.pubBytes.length (openingKind35 (27+q.row)) (openingAbsorb36s q.rail q.row) at shape_added
  rw [openingPointAddress36s,rawPhase36s,if_neg nonzero_added]
  apply transcript_phase_not_window70 s store cut u sigma guard_added safe_added p _ (q.rail.reads.2 q.row q.bound).1
    (openingKind35 (27+q.row)) _ shape_added
  intro same_added
  exact nonabsorb_added (same_added ▸ opening_kind_absorb70 (27+q.row))

#print axioms transcript_phase_not_window70
#print axioms transcript_semantic_nonzero_not_window70
#print axioms transcript_opening_nonzero_not_window70
end PTOP.AspisPrivacyCertificate62
