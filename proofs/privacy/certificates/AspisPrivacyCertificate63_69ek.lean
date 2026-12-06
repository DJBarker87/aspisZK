import AspisPrivacyCertificate63_69dw

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] attempt33 material33

/-- Without a material entry the only possible prelude reads are its
fixed statement/precommit header. ADDED entry_absent_added excludes only
the original source-entry structure, not a protocol row. -/
theorem prelude_labels_without_material69 (H : Hash) (k : Nat) (d : AttemptData)
    (pub : AspisRR.Public) (entry_absent_added : ¬Nonempty (MaterialEntry35 H d pub)) :
    (eval (nativeLabelHash36s H)
      (prelude33 k ⟨pub,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).1.map (fun e => e.1.1) =
    match getSecrets d.coins d.available with
    | .error _ => []
    | .ok _ => [(k,Block33.statement,0),(k,Block33.precommit,0)] := by
  rw [labelled_prelude_reads36s]
  cases secrets_added : getSecrets d.coins d.available with
  | error os => rfl
  | ok sec =>
    dsimp only
    cases reservation_added : reserve (H pub.pubBytes) sec.nonce d.store with
    | none => rfl
    | some ns =>
      exact False.elim (entry_absent_added ⟨⟨sec,ns,secrets_added,reservation_added⟩⟩)

/-- Two nonmaterial preludes have matching labels from entropy existence.
ADDED facts are local entry exclusion and the original entropy branches. -/
theorem prelude_nonmaterial_labels_pair69 (H H' : Hash) (k : Nat) (d d' : AttemptData)
    (pub pub' : AspisRR.Public)
    (left_absent_added : ¬Nonempty (MaterialEntry35 H d pub))
    (right_absent_added : ¬Nonempty (MaterialEntry35 H' d' pub'))
    (entropy_added : (∃ sec, getSecrets d.coins d.available = .ok sec) ↔
      (∃ sec, getSecrets d'.coins d'.available = .ok sec)) :
    (eval (nativeLabelHash36s H)
      (prelude33 k ⟨pub,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).1.map (fun e => e.1.1) =
    (eval (nativeLabelHash36s H')
      (prelude33 k ⟨pub',d'.variant⟩ d'.witness d'.coins d'.encoder d'.available d'.store)).1.map (fun e => e.1.1) := by
  rw [prelude_labels_without_material69 H k d pub left_absent_added,
    prelude_labels_without_material69 H' k d' pub' right_absent_added]
  cases left_secrets_added : getSecrets d.coins d.available with
  | error os =>
    cases right_secrets_added : getSecrets d'.coins d'.available with
    | error os' => rfl
    | ok sec =>
      obtain ⟨sec',left_success_added⟩ := entropy_added.mpr ⟨sec,right_secrets_added⟩
      rw [left_secrets_added] at left_success_added
      cases left_success_added
  | ok sec =>
    obtain ⟨sec',right_success_added⟩ := entropy_added.mp ⟨sec,left_secrets_added⟩
    rw [right_success_added]

#print axioms prelude_labels_without_material69
#print axioms prelude_nonmaterial_labels_pair69
end PTOP.AspisPrivacyCertificate62
