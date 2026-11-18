import AspisRR124IdealMass

/-! Exact retained label-window body. These are diagnostics, NOT a
counterexample to the complete Candidate/Instance-bound event in the game. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round124
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment PVSim.Round23 PVSim.Round23.Provenance
open AspisRR AspisRR.Repaired AspisRR.VisitTrace
attribute [local instance] Classical.propDecidable

/-- Stored bytes contain a fixed label guess, independent of both random
salt and random label. The private historical read remains fully recorded. -/
def labelObservation (o : Outcome) (x : Public) (base : Leaf)
    (guess salt label : State) : Round56.Observation :=
  let l := {base with salt := salt, label := label}
  Round56.testObservation {o with forgery := {o.forgery with stored := bytes guess}}
    [(l.address,l.label)] [.simulator] [Round56.hidden x l]

def LabelWindowBody (o : Outcome) (x : Public) (base : Leaf)
    (guess salt label : State) : Prop :=
  let l := {base with salt := salt, label := label}
  Round56.MissingAt (labelObservation o x base guess salt label)
    (Round56.hidden x l) l.instanceId .C1 l.root

/-- Equality to the supplied label guess suffices, with EVERY salt. No salt
or preimage appears in the stored proof in this diagnostic. -/
theorem guessed_label_body (o : Outcome) (x : Public) (base : Leaf)
    (guess salt : State) : LabelWindowBody o x base guess salt guess := by
  exact Round56.missing_satisfier o x {base with salt := salt,label := guess}

/-- Even independent uniform salt and label allow a label-only guess. This
is a lower bound on the exact MissingAt BODY, not on MissingLabelSHA2. The
Candidate/Instance and operational/source attachments remain to be proved. -/
theorem blind_label_body_positive (o : Outcome) (x : Public) (base : Leaf)
    (guess : State) :
    1/(2:ℚ)^256 ≤ mean (fun salt : State => mean (fun label : State =>
      if LabelWindowBody o x base guess salt label then (1:ℚ) else 0)) := by
  have card : Fintype.card State = 2^256 := by
    simp [State,AspisV8R19.DuplexFrames.Byte]
  have lower : ∀ salt : State,
      mean (fun label : State => if label = guess then (1:ℚ) else 0) ≤
      mean (fun label : State =>
        if LabelWindowBody o x base guess salt label then (1:ℚ) else 0) := by
    intro salt
    apply FS.mean_mono
    intro label
    by_cases eq : label = guess
    · subst label
      simp only [if_pos rfl,if_pos (guessed_label_body o x base guess salt),le_refl]
    · simp only [if_neg eq]
      split <;> norm_num
  have mass : mean (fun label : State => if label = guess then (1:ℚ) else 0) =
      1/(2:ℚ)^256 := by norm_num [mean,card]
  have h := FS.mean_mono lower
  simpa only [mass,mean_const] using h

theorem inventory_empty (o : Outcome) :
    SaveInventory (Round56.testObservation o [] [] [])
      (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i) := by
  rintro t l ⟨v,mem,_⟩
  simp [Round56.testObservation] at mem

theorem inventory_violator (o : Outcome) (x : Public) (l : Leaf) :
    ¬ SaveInventory (Round56.testObservation o [(l.address,l.label)] [.simulator]
      [Round56.hidden x l])
      (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i) := by
  intro inv
  have read := Round56.hidden_read o x l
  have saved := Round120.leafRead_save _ 0 _ 0 .C1 l rfl read
  obtain ⟨i,_⟩ := inv .C1 l saved
  exact Fin.elim0 i

#print axioms guessed_label_body
#print axioms blind_label_body_positive
#print axioms inventory_empty
#print axioms inventory_violator
end AspisRR.Round124
end
