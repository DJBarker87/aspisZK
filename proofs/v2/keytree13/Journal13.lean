import Split13

namespace V2.KeysProof.R13.Split

/-- One forward pass over a fresh plan. A stop after confirmation can
precede the next journal write. Confirmation is distinct from the write. -/
inductive Event
  | send (p : Part)
  | confirm (p : Part)
  | save (p : Part)
  | stop

inductive Pass : List Part → List Event → Prop
  | finished : Pass [] []
  | early (ps) : Pass ps [.stop]
  | sent (p ps) : Pass (p :: ps) [.send p,.stop]
  | confirmed (p ps) : Pass (p :: ps) [.send p,.confirm p,.stop]
  | advance {ps es} (p) (tail : Pass ps es) :
      Pass (p :: ps) (.send p :: .confirm p :: .save p :: es)

def submitted (es : List Event) := es.filterMap fun
  | .send p => some p
  | _ => none

def published (es : List Event) := es.filterMap fun
  | .confirm p => some p
  | _ => none

def saved (es : List Event) := es.filterMap fun
  | .save p => some p
  | _ => none

/-- The count projection has the same observations as the event trace.
Only a confirmed payment can enter the settled journal. -/
theorem pass {ps es} (run : Pass ps es) :
    ∃ os, published es = completed ps os ∧ submitted es = visible ps os ∧
      saved es <+: published es ∧ (submitted es).length ≤ (saved es).length + 1 := by
  induction run with
  | finished => exact ⟨[],rfl,rfl,List.prefix_refl _,by decide⟩
  | early ps =>
    refine ⟨[],?_,?_,List.prefix_refl _,by decide⟩ <;> cases ps <;> rfl
  | sent p ps => exact ⟨[.unknown],rfl,rfl,List.prefix_refl _,by simp [submitted,saved]⟩
  | confirmed p ps =>
    refine ⟨[.settled],?_,?_,List.nil_prefix,by simp [submitted,saved]⟩ <;> cases ps <;> rfl
  | @advance ps es p run ih =>
    obtain ⟨os,a,b,⟨tail,e⟩,h⟩ := ih
    refine ⟨.settled :: os, congrArg (p :: ·) a, congrArg (p :: ·) b,
      ⟨tail,congrArg (p :: ·) e⟩,?_⟩
    change (p :: submitted es).length ≤ (p :: saved es).length + 1
    simp only [List.length_cons]
    omega

theorem publication {ps es} (run : Pass ps es) :
    saved es <+: published es ∧ published es <+: submitted es ∧ submitted es <+: ps ∧
    (submitted es).length ≤ (published es).length + 1 ∧
    ∃ os, observe ps os = (ps.length,(published es).length,(submitted es).length) := by
  obtain ⟨os,a,b,c,_⟩ := pass run
  obtain ⟨x,y,z⟩ := abort ps os
  exact ⟨c,by rw [a,b]; exact x,by rw [b]; exact y,by rw [a,b]; exact z,
    os,by rw [a,b]; rfl⟩

theorem afterSend (p : Part) : ∃ es, Pass [p] es ∧ published es = [] ∧ submitted es = [p] :=
  ⟨_, .sent p [], rfl, rfl⟩

/-- The bound is attained after any number of completed payments. -/
theorem tight (ps : List Part) (p : Part) :
    ∃ es, Pass (ps ++ [p]) es ∧ published es = ps ∧ submitted es = ps ++ [p] := by
  induction ps with
  | nil => exact afterSend p
  | cons a ps ih =>
    obtain ⟨es, pass, confirmed, sent⟩ := ih
    exact ⟨_, .advance a pass, congrArg (a :: ·) confirmed, congrArg (a :: ·) sent⟩

#print axioms tight
#print axioms pass
#print axioms publication
#print axioms afterSend
end V2.KeysProof.R13.Split
