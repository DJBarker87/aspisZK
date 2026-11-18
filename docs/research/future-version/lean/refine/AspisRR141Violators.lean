import AspisRR141Programmed

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round141.Violators
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment AspisRR.Round139 AspisRR.Round141
attribute [local instance] Classical.propDecidable
abbrev A := Fin 8
def shared : Nat → Prop := fun _ => False
def H : Nat → A := fun _ => 0

def unread : Program Nat A Unit := .done ()
def unreadDet (_ : Unit) (i : Nat) : Option A := if i = 1 then some 1 else none
def query : Program Nat A A := .ask 1 (fun a => .done a)

theorem unread_breaks_coverage : ¬Coverage shared unreadDet unread H := by
  intro h
  have read := ((h (fun _ => 0)).1 1 1 (by simp [unreadDet,fresh,unread])).2
  simp [fresh,unread] at read

/-- No honest read, no Alias and no Hidden address, yet programming the
unread determination changes the answer. Mismatch correctly includes none. -/
theorem unread_diagnostic :
    (¬Alias shared (fresh shared H (fun _ => 0) unread 0).1) ∧
    (¬touched (Hidden shared unreadDet () (fun _ => none))
      (programmed unreadDet () H) query) ∧
    Mismatch unreadDet () (fun _ => none) 1 ∧
    eval H query ≠ eval (programmed unreadDet () H) query := by
  refine ⟨by simp [Alias,fresh,unread],?_,⟨1,by simp [unreadDet],by simp⟩,?_⟩
  · simp [touched,query,Hidden]
  · norm_num [eval,query,H,programmed,unreadDet]

theorem unread_difference_mass :
    freshMean shared H unread (fun _ => if eval H query ≠
      eval (programmed unreadDet () H) query then (1:ℚ) else 0) = 1 := by
  simp [freshMean,unread,unread_diagnostic.2.2.2]

/-- Own-label publication breaks even the publication conjunct of the
SET-valued condition. Reuse the old actual causal masses, not a rerun. -/
theorem publishing_breaks_address_only :
    ¬AddressOnly (Set.univ : Set Unit) ({1} : Set Nat)
      AspisRR.Round140.shared AspisRR.Round140.H
      (fun _ : Unit → AspisRR.Round140.A => AspisRR.Round140.publishesLabel) := by
  intro h
  have rest : SameRest (Set.univ : Set Unit) ({1} : Set Nat)
      (fun _ => (0 : AspisRR.Round140.A)) (fun _ => (0 : AspisRR.Round140.A))
      (AspisRR.Round140.tape 0) (AspisRR.Round140.tape 1) := by
    refine ⟨by simp,?_⟩
    intro j hj
    exact AspisRR.Round140.tapes_same_rest 0 1 j (by simpa using hj)
  have out := (h _ _ _ _ rest).1
  norm_num [AspisRR.Round140.publishesLabel,fresh,AspisRR.Round140.shared,
    AspisRR.Round140.tape] at out

theorem publishing_masses :
    freshMean AspisRR.Round140.shared AspisRR.Round140.H
      AspisRR.Round140.publishesLabel AspisRR.Round140.publishedHitScore = 1 ∧
    (1:ℚ) > (1:ℚ)*1/(Fintype.card AspisRR.Round140.A-(1:ℚ)) :=
  AspisRR.Round140.published_hit_mass

/-- Public constant source, independent hidden answer. No carrier occurs
in its address window. Its suffix always touches this Hidden source. -/
def publicSource : Program Nat A Unit := .ask 10 (fun _ => .done ())
def publicWindows (_ : Nat) : List A := [0]
def publicSuffix : Program Nat A A := .ask 10 (fun a => .done a)

theorem public_source_breaks_map :
    ¬∀ v : Fin 1 → A,
      Hidden shared (fun (_ : Unit) (_ : Nat) => none) ()
        (freshCache shared (fresh shared H (fun _ => v 0) publicSource 0).1) 10 →
      ∃ k, v k ∈ publicWindows 10 := by
  intro h
  have bad := h (fun _ => 1) (by simp [Hidden,shared,freshCache,fresh,publicSource,cache,put])
  norm_num [publicWindows] at bad

theorem public_source_masses :
    freshMean shared H publicSource (fun r =>
      if touched (Hidden shared (fun (_ : Unit) (_ : Nat) => none) r.2
        (freshCache shared r.1)) (programmed (fun (_ : Unit) (_ : Nat) => none) r.2 H)
        publicSuffix then (1:ℚ) else 0) = 1 ∧
    (1:ℚ) > (1:ℚ)*1/(Fintype.card A-(1:ℚ)) := by
  norm_num [freshMean,publicSource,shared,touched,publicSuffix,Hidden,
    freshCache,cache,put,mean]

#print axioms unread_breaks_coverage
#print axioms unread_diagnostic
#print axioms unread_difference_mass
#print axioms publishing_breaks_address_only
#print axioms publishing_masses
#print axioms public_source_breaks_map
#print axioms public_source_masses
end AspisRR.Round141.Violators
