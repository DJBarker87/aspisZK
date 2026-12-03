import AspisPublicationOracleState
import ProgrammedCoalesceTransport

/-! Ruling C at the canonical programming boundary. The raw simulator's
complete patch list is retained in the oracle state; no reply reconstruction
or containment in exposed is required. -/
set_option autoImplicit false
namespace ManySpend.CanonicalRecording
open HonestCall HonestCall.Rev2 HonestCall.RevPublic
open ManySpend2.AspisPublication
variable {Q A : Type} [DecidableEq Q] [DecidableEq A]

/-- Off the canonical bad event, every raw pair is installed with its owner
and was unread before this installation, including exact duplicate pairs. -/
theorem raw_recorded_of_no_bad (owner : Nat) (points : Patch Q A) (s : OracleState Q A)
    (allAux : List (Aux Q A))
    (included : ∀ e ∈ (install owner points.eraseDups s).2, e ∈ allAux)
    (good : ¬ ProgrammingBad owner allAux) :
    ∀ e ∈ points,
      findPatch (install owner points s).1.patches e.1 = some (e.2,owner) ∧
      findReader s.reads e.1 = none := by
  have recorded := OracleRecording.recorded_and_unread owner points.eraseDups s
    (Install.no_drop_of_no_bad owner _ allAux included good)
  rw [install_eraseDups] at recorded
  intro e he
  exact recorded e (by simpa only [List.mem_eraseDups] using he)

/-- The canonical reply cut receives exactly the raw installed state. Only
the local auxiliary journal has exact duplicates coalesced. -/
theorem canonical_before_release {Public Request Publication Ctx R : Type}
    (H : Q → A) (owner : Nat) (points : Patch Q A) (s : OracleState Q A)
    (reply : Reply Publication) (deliver : Bool)
    (next : PTrace Public Request Publication Q A Ctx R) :
    (coalesce (.program owner points (.mark (.replyReturned owner reply deliver) next))).runFrom H s =
      let installed := install owner points s
      let later := (coalesce next).runFrom H installed.1
      ⟨later.result, (install owner points.eraseDups s).2.map Sum.inr ++
        (.inl (.event (.replyReturned owner reply deliver)) :: later.journal), later.final⟩ := by
  simp only [coalesce,OracleRecording.before_release,install_eraseDups]

end ManySpend.CanonicalRecording
#print axioms ManySpend.CanonicalRecording.raw_recorded_of_no_bad
#print axioms ManySpend.CanonicalRecording.canonical_before_release
