import VerifierHistory
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

variable {α : Type}

/-- The recording oracle consults the next word only on a lookup miss. -/
def freshAnswers (H : Bytes → Block) : Trace → (ks : List Bytes) → Words ks.length → Prop
  | _, [], _ => True
  | t, k::ks, w =>
    (t.lookup k = none → w 0 = value (H k)) ∧
      freshAnswers H (event H k :: t) ks (Fin.tail w)

theorem canonical_answers (H : Bytes → Block) (t : Trace) (ks : List Bytes) :
    freshAnswers H t ks (answersFor H ks) := by
  induction ks generalizing t with
  | nil => trivial
  | cons k ks ih =>
    rw [freshAnswers]
    exact ⟨fun _ => rfl,ih _⟩

theorem fresh_replay (p : Plan α) (H : Bytes → Block) (spec : SHA H) (live : p.erase ≠ .div)
    (base : Trace) (pre keys rest : List Bytes)
    (eq : callsOf p H = pre ++ keys ++ rest) (known : Consistent H (history H pre ++ base))
    (w : Words keys.length) (matchH : freshAnswers H (history H pre ++ base) keys w) :
    byteRun (onlineUser p base.length) keys.length (history H pre ++ base) w =
      history H (pre ++ keys) ++ base := by
  induction keys generalizing pre with
  | nil => simp only [List.length_nil,byteRun,List.append_nil]
  | cons k ks ih =>
    have issued := issue_next p H spec live base pre (ks ++ rest) k ks.length (by simpa using eq)
    rw [freshAnswers] at matchH
    have ans : ((history H pre ++ base).lookup k).getD (w 0) = value (H k) := by
      cases e : (history H pre ++ base).lookup k with
      | none => exact matchH.1 e
      | some v => exact known k v e
    have grow : history H (pre ++ [k]) ++ base = event H k :: (history H pre ++ base) := by
      simp [history]
    have next := ih (pre ++ [k]) (by simpa using eq)
      (by rw [grow]; exact consistent_cons _ _ known k) (Fin.tail w) (by rw [grow]; exact matchH.2)
    rw [grow,List.append_assoc,List.singleton_append] at next
    simp only [List.length_cons,byteRun]
    rw [issued,ans]
    exact next

theorem verifier_prefix (H : Bytes → Block) (spec : SHA H)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (slices : Option f5w24_verify.CanonicalPublicSlices) (proof : Slice U8) (s : SolanaDigest)
    (live : f5w24_one_tx.verify_unobserved_with_slices sha pub slices proof s ≠ .div)
    (t : Trace) (known : Consistent H t) (keys rest : List Bytes)
    (eq : callsOf (Observed.verify_unobserved_with_slices pub slices proof s) H = keys ++ rest)
    (w : Words keys.length) (compatible : freshAnswers H t keys w) :
    byteRun (onlineUser (Observed.verify_unobserved_with_slices pub slices proof s) t.length)
      keys.length t w = history H keys ++ t := by
  exact fresh_replay _ H spec (by rw [Observed.back_verify_unobserved_with_slices]; exact live)
    t [] keys rest eq known w compatible

#print axioms canonical_answers
#print axioms fresh_replay
#print axioms verifier_prefix
end
end V2.Refine
