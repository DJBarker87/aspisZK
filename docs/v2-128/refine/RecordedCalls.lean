import Replay
namespace V2.Refine
open Aeneas Aeneas.Std V2.Sound.RO V2.Sound.RO.Exchange
noncomputable section
variable {α : Type}

def Consistent (H : Bytes → Block) (t : Trace) :=
  ∀ k d, t.lookup k = some d → d = value (H k)

theorem consistent_cons (H : Bytes → Block) (t : Trace) (h : Consistent H t) (k : Bytes) :
    Consistent H (event H k :: t) := by
  intro a d eq
  by_cases e : a = k
  · subst a
    simpa [event] using eq.symm
  · exact h a d (by simpa [List.lookup,event,beq_eq_false_iff_ne.mpr e] using eq)

def answersFor (H : Bytes → Block) (keys : List Bytes) : Words keys.length :=
  fun i => value (H (keys.get i))

theorem replay_from (p : Plan α) (H : Bytes → Block) (spec : SHA H) (live : p.erase ≠ .div)
    (base : Trace) (pre keys : List Bytes)
    (eq : callsOf p H = pre ++ keys) (known : Consistent H (history H pre ++ base)) :
    byteRun (onlineUser p base.length) keys.length (history H pre ++ base) (answersFor H keys) =
      history H (callsOf p H) ++ base := by
  induction keys generalizing pre with
  | nil => simp only [List.length_nil,byteRun,eq,List.append_nil]
  | cons k ks ih =>
    have issued := issue_next p H spec live base pre ks k ks.length eq
    have ans : ((history H pre ++ base).lookup k).getD (answersFor H (k::ks) 0) =
        value (H k) := by
      cases e : (history H pre ++ base).lookup k with
      | none => rfl
      | some v => exact known k v e
    have grow : history H (pre ++ [k]) ++ base = event H k :: (history H pre ++ base) := by
      simp [history]
    have rest : Fin.tail (answersFor H (k::ks)) = answersFor H ks := by
      funext i
      rfl
    simp only [List.length_cons,byteRun]
    rw [issued,ans,rest]
    have next := ih (pre ++ [k]) (by simp [eq]) (by rw [grow]; exact consistent_cons _ _ known k)
    rw [grow] at next
    exact next

theorem recorded_calls (p : Plan α) (H : Bytes → Block) (spec : SHA H) (live : p.erase ≠ .div)
    (base : Trace) (known : Consistent H base) :
    let ks := callsOf p H
    byteRun (onlineUser p base.length) ks.length base (answersFor H ks) = history H ks ++ base :=
  replay_from p H spec live base [] _ rfl known

#print axioms consistent_cons
#print axioms replay_from
#print axioms recorded_calls
end
end V2.Refine
