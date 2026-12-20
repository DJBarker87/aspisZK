import RecordedCalls
import Erase
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
noncomputable section
variable {α β : Type}

theorem local_ok (x : α) (f : α → Plan β) (n : ℕ) :
    ((monadLift (Result.ok x) : Plan α) >>= f).view n = (f x).view n := by
  change Dialogue.seq (fun a => (f a).view n) (.stop (.ok x)) = _
  simp only [Dialogue.seq,Result.match.ok]

theorem local_pure (x : α) (n : ℕ) :
    (pure x : Plan α).view n = .stop (.ok x) := rfl

theorem ask_view (s : SolanaDigest) (p : Slice (Slice U8)) (b : Block) (n : ℕ)
    (f : Block → Plan α) :
    (askInto s p b >>= f).view n =
    .ask (keyBytes p) (fun d => (f d).view n) := by
  change Dialogue.seq (fun d => (f d).view n) (.ask (keyBytes p) (fun d => .stop (.ok d))) = _
  simp only [Dialogue.seq,Result.match.ok]

theorem identify_calls (p : Plan α) (H : Bytes → Block) (ks : List Bytes)
    (r : Result α) (n : ℕ) (h : ∀ m ≥ n, (p.view m).read H = some (ks,r)) :
    callsOf p H = ks := by
  apply settled_eq n
  intro m hm
  simp only [h m hm,Option.map_some,Option.getD_some]

#print axioms local_ok
#print axioms local_pure
#print axioms ask_view
#print axioms identify_calls
end
end V2.Refine
