import HistoryLoop
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2
noncomputable section
variable {α β : Type}

def askDigest (_ : SolanaDigest) (p : Slice (Slice U8)) := Plan.hash p
def askInto (s : SolanaDigest) (p : Slice (Slice U8)) (_ : Block) := askDigest s p

theorem erase_ask (s : SolanaDigest) (p : Slice (Slice U8)) :
    (askDigest s p).erase = sha.digest s p := rfl

theorem erase_into (s : SolanaDigest) (p : Slice (Slice U8)) (b : Block) :
    (askInto s p b).erase = sha.digest_into s p b := rfl

theorem erase_local (r : Result α) :
    (monadLift r : Plan α).erase = r := rfl

theorem erase_pure (r : α) : (pure r : Plan α).erase = .ok r := rfl

theorem erase_seq (x : Plan α) (f : α → Plan β) :
    (x >>= f).erase = Aeneas.Std.bind x.erase (fun a => (f a).erase) := rfl

theorem erase_loop (f : α → Plan (ControlFlow α β)) (a : α) :
    (Plan.repeatLoop f a).erase = loop (fun x => (f x).erase) a := rfl

theorem erase_if (p : Prop) [Decidable p] (x y : Plan α) :
    (if p then x else y).erase = if p then x.erase else y.erase := by split <;> rfl

#print axioms erase_ask
#print axioms erase_into
#print axioms erase_local
#print axioms erase_pure
#print axioms erase_seq
#print axioms erase_loop
#print axioms erase_if
end
end V2.Refine
