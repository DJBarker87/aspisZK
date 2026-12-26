import Hash

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
noncomputable section

/-- Finite observations of the emitted control flow. Only a loop can
exhaust the observation depth. A Rust error is a terminal result. -/
inductive Dialogue (α : Type) where
  | cut
  | stop (r : Result α)
  | ask (key : Bytes) (next : Block → Dialogue α)

variable {α β : Type}

def Dialogue.read (H : Bytes → Block) : Dialogue α → Option (List Bytes × Result α)
  | .cut => none
  | .stop r => some ([], r)
  | .ask k f => ((f (H k)).read H).map fun (ks,r) => (k::ks,r)

def Dialogue.seq (f : α → Dialogue β) : Dialogue α → Dialogue β
  | .cut => .cut
  | .stop r => match r.match with
    | .ok a => f a
    | .vis (.fail e) _ => .stop (.fail e)
    | .div => .stop .div
  | .ask k g => .ask k fun a => (g a).seq f

theorem read_seq (H : Bytes → Block) (f : α → Dialogue β) (t : Dialogue α)
    (ks : List Bytes) (x : α) (ls : List Bytes) (r : Result β)
    (hx : t.read H = some (ks,.ok x)) (hr : (f x).read H = some (ls,r)) :
    (t.seq f).read H = some (ks ++ ls,r) := by
  induction t generalizing ks with
  | cut => contradiction
  | stop a =>
    simp only [Dialogue.read,Option.some.injEq,Prod.mk.injEq] at hx
    obtain ⟨rfl,rfl⟩ := hx
    simp only [Dialogue.seq,Result.match.ok,List.nil_append,hr]
  | ask k g ih =>
    simp only [Dialogue.read,Option.map_eq_some_iff] at hx
    obtain ⟨⟨ys,b⟩,hy,eq⟩ := hx
    cases eq
    simp only [Dialogue.seq,Dialogue.read,ih (H k) ys hy,Option.map_some,List.cons_append]

theorem read_fail (H : Bytes → Block) (f : α → Dialogue β) (t : Dialogue α)
    (ks : List Bytes) (e : Error) (hx : t.read H = some (ks,.fail e)) :
    (t.seq f).read H = some (ks,.fail e) := by
  induction t generalizing ks with
  | cut => contradiction
  | stop a =>
    simp only [Dialogue.read,Option.some.injEq,Prod.mk.injEq] at hx
    obtain ⟨rfl,rfl⟩ := hx
    simp only [Dialogue.seq,Result.match.fail,Dialogue.read]
  | ask k g ih =>
    simp only [Dialogue.read,Option.map_eq_some_iff] at hx
    obtain ⟨⟨ys,b⟩,hy,eq⟩ := hx
    cases eq
    simp only [Dialogue.seq,Dialogue.read,ih (H k) ys hy,Option.map_some]

def Captures (r : Result α) (t : ℕ → Dialogue α) : Prop :=
  ∀ H, SHA H → r ≠ .div → ∃ ks n, ∀ m ≥ n, (t m).read H = some (ks,r)

structure Plan (α : Type) where
  erase : Result α
  view : ℕ → Dialogue α
  valid : Captures erase view

def Plan.localCall (r : Result α) : Plan α :=
  ⟨r, fun _ => .stop r, fun _ _ _ => ⟨[],0,fun _ _ => rfl⟩⟩

def Plan.hash (parts : Slice (Slice U8)) : Plan Block :=
  ⟨do let a ← solana_sha256_hasher.hashv parts
      solana_hash.Hash.to_bytes a,
   fun _ => .ask (keyBytes parts) fun d => .stop (.ok d), by
     intro H h _
     rw [h parts]
     exact ⟨[keyBytes parts],0,fun _ _ => rfl⟩⟩

theorem captured_bind (r : Result α) (t : ℕ → Dialogue α) (f : α → Plan β)
    (h : Captures r t) :
    Captures (Aeneas.Std.bind r (fun x => (f x).erase))
      (fun n => (t n).seq fun a => (f a).view n) := by
  intro H spec live
  cases r with
  | div => exact (live (bind_div _)).elim
  | vis i k =>
    cases i with
    | fail e =>
      have eq : Result.vis (.fail e) k = Result.fail e := by
        rw [Result.fail_eq_vis]
        congr 1
        funext x
        exact x.elim
      rw [eq] at h ⊢
      rw [bind_fail]
      obtain ⟨ks,n,hn⟩ := h H spec fail_not_div
      exact ⟨ks,n,fun m hm => read_fail H _ _ ks e (hn m hm)⟩
  | ret a =>
    rw [bind_ok] at live ⊢
    obtain ⟨ks,n,hn⟩ := h H spec ok_not_div
    obtain ⟨ls,p,hp⟩ := (f a).valid H spec live
    exact ⟨ks ++ ls,max n p,fun m hm =>
      read_seq H _ _ ks a ls _ (hn m (le_of_max_le_left hm)) (hp m (le_of_max_le_right hm))⟩

instance : Monad Plan where
  pure a := Plan.localCall (.ok a)
  bind x f := ⟨Aeneas.Std.bind x.erase (fun a => (f a).erase),
    fun n => (x.view n).seq fun a => (f a).view n, captured_bind _ _ f x.valid⟩

instance : MonadLift Result Plan where
  monadLift := Plan.localCall

#print axioms read_seq
#print axioms read_fail
#print axioms captured_bind
end
end V2.Refine
