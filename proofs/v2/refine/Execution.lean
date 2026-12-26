import Erase
import Replay

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
noncomputable section

abbrev Parts := Slice (Slice U8)

/-- A typed language for the effectful fragment of the emission.
The continuation of a bind receives the actual machine value. -/
inductive Program : Type → Type 1 where
  | silent {α} (r : Result α) : Program α
  | digest (parts : Parts) : Program Block
  | seq {α β} (x : Program α) (f : α → Program β) : Program β
  | iter {α β} (body : α → Program (ControlFlow α β)) (a : α) : Program β

variable {α β : Type}

/-- Big steps record the unflattened arguments at the host boundary.
No oracle, fuel, dialogue or recording policy enters the rules. -/
inductive Executes : {α : Type} → Program α → List Parts → Result α → Prop where
  | silent {α : Type} {r : Result α} (live : r ≠ .div) : Executes (.silent r) [] r
  | digest {p : Parts} {d : solana_hash.Hash} {b : Block}
      (call : solana_sha256_hasher.hashv p = Result.ok d)
      (read : solana_hash.Hash.to_bytes d = Result.ok b) :
      Executes (.digest p) [p] (.ok b)
  | seq {α β : Type} {x : Program α} {f : α → Program β} {a : α} {p q r}
      (first : Executes x p (.ok a)) (next : Executes (f a) q r) :
      Executes (.seq x f) (p ++ q) r
  | abort {α β : Type} {x : Program α} {f : α → Program β} {p e}
      (first : Executes x p (.fail e)) : Executes (.seq x f) p (.fail e)
  | done {α β : Type} {f : α → Program (ControlFlow α β)} {a b p}
      (step : Executes (f a) p (.ok (.done b))) : Executes (.iter f a) p (.ok b)
  | cont {α β : Type} {f : α → Program (ControlFlow α β)} {a a' p q r}
      (step : Executes (f a) p (.ok (.cont a'))) (rest : Executes (.iter f a') q r) :
      Executes (.iter f a) (p ++ q) r
  | error {α β : Type} {f : α → Program (ControlFlow α β)} {a e p}
      (step : Executes (f a) p (.fail e)) : Executes (.iter f a) p (.fail e)

def Program.observe : {α : Type} → Program α → Plan α
  | _, .silent r => Plan.localCall r
  | _, .digest p => Plan.hash p
  | _, .seq x f => x.observe >>= fun a => (f a).observe
  | _, .iter f a => Plan.repeatLoop (fun x => (f x).observe) a

def Matches (H : Bytes → Block) (t : Plan α) (ps : List Parts) (r : Result α) :=
  t.erase = r ∧ r ≠ .div ∧ ∃ n, ∀ m ≥ n, (t.view m).read H = some (ps.map keyBytes,r)

theorem Executes.matches_run {x : Program α} {ps r} (ev : Executes x ps r)
    (H : Bytes → Block) (shaH : SHA H) : Matches H x.observe ps r := by
  induction ev with
  | silent live => exact ⟨by rw [Program.observe]; rfl,live,0,fun m _ => by rw [Program.observe]; rfl⟩
  | @digest p d b call read =>
    have h := shaH p
    rw [call,bind_ok,read] at h
    have hb : b = H (keyBytes p) := by simpa using h
    rw [hb,Program.observe]
    exact ⟨shaH p,ok_not_div,0,fun _ _ => rfl⟩
  | seq _ _ ih jh =>
    obtain ⟨e,_,n,s⟩ := ih
    obtain ⟨u,v,l,t⟩ := jh
    rw [Program.observe]
    refine ⟨by rw [erase_seq,e,bind_ok,u],v,max n l,fun m hm => ?_⟩
    rw [List.map_append]
    exact read_seq H _ _ _ _ _ _ (s m (le_of_max_le_left hm)) (t m (le_of_max_le_right hm))
  | abort _ ih =>
    obtain ⟨e,_,n,s⟩ := ih
    rw [Program.observe]
    exact ⟨by rw [erase_seq,e,bind_fail],fail_not_div,n,fun m hm => read_fail H _ _ _ _ (s m hm)⟩
  | done _ ih =>
    obtain ⟨e,_,n,s⟩ := ih
    rw [Program.observe]
    refine ⟨by rw [erase_loop,loop,e,bind_ok],ok_not_div,n+1,?_⟩
    rintro (_|m) hm
    · omega
    rw [← List.append_nil (List.map _ _)]
    simp only [Plan.repeatLoop,views]
    exact read_seq H _ _ _ _ [] _ (s m (by omega)) rfl
  | cont _ _ ih jh =>
    obtain ⟨e,_,n,s⟩ := ih
    obtain ⟨u,v,l,t⟩ := jh
    rw [Program.observe] at u t ⊢
    refine ⟨by rw [erase_loop,loop,e,bind_ok]; exact u,v,max n l + 1,?_⟩
    rintro (_|m) hm
    · omega
    simp only [Plan.repeatLoop,views,List.map_append]
    exact read_seq H _ _ _ _ _ _ (s m (by omega)) (t m (by omega))
  | error _ ih =>
    obtain ⟨e,_,n,s⟩ := ih
    rw [Program.observe]
    refine ⟨by rw [erase_loop,loop,e,bind_fail],fail_not_div,n+1,?_⟩
    rintro (_|m) hm
    · omega
    simp only [Plan.repeatLoop,views]
    exact read_fail H _ _ _ _ (s m (by omega))

#print axioms Executes.matches_run
end
end V2.Refine
