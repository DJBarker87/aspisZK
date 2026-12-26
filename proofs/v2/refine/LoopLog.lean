import CallSplit
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section

variable {H : Bytes → Block} {α β : Type}

theorem returns_seq (h : SHA H) {p : Plan α} {f : α → Plan β} {a b ks ls}
    (first : Returns H p a ks) (rest : Returns H (f a) b ls) :
    Returns H (p >>= f) b (ks ++ ls) :=
  (returns_bind h).mpr ⟨a,ls,first.1,rest,by rw [first.2]⟩

theorem returns_done (h : SHA H) (f : α → Plan (ControlFlow α β)) (a : α) {b ks}
    (body : Returns H (f a) (.done b) ks) : Returns H (Plan.repeatLoop f a) b ks := by
  refine ⟨by rw [erase_loop,loop,body.1,bind_ok],?_⟩
  obtain ⟨n,hn⟩ := stable_calls (f a) H h (by rw [body.1]; exact ok_not_div)
  rw [body.1,body.2] at hn
  apply identify_calls _ _ _ (.ok b) (n+1)
  rintro (_|m) hm
  · omega
  rw [← List.append_nil ks]
  simp only [Plan.repeatLoop,views]
  exact read_seq H _ _ _ _ [] _ (hn m (by omega)) rfl

theorem returns_cont (h : SHA H) (f : α → Plan (ControlFlow α β)) (a : α) {a' b ks ls}
    (body : Returns H (f a) (.cont a') ks) (rest : Returns H (Plan.repeatLoop f a') b ls) :
    Returns H (Plan.repeatLoop f a) b (ks ++ ls) := by
  refine ⟨by rw [erase_loop,loop,body.1,bind_ok]; exact rest.1,?_⟩
  obtain ⟨n,hn⟩ := stable_calls (f a) H h (by rw [body.1]; exact ok_not_div)
  obtain ⟨l,hl⟩ := stable_calls (Plan.repeatLoop f a') H h (by rw [rest.1]; exact ok_not_div)
  rw [body.1,body.2] at hn
  rw [rest.1,rest.2] at hl
  apply identify_calls _ _ _ (.ok b) (max n l + 1)
  rintro (_|m) hm
  · omega
  simp only [Plan.repeatLoop,views]
  exact read_seq H _ _ _ _ _ _ (hn m (by omega)) (hl m (by omega))

#print axioms returns_seq
#print axioms returns_done
#print axioms returns_cont
end
end V2.Refine
