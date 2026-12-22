import Campaign11
noncomputable section
namespace V2.Coupling.History
open Aeneas Aeneas.Std Refine Sound.RO Sound.RO.Exchange Settlement V2.Campaign.Meter
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

def requests (l : Reads) := l.map Prod.fst
def faithful (H : MultiRho3.Hash) (l : Reads) :=
  ∀ x ∈ l, x.2 = block (H (keyBytes x.1))

variable (H : MultiRho3.Hash)

theorem initial {α : Type} {p : Program α} {ps r l o}
    (spec : SHA (block ∘ H)) (run : Executes p ps r) (cut : Trail p l o)
    (same : faithful H l) :
    requests l <+: ps ∧ ∀ a, o = some a → requests l = ps ∧ r = .ok a := by
  induction run generalizing l with
  | silent live =>
    cases cut <;> simp [requests]
  | @digest p d b call read =>
    cases cut with
    | stop => simp [requests]
    | hash _ v =>
      have eq := spec p
      rw [call,bind_ok,read] at eq
      have hv : v = b := (same (p,v) (by simp)).trans (Result.ok_injective eq).symm
      simp [requests,hv]
  | seq _ _ first next =>
    cases cut with
    | stop => simp [requests]
    | left t => exact ⟨(first t same).1.trans (List.prefix_append _ _),by simp⟩
    | seq a b =>
      rw [faithful,List.forall_mem_append] at same
      obtain ⟨e,eq⟩ := (first a same.1).2 _ rfl
      cases Result.ok_injective eq
      obtain ⟨h,g⟩ := next b same.2
      rw [requests,List.map_append]
      unfold requests at e g h
      rw [e]
      obtain ⟨tail,ht⟩ := h
      refine ⟨⟨tail,by rw [List.append_assoc,ht]⟩,fun x hx => ?_⟩
      exact ⟨by rw [(g x hx).1],(g x hx).2⟩
  | abort _ first =>
    cases cut with
    | stop => simp [requests]
    | left t => exact ⟨(first t same).1,by simp⟩
    | seq a b =>
      rw [faithful,List.forall_mem_append] at same
      have bad := ((first a same.1).2 _ rfl).2; simp at bad
  | done _ first =>
    cases cut with
    | stop => simp [requests]
    | cut t => exact ⟨(first t same).1,by simp⟩
    | done t =>
      obtain ⟨e,eq⟩ := (first t same).2 _ rfl
      cases Result.ok_injective eq
      simp [e]
    | cont a b =>
      rw [faithful,List.forall_mem_append] at same
      cases Result.ok_injective ((first a same.1).2 _ rfl).2
  | cont _ _ first next =>
    cases cut with
    | stop => simp [requests]
    | cut t => exact ⟨(first t same).1.trans (List.prefix_append _ _),by simp⟩
    | done t => cases Result.ok_injective ((first t same).2 _ rfl).2
    | cont a b =>
      rw [faithful,List.forall_mem_append] at same
      obtain ⟨e,eq⟩ := (first a same.1).2 _ rfl
      cases Result.ok_injective eq
      obtain ⟨h,g⟩ := next b same.2
      rw [requests,List.map_append]
      unfold requests at e g h
      rw [e]
      obtain ⟨tail,ht⟩ := h
      refine ⟨⟨tail,by rw [List.append_assoc,ht]⟩,fun x hx => ?_⟩
      exact ⟨by rw [(g x hx).1],(g x hx).2⟩
  | error _ first =>
    cases cut with
    | stop => simp [requests]
    | cut t => exact ⟨(first t same).1,by simp⟩
    | done t => have bad := ((first t same).2 _ rfl).2; simp at bad
    | cont a b =>
      rw [faithful,List.forall_mem_append] at same
      have bad := ((first a same.1).2 _ rfl).2; simp at bad

theorem interrupted (spec : SHA (block ∘ H)) (c : Settlement.Call) {l o}
    (cut : Trail (program c) l o) (same : faithful H l) :
    l.length ≤ 1369 ∧ (Settlement.actual c ≠ .div →
      (requests l).map keyBytes <+: Settlement.keys H c ∧
      ∀ a, o = some a → (requests l).map keyBytes = Settlement.keys H c ∧ Settlement.actual c = .ok a) := by
  refine ⟨prefix_bound cut,fun live => ?_⟩
  obtain ⟨ps,h,e⟩ := (hostCalls H c spec live _).mpr rfl
  obtain ⟨sub,equal⟩ := initial H spec h cut same
  rw [← e]
  exact ⟨sub.map _,fun a ha => ⟨congrArg _ (equal a ha).1,(equal a ha).2⟩⟩

#print axioms initial
#print axioms interrupted
end V2.Coupling.History
