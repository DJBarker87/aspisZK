import I3StdMapPointwise
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

def resultMapList {T U : Type} (f : T → Result U) : List T → Result (List U)
  | [] => ok []
  | a::xs => do
      let b ← f a
      let ys ← resultMapList f xs
      ok (b::ys)

theorem resultMapList_spec {T U : Type} [Inhabited T] [Inhabited U]
    (f : T → Result U) (xs : List T) (ys : List U) (success : resultMapList f xs=ok ys) :
    ys.length=xs.length ∧ ∀ i, i < xs.length → f xs[i]! =ok ys[i]! := by
  induction xs generalizing ys with
  | nil =>
    cases Result.ok_injective success
    exact ⟨rfl,by intro i hi; simp at hi⟩
  | cons a xs ih =>
    unfold resultMapList at success
    obtain ⟨b,hb,success⟩ := I1.bind_returns _ _ _ success
    obtain ⟨zs,hzs,success⟩ := I1.bind_returns _ _ _ success
    cases Result.ok_injective success
    obtain ⟨hlen,hget⟩ := ih zs hzs
    refine ⟨by simp only [List.length_cons,hlen],?_⟩
    intro i hi
    cases i with
    | zero => simpa using hb
    | succ i => simpa using hget i (by simpa using hi)

theorem resultMapList_success {T U : Type} (f : T → Result U) (xs : List T)
    (total : ∀ a ∈ xs, ∃ b, f a=ok b) : ∃ ys, resultMapList f xs=ok ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons a xs ih =>
    obtain ⟨b,hb⟩ := total a (by simp)
    obtain ⟨ys,hys⟩ := ih (by intro c hc; exact total c (by simp [hc]))
    exact ⟨b::ys,by simp only [resultMapList,hb,hys,bind_ok]⟩

#print axioms resultMapList_spec
#print axioms resultMapList_success
end I3
