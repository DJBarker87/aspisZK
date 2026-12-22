import PrefixBound
import SettlementLog

noncomputable section
namespace V2.Coupling.Settlement
open Aeneas Aeneas.Std AspisV2 Refine Sound.RO Sound.RO.Exchange
open V2.Campaign.Meter
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

private def answer {α : Type} (r : Result α) : Option α := by
  classical
  exact if h : ∃ a, r = .ok a then some h.choose else none

private theorem ret {α : Type} (a : α) : answer (.ok a) = some a := by
  have h : ∃ b, Result.ok a = .ok b := ⟨a,rfl⟩
  rw [answer,dite_eq_left h,Result.ok_injective h.choose_spec |>.symm]

private theorem fail {α : Type} (e : Error) : answer (α := α) (.fail e) = none := by
  rw [answer,dite_eq_right (by simp)]

-- A failed silent instruction terminates the prefix at the preceding read.
theorem metered {α : Type} {p : Program α} {ps : List Refine.Parts} {r : Result α}
    (run : Executes p ps r) :
    ∃ reads, Trail p reads (answer r) ∧ reads.map Prod.fst = ps := by
  induction run with
  | @silent α r live =>
    rcases outcome r with h|⟨e,rfl⟩|⟨a,rfl⟩
    · contradiction
    · rw [fail]; exact ⟨[],.stop _,rfl⟩
    · rw [ret]; exact ⟨[],.silent a,rfl⟩
  | @digest p d b _ _ => rw [ret]; exact ⟨_,.hash p b,rfl⟩
  | seq _ _ a b =>
    obtain ⟨l,hl,el⟩ := a
    obtain ⟨r,hr,er⟩ := b
    rw [ret] at hl
    exact ⟨_,.seq hl hr,by rw [List.map_append,el,er]⟩
  | abort _ ih =>
    obtain ⟨l,h,e⟩ := ih
    rw [fail] at h ⊢
    exact ⟨_,.left h,e⟩
  | done _ ih =>
    obtain ⟨l,h,e⟩ := ih
    rw [ret] at h ⊢
    exact ⟨_,.done h,e⟩
  | cont _ _ a b =>
    obtain ⟨l,hl,el⟩ := a
    obtain ⟨r,hr,er⟩ := b
    rw [ret] at hl
    exact ⟨_,.cont hl hr,by rw [List.map_append,el,er]⟩
  | error _ ih =>
    obtain ⟨l,h,e⟩ := ih
    rw [fail] at h ⊢
    exact ⟨_,.cut h,e⟩

theorem count (H : MultiRho3.Hash) (c : Call) (spec : SHA (block ∘ H))
    (live : actual c ≠ .div) : (keys H c).length ≤ 1369 := by
  obtain ⟨ps,run,h⟩ := (hostCalls H c spec live _).mpr rfl
  obtain ⟨reads,tr,e⟩ := metered run
  rw [← h,List.length_map,← e,List.length_map]
  exact prefix_bound tr

#print axioms metered
#print axioms count
end V2.Coupling.Settlement
