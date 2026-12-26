import ShortPosition
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

def RowSlots {n} (j : Script n) : ℕ → List (ℕ × ℕ) → Prop
  | _,[] => True
  | i,(r,w)::rs => (j (stageOf r).1 (stageOf r).2).pos.val = i ∧ RowSlots j (i+w) rs

def Segment (H : Bytes → Block) (x : Bytes) (stops : Stops)
    (a b : Block) (ks : List Bytes) (rs : List (ℕ × ℕ)) :=
  ∀ claims all pre post, all = pre ++ ks ++ post → ∀ j : Script all.reverse.length,
    RowSlots j pre.length rs →
    (rs.map Prod.fst).foldlM (step (history H all) j x claims stops) (value a) = some (value b)

def OneRow (H : Bytes → Block) (x : Bytes) (stops : Stops)
    (a b : Block) (ks : List Bytes) (r w : ℕ) :=
  ks.length = w ∧ ∀ claims all pre post, all = pre ++ ks ++ post →
    ∀ j : Script all.reverse.length, (j (stageOf r).1 (stageOf r).2).pos.val = pre.length →
      step (history H all) j x claims stops (value a) r = some (value b)

variable {H : Bytes → Block} {x : Bytes} {s : Stops} {a b c : Block} {ks ls : List Bytes}
    {r w : ℕ} {rs : List (ℕ × ℕ)}

theorem OneRow.cons (u : OneRow H x s a b ks r w) (v : Segment H x s b c ls rs) :
    Segment H x s a c (ks ++ ls) ((r,w)::rs) := by
  intro claims all pre post order j pos
  rw [RowSlots] at pos
  have e := u.2 claims all pre (ls ++ post) (by simp [order]) j pos.1
  simp only [List.map_cons,List.foldlM_cons,e,Option.bind_some,Option.bind_eq_bind]
  exact v claims all (pre ++ ks) post (by simp [order]) j
    (by rw [List.length_append,u.1]; exact pos.2)

theorem OneRow.last (u : OneRow H x s a b ks r w) : Segment H x s a b ks [(r,w)] := by
  intro claims all pre post order j pos
  rw [RowSlots] at pos
  simpa using u.2 claims all pre post order j pos.1

theorem Returns.same {α} {p : Plan α} {u v : α}
    (i : Returns H p u ks) (j : Returns H p v ls) : u = v ∧ ks = ls :=
  ⟨by simpa only [Result.ok.injEq] using i.1.symm.trans j.1,i.2.symm.trans j.2⟩

#print axioms OneRow.cons
#print axioms OneRow.last
#print axioms Returns.same
end
end V2.Refine
