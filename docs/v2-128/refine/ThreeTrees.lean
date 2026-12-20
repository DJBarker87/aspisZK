import OpeningLog
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open V2.Sound.RO.Exchange.Strict.Run

def merkleCalls (a b c : DataAt) (pair single : List Bytes) :=
  interleaved a b ++ pair ++ List.ofFn c ++ single

theorem three_trees {H : Bytes → Block} {p f : Slots} {xs ys : List Cell}
    {r s q : Block} {ks ts : List Bytes}
    (pair : Report H true p xs r s ks (.Ok ())) (single : Report H false f ys q q ts (.Ok ()))
    (ox : Sorted xs) (bx : Bounded xs) (oy : Sorted ys) (by' : Bounded ys)
    (x : Bytes) (len : 64472 ≤ x.length) (perm : Rows) (lines : Fin 21 → Line₁)
    (p0 : slice x 32440 (32*347) = slotBytes p false)
    (p1 : slice x 43544 (32*347) = slotBytes p true)
    (p2 : slice x 54648 (32*307) = slotBytes f false)
    (pre post : Trace) :
    let u := fun j => (line (lines j)).val
    let v := fun j => (lines j).1.val
    let a := fun j => (openingsAt x (perm j)).1
    let b := fun j => (openingsAt x (perm j)).2.1
    let c := fun j => (openingsAt x (perm j)).2.2
    let t := post ++ recorded H (merkleCalls a b c ks ts) ++ pre
    BoundLeaves H xs false u a → BoundLeaves H xs true u b → BoundLeaves H ys false v c →
    ∃ l m n, Merge t u a (value r) l ∧ Merge t u b (value s) m ∧ Merge t v c (value q) n ∧
      area x 32440 347 (siblings u l) ∧ area x 43544 347 (siblings u m) ∧
      area x 54648 307 (siblings v n) := by
  intro u v a b c t ha hb hc
  have valid := opening_valid x (by omega)
  let leaves := interleaved a b
  let prior := recorded H leaves ++ pre
  let afterPair := post ++ recorded H ts ++ recorded H (List.ofFn c)
  have fa := covers_log ha (fun j => (valid (perm j)).1) leaves pre (fun j => (logged_pair a b j).1)
  have fb := covers_log hb (fun j => (valid (perm j)).2.1) leaves pre (fun j => (logged_pair a b j).2)
  have fc := covers_log hc (fun j => (valid (perm j)).2.2) (List.ofFn c) (recorded H ks ++ prior)
    (fun j => List.mem_ofFn.mpr ⟨j,rfl⟩)
  obtain ⟨l,ma,sa⟩ := merged pair ox bx false (by simp) u a prior afterPair fa x 32440 347
    (by rw [← p0]; simp only [slice,List.length_take,List.length_drop]; omega) p0
  obtain ⟨m,mb,sb⟩ := merged pair ox bx true id u b prior afterPair fb x 43544 347
    (by rw [← p1]; simp only [slice,List.length_take,List.length_drop]; omega) p1
  obtain ⟨n,mc,sc⟩ := merged single oy by' false id v c _ post fc x 54648 307
    (by rw [← p2]; simp only [slice,List.length_take,List.length_drop]; omega) p2
  refine ⟨l,m,n,?_,?_,?_,sa,sb,sc⟩
  · simpa only [t,recorded,merkleCalls,afterPair,prior,leaves,List.reverse_append,List.map_append,
      List.append_assoc,Bool.false_eq_true,↓reduceIte] using ma
  · simpa only [t,recorded,merkleCalls,afterPair,prior,leaves,List.reverse_append,List.map_append,
      List.append_assoc,↓reduceIte] using mb
  · simpa only [t,recorded,merkleCalls,prior,leaves,List.reverse_append,List.map_append,
      List.append_assoc,Bool.false_eq_true,↓reduceIte] using mc

#print axioms three_trees
end
end V2.Refine
