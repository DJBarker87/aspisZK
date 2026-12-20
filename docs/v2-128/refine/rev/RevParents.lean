import rev.RevSweep
import OpeningReports

namespace V2.Refine.Rev
open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open V2.Refine V2.Refine.OnlineProof
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

/-- Conditions on a single tree, stated independently of the verifier's buffers. -/
structure TreeData (H : Bytes → Block) (u : Locations) (a : Layers) (root : Block)
    (slots : Slice U8) : Prop where
  parents : ∀ n < 21, ∀ i ∈ active u (n+1), a (n+1) i = value (H (joins (a n) i))
  top : a 21 0 = value root
  pad : ∃ m, bytes slots.val = siblings u a ++ List.replicate m 0

theorem tree_data {H : Bytes → Block} {t : Exchange.Trace} (ht : TraceSound H t)
    {u : Locations} {a : Layers} {root : Block} {hash : RO.Digest} {slots : Slice U8}
    {data : Fin 21 → Bytes} {x : Bytes} {start cap : ℕ}
    (merge : Merge t u data hash a) (eq : octets hash = bytes root.val)
    (slot : bytes slots.val = slice x start (32*cap)) (pad : area x start cap (siblings u a)) :
    TreeData H u a root slots := by
  refine ⟨fun n hn i hi => ht _ _ (merge.parents n hn i hi),?_,⟨_,slot.trans pad.2⟩⟩
  rw [merge.top]
  exact octets_injective (eq.trans (octets_value root).symm)

private theorem zero_bytes (xs : List U8) (l m : ℕ)
    (eq : (bytes xs).drop l = List.replicate m 0) : zeroPad (xs.drop l) := by
  have len := congrArg List.length eq
  rw [List.length_drop,bytes_length,List.length_replicate] at len
  unfold zeroPad
  apply List.map_injective_iff.mpr byte_inj
  rw [List.map_replicate,List.length_drop,len,List.map_drop]
  exact eq

private theorem tree_result {H : Bytes → Block} {d : Bool} {nodes : Slots}
    {xs : List Cell} {ks : List Bytes} {out : Answer}
    (run : Traverse H d nodes 21 xs 0 ks out) (ord : Sorted xs) (safe : Safe nodes)
    (b : Bool) {u : Locations} {a : Layers} {root : Block}
    (data : TreeData H u a root (if b then nodes.2 else nodes.1))
    (pos : positions xs = active u 0) (fit : FitsLayer xs b (a 0)) :
    ∃ ys l, out = some (ys,l) ∧ zeroPad ((if b then nodes.2.val else nodes.1.val).drop l) ∧
      ∀ y ∈ ys, y.key = 0#u32 → lane y b = value root := by
  obtain ⟨m,pad⟩ := data.pad
  have read : (slotBytes nodes b).drop 0 =
      (List.range' 0 21).flatMap (required u a) ++ List.replicate m 0 := by
    rw [List.drop_zero,← List.range_eq_range']
    cases b <;> exact pad
  obtain ⟨ys,l,e,p,f⟩ := traverse_read run ord b u a 0 pos fit _ read safe
    (fun j _ hj => data.parents j hj)
  refine ⟨ys,l,e,zero_bytes _ l m p,fun y hy key => ?_⟩
  rw [← f y hy,key]
  exact data.top

theorem report_success {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs : List Cell}
    {r q : Block} {ks : List Bytes} {res : Verdict} (rep : Report H d nodes xs r q ks res)
    (ord : Sorted xs) (safe : Safe nodes) {u : Locations} {a c : Layers}
    (pos : positions xs = active u 0) (fit : FitsLayer xs false (a 0))
    (fit' : d → FitsLayer xs true (c 0))
    (left : TreeData H u a r nodes.1) (right : d → TreeData H u c q nodes.2) :
    res = .Ok () := by
  rcases rep with ⟨short,_⟩ | ⟨y,l,run,key,_,_,_,e⟩
  · obtain ⟨_,_,bad,_⟩ := tree_result short ord safe false left pos fit
    contradiction
  obtain ⟨ys,k,h,p,f⟩ := tree_result run ord safe false left pos fit
  cases h
  have lroot : y.a = value r := f y (by simp) key
  have both : d → y.b = value q ∧ zeroPad (nodes.2.val.drop l) := by
    intro hd
    obtain ⟨zs,m,h',p',g⟩ := tree_result run ord safe true (right hd) pos (fit' hd)
    cases h'
    exact ⟨g y (by simp) key,p'⟩
  have good : ¬ (d ∧ y.b ≠ value q) := fun h => h.2 (both h.1).1
  change zeroPad (nodes.1.val.drop l) at p
  rw [e,verdict,ite_eq_right (not_not.mpr lroot),ite_eq_right good,paddingVerdict,
    ite_eq_left ⟨p,fun hd => (both hd).2⟩]

#print axioms tree_data
#print axioms report_success
end
end V2.Refine.Rev
