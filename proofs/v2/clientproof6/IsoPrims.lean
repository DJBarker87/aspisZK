import IsoBase

noncomputable section
namespace V2.ClientProof.Iso
open Aeneas Aeneas.Std Result

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

universe u v w z u1 u2 u3 u4 v1 v2 v3 v4

/-! ## Equality-to-Relation Lifting Helpers (for monomorphic Std primitives) -/

theorem relResult_eq_of_eq {A : Type u} {x y : Result A} (h : x = y) :
    RelResult Eq x y := by
  subst h
  cases x with
  | div => simp [RelResult, Result.match.div]
  | ret a => simp [RelResult, Result.match.ok]
  | vis e k => simp [RelResult, Result.match.vis]

theorem relOption_eq_of_eq {A : Type u} {x y : Option A} (h : x = y) :
    RelOption Eq x y := by
  subst h; cases x <;> trivial

theorem relProd_eq_of_eq {A : Type u} {B : Type v} {x y : A × B} (h : x = y) :
    RelProd Eq Eq x y := by
  subst h; exact ⟨rfl, rfl⟩

theorem relCoreResult_eq_of_eq {T : Type u} {E : Type v} {x y : core.result.Result T E} (h : x = y) :
    RelCoreResult Eq Eq x y := by
  subst h; cases x <;> trivial

theorem relArray_eq_of_eq {A : Type u} {n : Usize} {x y : Std.Array A n} (h : x = y) :
    RelArray Eq x y := (relArray_eq_iff x y).mpr h

theorem relSlice_eq_of_eq {A : Type u} {x y : Slice A} (h : x = y) :
    RelSlice Eq x y := (relSlice_eq_iff x y).mpr h

theorem relVec_eq_of_eq {A : Type u} {x y : alloc.vec.Vec A} (h : x = y) :
    RelVec Eq x y := (relVec_eq_iff x y).mpr h

theorem relList_eq_of_eq {A : Type u} {x y : List A} (h : x = y) :
    RelList Eq x y := (relList_eq_iff x y).mpr h

theorem relRange_eq_of_eq {A : Type u} {x y : core.ops.range.Range A} (h : x = y) :
    RelRange Eq x y := by subst h; exact ⟨rfl, rfl⟩

theorem relClone_eq_refl {A : Type u} (i : core.clone.Clone A) : RelClone Eq i i :=
  ⟨fun _ _ h => by subst h; exact relResult_eq_of_eq rfl,
   fun _ _ h1 _ _ h2 => by subst h1; subst h2; exact relResult_eq_of_eq rfl⟩

theorem relCopy_eq_refl {A : Type u} (i : core.marker.Copy A) : RelCopy Eq i i :=
  relClone_eq_refl i.cloneInst

theorem relPartialEq_eq_refl {A : Type u} {B : Type v} (i : core.cmp.PartialEq A B) :
    RelPartialEq Eq Eq i i :=
  ⟨fun _ _ h1 _ _ h2 => by subst h1; subst h2; exact relResult_eq_of_eq rfl,
   fun _ _ h1 _ _ h2 => by subst h1; subst h2; exact relResult_eq_of_eq rfl⟩

theorem relEq_eq_refl {A : Type u} (i : core.cmp.Eq A) : RelEq Eq i i :=
  ⟨relPartialEq_eq_refl i.partialEqInst, fun _ _ h => by subst h; exact relResult_eq_of_eq rfl⟩

theorem relPartialOrd_eq_refl {A : Type u} {B : Type v} (i : core.cmp.PartialOrd A B) :
    RelPartialOrd Eq Eq i i :=
  ⟨relPartialEq_eq_refl i.partialEqInst,
   fun _ _ h1 _ _ h2 => by
     subst h1; subst h2
     cases h : i.partial_cmp _ _ with
     | div => simp [RelResult, Result.match.div]
     | vis e k => simp [RelResult, Result.match.vis]
     | ret o => simp [RelResult, Result.match.ok]; exact relOption_eq_of_eq rfl,
   fun _ _ h1 _ _ h2 => by subst h1; subst h2; exact relResult_eq_of_eq rfl,
   fun _ _ h1 _ _ h2 => by subst h1; subst h2; exact relResult_eq_of_eq rfl,
   fun _ _ h1 _ _ h2 => by subst h1; subst h2; exact relResult_eq_of_eq rfl,
   fun _ _ h1 _ _ h2 => by subst h1; subst h2; exact relResult_eq_of_eq rfl⟩

theorem relOrd_eq_refl {A : Type u} (i : core.cmp.Ord A) : RelOrd Eq i i :=
  ⟨relEq_eq_refl i.eqInst, relPartialOrd_eq_refl i.partialOrdInst,
   fun _ _ h1 _ _ h2 => by subst h1; subst h2; exact relResult_eq_of_eq rfl,
   fun _ _ h1 _ _ h2 => by subst h1; subst h2; exact relResult_eq_of_eq rfl,
   fun _ _ h1 _ _ h2 => by subst h1; subst h2; exact relResult_eq_of_eq rfl,
   fun _ _ h1 _ _ h2 _ _ h3 => by subst h1; subst h2; subst h3; exact relResult_eq_of_eq rfl⟩

theorem relStep_eq_refl {A : Type u} (i : core.iter.range.Step A) : RelStep Eq i i :=
  ⟨relClone_eq_refl i.cloneInst, relPartialOrd_eq_refl i.partialOrdInst,
   fun _ _ h1 _ _ h2 => by
     subst h1; subst h2
     cases h : i.steps_between _ _ with
     | div => simp [RelResult, Result.match.div]
     | vis e k => simp [RelResult, Result.match.vis]
     | ret p => simp [RelResult, Result.match.ok]; exact ⟨rfl, relOption_eq_of_eq rfl⟩,
   fun _ _ h1 _ _ h2 => by
     subst h1; subst h2
     cases h : i.forward_checked _ _ with
     | div => simp [RelResult, Result.match.div]
     | vis e k => simp [RelResult, Result.match.vis]
     | ret o => simp [RelResult, Result.match.ok]; exact relOption_eq_of_eq rfl,
   fun _ _ h1 _ _ h2 => by
     subst h1; subst h2
     cases h : i.backward_checked _ _ with
     | div => simp [RelResult, Result.match.div]
     | vis e k => simp [RelResult, Result.match.vis]
     | ret o => simp [RelResult, Result.match.ok]; exact relOption_eq_of_eq rfl⟩

theorem relDebug_eq_refl {A : Type u} (i : core.fmt.Debug A) : RelDebug Eq i i :=
  fun _ _ h1 _ _ h2 => by
    subst h1; subst h2
    cases h : i.fmt _ _ with
    | div => simp [RelResult, Result.match.div]
    | vis e k => simp [RelResult, Result.match.vis]
    | ret p => simp [RelResult, Result.match.ok]; exact ⟨relCoreResult_eq_of_eq rfl, rfl⟩

theorem rel_of_eq_refl {A : Type u} {R : A → A → Prop} (hr : ∀ x, R x x) {x y : A} (h : x = y) :
    R x y := h ▸ hr x

theorem relResult_refl {A : Type u} {R : A → A → Prop} (hr : ∀ x, R x x) (x : Result A) :
    RelResult R x x := by
  cases x with
  | div => simp [RelResult, Result.match.div]
  | vis e k => simp [RelResult, Result.match.vis]
  | ret a => simp [RelResult, Result.match.ok, hr a]

theorem relOption_refl {A : Type u} {R : A → A → Prop} (hr : ∀ x, R x x) (x : Option A) :
    RelOption R x x := by
  cases x with | none => trivial | some a => exact hr a

theorem relProd_refl {A : Type u} {B : Type v} {RA : A → A → Prop} {RB : B → B → Prop}
    (ha : ∀ x, RA x x) (hb : ∀ y, RB y y) (p : A × B) : RelProd RA RB p p :=
  ⟨ha p.1, hb p.2⟩

theorem relCoreResult_refl {T : Type u} {E : Type v} {RT : T → T → Prop} {RE : E → E → Prop}
    (ht : ∀ x, RT x x) (he : ∀ e, RE e e) (r : core.result.Result T E) : RelCoreResult RT RE r r := by
  cases r with | Ok x => exact ht x | Err e => exact he e

theorem relList_refl {A : Type u} {R : A → A → Prop} (hr : ∀ x, R x x) (l : List A) :
    RelList R l l := by
  induction l with | nil => exact List.Forall₂.nil | cons a _ ih => exact List.Forall₂.cons (hr a) ih

theorem relArray_refl {A : Type u} {n : Usize} {R : A → A → Prop} (hr : ∀ x, R x x) (a : Std.Array A n) :
    RelArray R a a := relList_refl hr a.val

theorem relSlice_refl {A : Type u} {R : A → A → Prop} (hr : ∀ x, R x x) (s : Slice A) :
    RelSlice R s s := relList_refl hr s.val

theorem relVec_refl {A : Type u} {R : A → A → Prop} (hr : ∀ x, R x x) (v : alloc.vec.Vec A) :
    RelVec R v v := relList_refl hr v.val

theorem eq_of_relArray_eq {A : Type u} {n : Usize} {a1 a2 : Std.Array A n} (h : RelArray Eq a1 a2) :
    a1 = a2 := (relArray_eq_iff a1 a2).mp h

theorem eq_of_relSlice_eq {A : Type u} {s1 s2 : Slice A} (h : RelSlice Eq s1 s2) :
    s1 = s2 := (relSlice_eq_iff s1 s2).mp h

theorem eq_of_relVec_eq {A : Type u} {v1 v2 : alloc.vec.Vec A} (h : RelVec Eq v1 v2) :
    v1 = v2 := (relVec_eq_iff v1 v2).mp h

theorem eq_of_relList_eq {A : Type u} {l1 l2 : List A} (h : RelList Eq l1 l2) :
    l1 = l2 := (relList_eq_iff l1 l2).mp h

theorem eq_of_relProd_eq {A : Type u} {B : Type v} {p1 p2 : A × B}
    {RA : A → A → Prop} {RB : B → B → Prop}
    (ha : ∀ x y, RA x y → x = y) (hb : ∀ x y, RB x y → x = y)
    (h : RelProd RA RB p1 p2) : p1 = p2 := by
  cases p1; cases p2; exact Prod.ext (ha _ _ h.1) (hb _ _ h.2)

theorem eq_of_relSlice_sub {A : Type u} {R : A → A → Prop} (hr : ∀ x y, R x y → x = y)
    {s1 s2 : Slice A} (h : RelSlice R s1 s2) : s1 = s2 := by
  apply (relSlice_eq_iff s1 s2).mp
  exact h.imp hr

theorem eq_of_relArray_sub {A : Type u} {n : Usize} {R : A → A → Prop} (hr : ∀ x y, R x y → x = y)
    {a1 a2 : Std.Array A n} (h : RelArray R a1 a2) : a1 = a2 := by
  apply (relArray_eq_iff a1 a2).mp
  exact h.imp hr

/-! ## List.Forall₂ Helpers -/

theorem listN_toList_fromList {A : Type u} : ∀ (l : List A),
    (Aeneas.Data.ListN.ListN.fromList l).toList = l
  | [] => rfl
  | a :: t => by simp [Aeneas.Data.ListN.ListN.fromList, Aeneas.Data.ListN.ListN.toList, listN_toList_fromList t]

theorem array_val_from {A : Type u} {n : Usize} (l : List A) (h : l.length = n.val) :
    (Std.Array.from l h).val = l := by
  unfold Std.Array.from Std.Array.val
  have hcast : ∀ {m : Nat} (e : l.length = m),
      (cast (congrArg (Aeneas.Data.ListN.ListN A) e) (Aeneas.Data.ListN.ListN.fromList l)).toList = l := by
    intro m e; subst e; exact listN_toList_fromList l
  exact hcast h

theorem slice_val_from {A : Type u} (l : List A) (h : l.length ≤ Usize.max) :
    (Slice.from l h).val = l :=
  listN_toList_fromList l

theorem vec_val_from {A : Type u} (l : List A) (h : l.length ≤ Usize.max) :
    (alloc.vec.Vec.from l h).val = l :=
  listN_toList_fromList l

theorem array_val_to_slice {A : Type u} {n : Usize} (a : Std.Array A n) :
    (Std.Array.to_slice a).val = a.val :=
  slice_val_from _ _

theorem relList_append {A1 : Type u} {A2 : Type v} {R : A1 → A2 → Prop}
    {l1 r1 : List A1} {l2 r2 : List A2} (hl : List.Forall₂ R l1 l2) (hr : List.Forall₂ R r1 r2) :
    List.Forall₂ R (l1 ++ r1) (l2 ++ r2) := by
  induction hl with
  | nil => exact hr
  | cons ha _ ih => exact List.Forall₂.cons ha ih

theorem relList_take {A1 : Type u} {A2 : Type v} {R : A1 → A2 → Prop}
    {l1 : List A1} {l2 : List A2} (h : List.Forall₂ R l1 l2) (k : Nat) :
    List.Forall₂ R (l1.take k) (l2.take k) := by
  induction h generalizing k with
  | nil => simp
  | cons ha _ ih =>
    cases k with
    | zero => simp
    | succ k' => exact List.Forall₂.cons ha (ih k')

theorem relList_drop {A1 : Type u} {A2 : Type v} {R : A1 → A2 → Prop}
    {l1 : List A1} {l2 : List A2} (h : List.Forall₂ R l1 l2) (k : Nat) :
    List.Forall₂ R (l1.drop k) (l2.drop k) := by
  induction h generalizing k with
  | nil => simp
  | cons ha ht ih =>
    cases k with
    | zero => exact List.Forall₂.cons ha ht
    | succ k' => exact ih k'

theorem relList_slice {A1 : Type u} {A2 : Type v} {R : A1 → A2 → Prop}
    {l1 : List A1} {l2 : List A2} (h : List.Forall₂ R l1 l2) (i j : Nat) :
    List.Forall₂ R (l1.slice i j) (l2.slice i j) := by
  simp only [List.slice]
  exact relList_take (relList_drop h i) (j - i)

theorem relList_set {A1 : Type u} {A2 : Type v} {R : A1 → A2 → Prop}
    {l1 : List A1} {l2 : List A2} (h : List.Forall₂ R l1 l2) (i : Nat)
    {x1 : A1} {x2 : A2} (hx : R x1 x2) :
    List.Forall₂ R (l1.set i x1) (l2.set i x2) := by
  induction h generalizing i with
  | nil => simp
  | cons ha ht ih =>
    cases i with
    | zero => exact List.Forall₂.cons hx ht
    | succ i' => exact List.Forall₂.cons ha (ih i')

theorem relList_getElem? {A1 : Type u} {A2 : Type v} {R : A1 → A2 → Prop}
    {l1 : List A1} {l2 : List A2} (h : List.Forall₂ R l1 l2) (i : Nat) :
    RelOption R l1[i]? l2[i]? := by
  induction h generalizing i with
  | nil => trivial
  | cons ha _ ih =>
    cases i with
    | zero => exact ha
    | succ i' => exact ih i'

theorem relList_getElem {A1 : Type u} {A2 : Type v} {R : A1 → A2 → Prop}
    {l1 : List A1} {l2 : List A2} (h : List.Forall₂ R l1 l2) (i : Nat)
    (h1 : i < l1.length) (h2 : i < l2.length) :
    R l1[i] l2[i] := by
  have hopt := relList_getElem? h i
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hopt
  exact hopt

theorem relList_replicate {A1 : Type u} {A2 : Type v} {R : A1 → A2 → Prop}
    (n : Nat) {x1 : A1} {x2 : A2} (hx : R x1 x2) :
    List.Forall₂ R (List.replicate n x1) (List.replicate n x2) := by
  induction n with
  | zero => exact List.Forall₂.nil
  | succ n' ih => exact List.Forall₂.cons hx ih

theorem relList_setSlice! {A1 : Type u} {A2 : Type v} {R : A1 → A2 → Prop}
    {l1 s1 : List A1} {l2 s2 : List A2}
    (hl : List.Forall₂ R l1 l2) (hs : List.Forall₂ R s1 s2) (i : Nat) :
    List.Forall₂ R (l1.setSlice! i s1) (l2.setSlice! i s2) := by
  unfold List.setSlice!
  rw [hl.length_eq, hs.length_eq]
  exact relList_append (relList_append (relList_take hl i) (relList_take hs _)) (relList_drop hl _)

theorem relList_mapM_with_length {A1 : Type u} {A2 : Type v} {B1 : Type w} {B2 : Type z}
    {RA : A1 → A2 → Prop} {RB : B1 → B2 → Prop}
    {f1 : A1 → Result B1} {f2 : A2 → Result B2}
    (hf : ∀ x1 x2, RA x1 x2 → RelResult RB (f1 x1) (f2 x2))
    {l1 : List A1} {l2 : List A2} (hl : List.Forall₂ RA l1 l2) :
    RelResult (fun a b => List.Forall₂ RB a.val b.val)
      (List.mapM_with_length f1 l1) (List.mapM_with_length f2 l2) := by
  induction hl with
  | nil =>
    simp only [List.mapM_with_length, pure_tc_eq]
    exact relResult_ok List.Forall₂.nil
  | cons ha _ ih =>
    simp only [List.mapM_with_length, bind_tc_eq, pure_tc_eq]
    apply relResult_bind ih
    intro t1 t2 ht
    apply relResult_bind (hf _ _ ha)
    intro y1 y2 hy
    exact relResult_ok (List.Forall₂.cons hy ht)

theorem relList_clone {A1 : Type u} {A2 : Type v} {R : A1 → A2 → Prop}
    {f1 : A1 → Result A1} {f2 : A2 → Result A2}
    (hf : ∀ x1 x2, R x1 x2 → RelResult R (f1 x1) (f2 x2))
    {l1 : List A1} {l2 : List A2} (hl : List.Forall₂ R l1 l2) :
    RelResult (fun a b => List.Forall₂ R a.val b.val) (List.clone f1 l1) (List.clone f2 l2) :=
  relList_mapM_with_length hf hl

theorem relList_resize {A1 : Type u} {A2 : Type v} {R : A1 → A2 → Prop}
    {l1 : List A1} {l2 : List A2} (hl : List.Forall₂ R l1 l2)
    (n : Nat) {x1 : A1} {x2 : A2} (hx : R x1 x2) :
    List.Forall₂ R (List.resize l1 n x1) (List.resize l2 n x2) := by
  unfold List.resize
  rw [hl.length_eq]
  exact relList_append (relList_take hl n) (relList_replicate _ hx)

theorem relList_allM {A1 : Type u} {A2 : Type v} {R : A1 → A2 → Prop}
    {p1 : A1 → Result Bool} {p2 : A2 → Result Bool}
    (hp : ∀ x1 x2, R x1 x2 → RelResult Eq (p1 x1) (p2 x2))
    {l1 : List A1} {l2 : List A2} (hl : List.Forall₂ R l1 l2) :
    RelResult Eq (List.allM p1 l1) (List.allM p2 l2) := by
  induction hl with
  | nil => simp only [List.allM, pure_tc_eq]; exact relResult_ok rfl
  | cons ha _ ih =>
    simp only [List.allM, bind_tc_eq, pure_tc_eq]
    apply relResult_bind (hp _ _ ha)
    intro b1 b2 hb; subst hb
    cases b1 with
    | false => exact relResult_ok rfl
    | true => exact ih

theorem relList_zip {A1 : Type u} {A2 : Type v} {B1 : Type w} {B2 : Type z}
    {RA : A1 → A2 → Prop} {RB : B1 → B2 → Prop}
    {l1 : List A1} {l2 : List A2} (hl : List.Forall₂ RA l1 l2)
    {r1 : List B1} {r2 : List B2} (hr : List.Forall₂ RB r1 r2) :
    List.Forall₂ (RelProd RA RB) (List.zip l1 r1) (List.zip l2 r2) := by
  induction hl generalizing r1 r2 with
  | nil => simp
  | cons ha _ ih =>
    cases hr with
    | nil => simp
    | cons hb hr' => exact List.Forall₂.cons ⟨ha, hb⟩ (ih hr')

theorem relList_toChunksExact {T1 : Type u} {T2 : Type v} {RT : T1 → T2 → Prop}
    (n : Nat) (hn : 0 < n) :
    ∀ (l1 : List T1) (l2 : List T2), List.Forall₂ RT l1 l2 →
      RelProd (List.Forall₂ (List.Forall₂ RT)) (List.Forall₂ RT)
        (List.toChunksExact n hn l1) (List.toChunksExact n hn l2) := by
  intro l1 l2 hl
  induction hlen : l1.length using Nat.strong_induction_on generalizing l1 l2 with
  | _ k ih =>
    have hl2 : l2.length = k := hlen ▸ hl.length_eq.symm
    conv_lhs => rw [List.toChunksExact]
    conv_rhs => rw [List.toChunksExact]
    by_cases hlt : l1.length < n
    · have hlt2 : l2.length < n := by omega
      simp only [hlt, hlt2, _root_.dite_true]
      exact ⟨List.Forall₂.nil, hl⟩
    · have hlt2 : ¬l2.length < n := by omega
      simp only [hlt, hlt2, _root_.dite_false]
      have hdrop := relList_drop hl n
      have hdlen : (l1.drop n).length < k := by simp [List.length_drop]; omega
      have hrec := ih _ hdlen _ _ hdrop rfl
      exact ⟨List.Forall₂.cons (relList_take hl n) hrec.1, hrec.2⟩

/-! ## Core Constructors & Combinators -/

theorem rel_Prod_mk (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop)
    (B1 : Type w) (B2 : Type z) (RB : B1 → B2 → Prop)
    (a1 : A1) (a2 : A2) (ha : RA a1 a2) (b1 : B1) (b2 : B2) (hb : RB b1 b2) :
    RelProd RA RB (a1, b1) (a2, b2) := ⟨ha, hb⟩

theorem rel_Option_none (A1 : Type u) (A2 : Type v) (R : A1 → A2 → Prop) :
    RelOption R none none := trivial

theorem rel_Option_some (A1 : Type u) (A2 : Type v) (R : A1 → A2 → Prop)
    (a1 : A1) (a2 : A2) (ha : R a1 a2) :
    RelOption R (some a1) (some a2) := ha

theorem rel_List_nil (A1 : Type u) (A2 : Type v) (R : A1 → A2 → Prop) :
    RelList R [] [] := List.Forall₂.nil

theorem rel_List_cons (A1 : Type u) (A2 : Type v) (R : A1 → A2 → Prop)
    (a1 : A1) (a2 : A2) (ha : R a1 a2) (t1 : List A1) (t2 : List A2) (ht : RelList R t1 t2) :
    RelList R (a1 :: t1) (a2 :: t2) := List.Forall₂.cons ha ht

theorem rel_CoreResult_Ok (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (E1 : Type w) (E2 : Type z) (RE : E1 → E2 → Prop)
    (a1 : T1) (a2 : T2) (ha : RT a1 a2) :
    RelCoreResult RT RE (.Ok a1) (.Ok a2) := ha

theorem rel_CoreResult_Err (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (E1 : Type w) (E2 : Type z) (RE : E1 → E2 → Prop)
    (e1 : E1) (e2 : E2) (he : RE e1 e2) :
    RelCoreResult RT RE (.Err e1) (.Err e2) := he

theorem rel_CoreCF_Break (B1 : Type u) (B2 : Type v) (RB : B1 → B2 → Prop)
    (C1 : Type w) (C2 : Type z) (RC : C1 → C2 → Prop)
    (b1 : B1) (b2 : B2) (hb : RB b1 b2) :
    RelCoreCF RB RC (.Break b1) (.Break b2) := hb

theorem rel_CoreCF_Continue (B1 : Type u) (B2 : Type v) (RB : B1 → B2 → Prop)
    (C1 : Type w) (C2 : Type z) (RC : C1 → C2 → Prop)
    (c1 : C1) (c2 : C2) (hc : RC c1 c2) :
    RelCoreCF RB RC (.Continue c1) (.Continue c2) := hc

theorem rel_LoopCF_cont (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop)
    (B1 : Type w) (B2 : Type z) (RB : B1 → B2 → Prop)
    (a1 : A1) (a2 : A2) (ha : RA a1 a2) :
    RelLoopCF RA RB (.cont a1) (.cont a2) := ha

theorem rel_LoopCF_done (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop)
    (B1 : Type w) (B2 : Type z) (RB : B1 → B2 → Prop)
    (b1 : B1) (b2 : B2) (hb : RB b1 b2) :
    RelLoopCF RA RB (.done b1) (.done b2) := hb

theorem rel_Range_mk (A1 : Type u) (A2 : Type v) (R : A1 → A2 → Prop)
    (s1 : A1) (s2 : A2) (hs : R s1 s2) (e1 : A1) (e2 : A2) (he : R e1 e2) :
    RelRange R ⟨s1, e1⟩ ⟨s2, e2⟩ := ⟨hs, he⟩

theorem rel_RangeFrom_mk (A1 : Type u) (A2 : Type v) (R : A1 → A2 → Prop)
    (s1 : A1) (s2 : A2) (hs : R s1 s2) :
    RelRangeFrom R ⟨s1⟩ ⟨s2⟩ := hs

theorem rel_RangeTo_mk (A1 : Type u) (A2 : Type v) (R : A1 → A2 → Prop)
    (e1 : A1) (e2 : A2) (he : R e1 e2) :
    RelRangeTo R ⟨e1⟩ ⟨e2⟩ := he

theorem rel_Result_ok (A1 : Type u) (A2 : Type v) (R : A1 → A2 → Prop)
    (a1 : A1) (a2 : A2) (ha : R a1 a2) :
    RelResult R (Result.ok a1) (Result.ok a2) := relResult_ok ha

theorem rel_Result_fail (A1 : Type u) (A2 : Type v) (R : A1 → A2 → Prop)
    (e1 e2 : Error) (he : e1 = e2) :
    RelResult R (Result.fail e1) (Result.fail e2) := by
  subst he; simp [RelResult, Result.fail, Result.match.vis]

theorem rel_lift (A1 : Type u) (A2 : Type v) (R : A1 → A2 → Prop)
    (a1 : A1) (a2 : A2) (ha : R a1 a2) :
    RelResult R (lift a1) (lift a2) := relResult_lift ha

theorem rel_bind (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop)
    (B1 : Type w) (B2 : Type z) (RB : B1 → B2 → Prop)
    (x1 : Result A1) (x2 : Result A2) (hx : RelResult RA x1 x2)
    (k1 : A1 → Result B1) (k2 : A2 → Result B2)
    (hk : ∀ a1 a2, RA a1 a2 → RelResult RB (k1 a1) (k2 a2)) :
    RelResult RB (Std.bind x1 k1) (Std.bind x2 k2) := relResult_bind hx hk

theorem rel_loop (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop)
    (B1 : Type w) (B2 : Type z) (RB : B1 → B2 → Prop)
    (b1 : A1 → Result (ControlFlow A1 B1)) (b2 : A2 → Result (ControlFlow A2 B2))
    (hb : ∀ a1 a2, RA a1 a2 → RelResult (RelLoopCF RA RB) (b1 a1) (b2 a2))
    (a1 : A1) (a2 : A2) (ha : RA a1 a2) :
    RelResult RB (loop b1 a1) (loop b2 a2) := relResult_loop RA RB b1 b2 hb ha

theorem rel_uncurry_prim (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop)
    (B1 : Type w) (B2 : Type z) (RB : B1 → B2 → Prop)
    (C1 : Sort u1) (C2 : Sort u2) (RC : C1 → C2 → Prop)
    (f1 : A1 → B1 → C1) (f2 : A2 → B2 → C2)
    (hf : ∀ a1 a2, RA a1 a2 → ∀ b1 b2, RB b1 b2 → RC (f1 a1 b1) (f2 a2 b2))
    (p1 : A1 × B1) (p2 : A2 × B2) (hp : RelProd RA RB p1 p2) :
    RC (uncurry f1 p1) (uncurry f2 p2) := rel_uncurry hf hp

/-! ## Array Primitives -/

theorem rel_Array_empty (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop) :
    RelArray RA (Std.Array.empty A1) (Std.Array.empty A2) := List.Forall₂.nil

theorem rel_Array_make (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop)
    (n1 n2 : Usize) (_ : n1 = n2)
    (l1 : List A1) (l2 : List A2) (hl : RelList RA l1 l2)
    (h1 : l1.length = n1.val) (h2 : l2.length = n2.val) :
    RelArray RA (Std.Array.make n1 l1 h1) (Std.Array.make n2 l2 h2) := by
  show List.Forall₂ RA (Std.Array.make n1 l1 h1).val (Std.Array.make n2 l2 h2).val
  simp only [Std.Array.make, array_val_from]; exact hl

theorem rel_Array_repeat (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop)
    (n1 n2 : Usize) (hn : n1 = n2)
    (x1 : A1) (x2 : A2) (hx : RA x1 x2) :
    RelArray RA (Std.Array.repeat n1 x1) (Std.Array.repeat n2 x2) := by
  subst hn
  show List.Forall₂ RA (Std.Array.repeat n1 x1).val (Std.Array.repeat n1 x2).val
  simp only [Std.Array.repeat, array_val_from]
  exact relList_replicate n1.val hx

theorem rel_Array_to_slice (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop)
    (n1 n2 : Usize) (_ : n1 = n2)
    (a1 : Std.Array A1 n1) (a2 : Std.Array A2 n2) (ha : RelArray RA a1 a2) :
    RelSlice RA (Std.Array.to_slice a1) (Std.Array.to_slice a2) := by
  show List.Forall₂ RA (Std.Array.to_slice a1).val (Std.Array.to_slice a2).val
  simp only [array_val_to_slice]; exact ha

theorem rel_Array_to_slice_mut (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop)
    (n1 n2 : Usize) (hn : n1 = n2)
    (a1 : Std.Array A1 n1) (a2 : Std.Array A2 n2) (ha : RelArray RA a1 a2) :
    RelProd (RelSlice RA) (fun b1 b2 => ∀ s1 s2, RelSlice RA s1 s2 → RelArray RA (b1 s1) (b2 s2))
      (Std.Array.to_slice_mut a1) (Std.Array.to_slice_mut a2) := by
  subst hn
  refine ⟨rel_Array_to_slice A1 A2 RA n1 n1 rfl a1 a2 ha, fun s1 s2 hs => ?_⟩
  show List.Forall₂ RA (Std.Array.from_slice a1 s1).val (Std.Array.from_slice a2 s2).val
  unfold Std.Array.from_slice
  have hlen : s1.val.length = s2.val.length := hs.length_eq
  by_cases h : s1.val.length = n1.val
  · have h2 : s2.val.length = n1.val := hlen ▸ h
    simp only [h, h2, _root_.dite_true, array_val_from]
    exact hs
  · have h2 : s2.val.length ≠ n1.val := hlen ▸ h
    simp only [h, h2, _root_.dite_false]
    exact ha

theorem rel_Array_index_usize (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop)
    (n1 n2 : Usize) (_ : n1 = n2)
    (a1 : Std.Array A1 n1) (a2 : Std.Array A2 n2) (ha : RelArray RA a1 a2)
    (i1 i2 : Usize) (hi : i1 = i2) :
    RelResult RA (Std.Array.index_usize a1 i1) (Std.Array.index_usize a2 i2) := by
  subst hi
  have hopt := relList_getElem? ha i1.val
  unfold Std.Array.index_usize
  change RelResult RA (match a1.val[i1.val]? with | none => fail .arrayOutOfBounds | some x => ok x)
    (match a2.val[i1.val]? with | none => fail .arrayOutOfBounds | some x => ok x)
  cases h1 : a1.val[i1.val]? <;> cases h2 : a2.val[i1.val]? <;> rw [h1, h2] at hopt
  · simp [RelResult, Result.fail, Result.match.vis]
  · cases hopt
  · cases hopt
  · exact relResult_ok hopt

theorem rel_Array_update (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop)
    (n1 n2 : Usize) (_ : n1 = n2)
    (a1 : Std.Array A1 n1) (a2 : Std.Array A2 n2) (ha : RelArray RA a1 a2)
    (i1 i2 : Usize) (hi : i1 = i2)
    (x1 : A1) (x2 : A2) (hx : RA x1 x2) :
    RelResult (RelArray RA) (Std.Array.update a1 i1 x1) (Std.Array.update a2 i2 x2) := by
  subst hi
  have hopt := relList_getElem? ha i1.val
  unfold Std.Array.update
  change RelResult (RelArray RA)
    (match a1.val[i1.val]? with | none => fail .arrayOutOfBounds | some _ => ok (Std.Array.from (a1.val.set i1.val x1) _))
    (match a2.val[i1.val]? with | none => fail .arrayOutOfBounds | some _ => ok (Std.Array.from (a2.val.set i1.val x2) _))
  cases h1 : a1.val[i1.val]? <;> cases h2 : a2.val[i1.val]? <;> rw [h1, h2] at hopt
  · simp [RelResult, Result.fail, Result.match.vis]
  · cases hopt
  · cases hopt
  · apply relResult_ok
    show List.Forall₂ RA (Std.Array.from (a1.val.set i1.val x1) _).val (Std.Array.from (a2.val.set i1.val x2) _).val
    simp only [array_val_from]
    exact relList_set ha i1.val hx

theorem rel_Array_index_mut_usize (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop)
    (n1 n2 : Usize) (hn : n1 = n2)
    (a1 : Std.Array A1 n1) (a2 : Std.Array A2 n2) (ha : RelArray RA a1 a2)
    (i1 i2 : Usize) (hi : i1 = i2) :
    RelResult (RelProd RA (fun b1 b2 => ∀ x1 x2, RA x1 x2 → RelArray RA (b1 x1) (b2 x2)))
      (Std.Array.index_mut_usize a1 i1) (Std.Array.index_mut_usize a2 i2) := by
  subst hi
  unfold Std.Array.index_mut_usize
  simp only [bind_tc_eq]
  apply relResult_bind (rel_Array_index_usize A1 A2 RA n1 n2 hn a1 a2 ha i1 i1 rfl)
  intro x1 x2 hx
  apply relResult_ok
  refine ⟨hx, fun y1 y2 hy => ?_⟩
  show List.Forall₂ RA (Std.Array.set a1 i1 y1).val (Std.Array.set a2 i1 y2).val
  simp only [Std.Array.set, array_val_from]
  exact relList_set ha i1.val hy

theorem rel_core_array_CloneArray_clone (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (n1 n2 : Usize) (hn : n1 = n2)
    (c1 : core.clone.Clone T1) (c2 : core.clone.Clone T2) (hc : RelClone RT c1 c2)
    (a1 : Std.Array T1 n1) (a2 : Std.Array T2 n2) (ha : RelArray RT a1 a2) :
    RelResult (RelArray RT) (core.array.CloneArray.clone c1 a1) (core.array.CloneArray.clone c2 a2) := by
  subst hn
  unfold core.array.CloneArray.clone
  apply relResult_bind (relList_clone hc.1 ha)
  intro s1 s2 hs
  apply relResult_ok
  show List.Forall₂ RT (Std.Array.from s1.val _).val (Std.Array.from s2.val _).val
  simp only [array_val_from]
  exact hs

theorem rel_TryFromArrayCopySlice (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (n1 n2 : Usize) (hn : n1 = n2)
    (_ : core.marker.Copy T1) (_ : core.marker.Copy T2) (_ : RelCopy RT ‹_› ‹_›)
    (s1 : Slice T1) (s2 : Slice T2) (hs : RelSlice RT s1 s2) :
    RelResult (RelCoreResult (RelArray RT) Eq)
      (core.array.TryFromArrayCopySlice.try_from n1 ‹_› s1)
      (core.array.TryFromArrayCopySlice.try_from n2 ‹_› s2) := by
  subst hn
  have hlen : s1.val.length = s2.val.length := hs.length_eq
  unfold core.array.TryFromArrayCopySlice.try_from
  apply rel_dite _ (by simp [hlen])
  · intro _ _
    apply relResult_ok
    show List.Forall₂ RT (Std.Array.from s1.val _).val (Std.Array.from s2.val _).val
    simp only [array_val_from]
    exact hs
  · intro _ _
    exact relResult_ok rfl

theorem rel_TryFromSharedArraySlice (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (n1 n2 : Usize) (hn : n1 = n2)
    (s1 : Slice T1) (s2 : Slice T2) (hs : RelSlice RT s1 s2) :
    RelResult (RelCoreResult (RelArray RT) Eq)
      (core.array.TryFromSharedArraySlice.try_from n1 s1)
      (core.array.TryFromSharedArraySlice.try_from n2 s2) := by
  subst hn
  have hlen : s1.len = s2.len := UScalar.eq_of_val_eq (by simpa [Slice.len] using hs.length_eq)
  unfold core.array.TryFromSharedArraySlice.try_from
  apply rel_dite _ (by rw [hlen])
  · intro _ _
    apply relResult_ok
    show List.Forall₂ RT (Std.Array.from s1.val _).val (Std.Array.from s2.val _).val
    simp only [array_val_from]
    exact hs
  · intro _ _
    exact relResult_ok rfl

theorem rel_TryFromMutArraySlice (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (n1 n2 : Usize) (hn : n1 = n2)
    (s1 : Slice T1) (s2 : Slice T2) (hs : RelSlice RT s1 s2) :
    RelResult (RelProd (RelCoreResult (RelArray RT) Eq)
        (fun b1 b2 => ∀ r1 r2, RelCoreResult (RelArray RT) Eq r1 r2 → RelSlice RT (b1 r1) (b2 r2)))
      (core.array.TryFromMutArraySlice.try_from n1 s1)
      (core.array.TryFromMutArraySlice.try_from n2 s2) := by
  subst hn
  have hlen : s1.len = s2.len := UScalar.eq_of_val_eq (by simpa [Slice.len] using hs.length_eq)
  have hlen' : s1.length = s2.length := hs.length_eq
  unfold core.array.TryFromMutArraySlice.try_from
  apply rel_dite _ (by rw [hlen])
  · intro _ _
    apply relResult_ok
    refine ⟨?_, fun r1 r2 hr => ?_⟩
    · show List.Forall₂ RT (Std.Array.from s1.val _).val (Std.Array.from s2.val _).val
      simp only [array_val_from]; exact hs
    · cases r1 with
      | Ok a1 =>
        cases r2 with
        | Ok a2 =>
          have ha : a1.length = a2.length := hr.length_eq
          apply rel_ite _ (by rw [ha, hlen'])
          · show List.Forall₂ RT (Slice.from a1.val _).val (Slice.from a2.val _).val
            simp only [slice_val_from]; exact hr
          · exact hs
        | Err _ => cases hr
      | Err _ => cases r2 with | Err _ => exact hs | Ok _ => cases hr
  · intro _ _
    apply relResult_ok
    exact ⟨rfl, fun _ _ _ => hs⟩

private theorem rel_vector_ofFnM {T1 : Type u} {T2 : Type v} {F1 : Type u} {F2 : Type v}
    (RT : T1 → T2 → Prop) (RF : F1 → F2 → Prop) :
    ∀ (n : Nat)
      (g1 : Fin n → F1 → Result (T1 × F1)) (g2 : Fin n → F2 → Result (T2 × F2)),
      (∀ i f1 f2, RF f1 f2 → RelResult (RelProd RT RF) (g1 i f1) (g2 i f2)) →
      ∀ (f1 : F1) (f2 : F2), RF f1 f2 →
      RelResult (RelProd (fun v1 v2 => List.Forall₂ RT v1.toList v2.toList) RF)
        (StateT.run (m := Result) (Vector.ofFnM (m := StateT F1 Result) g1) f1)
        (StateT.run (m := Result) (Vector.ofFnM (m := StateT F2 Result) g2) f2)
  | 0, g1, g2, _, f1, f2, hf => by
    rw [Vector.ofFnM_zero, Vector.ofFnM_zero]
    exact relResult_ok ⟨List.Forall₂.nil, hf⟩
  | n + 1, g1, g2, hg, f1, f2, hf => by
    rw [Vector.ofFnM_succ, Vector.ofFnM_succ]
    simp only [StateT.run_bind, StateT.run_pure, bind_tc_eq]
    have ih := rel_vector_ofFnM RT RF n (fun i => g1 i.castSucc) (fun i => g2 i.castSucc)
      (fun i => hg i.castSucc) f1 f2 hf
    apply relResult_bind ih
    intro p1 p2 hp
    apply relResult_bind (hg (Fin.last n) p1.2 p2.2 hp.2)
    intro q1 q2 hq
    apply relResult_ok
    refine ⟨?_, hq.2⟩
    simp only [Vector.toList_push]
    exact relList_append hp.1 (List.Forall₂.cons hq.1 List.Forall₂.nil)

theorem rel_core_array_from_fn (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (F1 : Type u) (F2 : Type v) (RF : F1 → F2 → Prop)
    (n1 n2 : Usize) (hn : n1 = n2)
    (inst1 : core.ops.function.FnMut F1 Usize T1) (inst2 : core.ops.function.FnMut F2 Usize T2)
    (hinst : RelFnMut RF Eq RT inst1 inst2)
    (f1 : F1) (f2 : F2) (hf : RF f1 f2) :
    RelResult (RelArray RT) (core.array.from_fn n1 inst1 f1) (core.array.from_fn n2 inst2 f2) := by
  subst hn
  unfold core.array.from_fn
  simp only [bind_tc_eq]
  have hvec := rel_vector_ofFnM RT RF n1.val
    (fun i g => inst1.call_mut g (@UScalar.ofNatCore UScalarTy.Usize i.val (Nat.lt_trans i.isLt n1.bv.isLt)))
    (fun i g => inst2.call_mut g (@UScalar.ofNatCore UScalarTy.Usize i.val (Nat.lt_trans i.isLt n1.bv.isLt)))
    (fun i g1 g2 hg => hinst.2 g1 g2 hg _ _ rfl) f1 f2 hf
  apply relResult_bind hvec
  intro p1 p2 hp
  apply relResult_ok
  show List.Forall₂ RT (Std.Array.from p1.1.toList _).val (Std.Array.from p2.1.toList _).val
  simp only [array_val_from]
  exact hp.1

theorem rel_PartialEqArray_eq (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (U1 : Type w) (U2 : Type z) (RU : U1 → U2 → Prop)
    (n1 n2 : Usize) (hn : n1 = n2)
    (i1 : core.cmp.PartialEq T1 U1) (i2 : core.cmp.PartialEq T2 U2) (hi : RelPartialEq RT RU i1 i2)
    (a1 : Std.Array T1 n1) (a2 : Std.Array T2 n2) (ha : RelArray RT a1 a2)
    (b1 : Std.Array U1 n1) (b2 : Std.Array U2 n2) (hb : RelArray RU b1 b2) :
    RelResult Eq
      (core.array.equality.PartialEqArray.eq i1 a1 b1)
      (core.array.equality.PartialEqArray.eq i2 a2 b2) := by
  subst hn
  unfold core.array.equality.PartialEqArray.eq
  have hl1 : a1.length = a2.length := ha.length_eq
  have hl2 : b1.length = b2.length := hb.length_eq
  apply rel_ite _ (by rw [hl1, hl2])
  · apply relList_allM _ (relList_zip ha hb)
    intro p1 p2 hp
    apply relResult_bind (hi.2 p1.1 p2.1 hp.1 p1.2 p2.2 hp.2)
    intro x1 x2 hx; subst hx; exact relResult_ok rfl
  · exact relResult_ok rfl

theorem rel_PartialEqArray_ne (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (U1 : Type w) (U2 : Type z) (RU : U1 → U2 → Prop)
    (n1 n2 : Usize) (hn : n1 = n2)
    (i1 : core.cmp.PartialEq T1 U1) (i2 : core.cmp.PartialEq T2 U2) (hi : RelPartialEq RT RU i1 i2)
    (a1 : Std.Array T1 n1) (a2 : Std.Array T2 n2) (ha : RelArray RT a1 a2)
    (b1 : Std.Array U1 n1) (b2 : Std.Array U2 n2) (hb : RelArray RU b1 b2) :
    RelResult Eq
      (core.array.equality.PartialEqArray.ne i1 a1 b1)
      (core.array.equality.PartialEqArray.ne i2 a2 b2) := by
  unfold core.array.equality.PartialEqArray.ne
  apply relResult_bind (rel_PartialEqArray_eq T1 T2 RT U1 U2 RU n1 n2 hn i1 i2 hi a1 a2 ha b1 b2 hb)
  intro x1 x2 hx; subst hx; exact relResult_ok rfl

/-! ## Slice Primitives -/

theorem rel_Slice_len (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop)
    (s1 : Slice A1) (s2 : Slice A2) (hs : RelSlice RA s1 s2) :
    Slice.len s1 = Slice.len s2 := by
  apply UScalar.eq_of_val_eq
  simpa [Slice.len] using hs.length_eq

theorem rel_Slice_index_usize (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop)
    (s1 : Slice A1) (s2 : Slice A2) (hs : RelSlice RA s1 s2)
    (i1 i2 : Usize) (hi : i1 = i2) :
    RelResult RA (Slice.index_usize s1 i1) (Slice.index_usize s2 i2) := by
  subst hi
  have hopt := relList_getElem? hs i1.val
  unfold Slice.index_usize
  change RelResult RA (match s1.val[i1.val]? with | none => fail .arrayOutOfBounds | some x => ok x)
    (match s2.val[i1.val]? with | none => fail .arrayOutOfBounds | some x => ok x)
  cases h1 : s1.val[i1.val]? <;> cases h2 : s2.val[i1.val]? <;> rw [h1, h2] at hopt
  · simp [RelResult, Result.fail, Result.match.vis]
  · cases hopt
  · cases hopt
  · exact relResult_ok hopt

theorem rel_Slice_update (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop)
    (s1 : Slice A1) (s2 : Slice A2) (hs : RelSlice RA s1 s2)
    (i1 i2 : Usize) (hi : i1 = i2)
    (x1 : A1) (x2 : A2) (hx : RA x1 x2) :
    RelResult (RelSlice RA) (Slice.update s1 i1 x1) (Slice.update s2 i2 x2) := by
  subst hi
  have hopt := relList_getElem? hs i1.val
  unfold Slice.update
  change RelResult (RelSlice RA)
    (match s1.val[i1.val]? with | none => fail .arrayOutOfBounds | some _ => ok (Slice.from (s1.val.set i1.val x1) _))
    (match s2.val[i1.val]? with | none => fail .arrayOutOfBounds | some _ => ok (Slice.from (s2.val.set i1.val x2) _))
  cases h1 : s1.val[i1.val]? <;> cases h2 : s2.val[i1.val]? <;> rw [h1, h2] at hopt
  · simp [RelResult, Result.fail, Result.match.vis]
  · cases hopt
  · cases hopt
  · apply relResult_ok
    show List.Forall₂ RA (Slice.from (s1.val.set i1.val x1) _).val (Slice.from (s2.val.set i1.val x2) _).val
    simp only [Slice.val, Slice.from, listN_toList_fromList]
    exact relList_set hs i1.val hx

theorem rel_Slice_into_vec (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (s1 : Slice T1) (s2 : Slice T2) (hs : RelSlice RT s1 s2) :
    RelVec RT (alloc.slice.Slice.into_vec s1) (alloc.slice.Slice.into_vec s2) := hs

theorem relSlice_clone {T1 : Type u} {T2 : Type v} {RT : T1 → T2 → Prop}
    {f1 : T1 → Result T1} {f2 : T2 → Result T2}
    (hf : ∀ x1 x2, RT x1 x2 → RelResult RT (f1 x1) (f2 x2))
    {s1 : Slice T1} {s2 : Slice T2} (hs : RelSlice RT s1 s2) :
    RelResult (RelSlice RT) (Slice.clone f1 s1) (Slice.clone f2 s2) := by
  unfold Slice.clone
  simp only [bind_tc_eq]
  apply relResult_bind (relList_clone hf hs)
  intro r1 r2 hr
  apply relResult_ok
  show List.Forall₂ RT (Slice.from r1.val _).val (Slice.from r2.val _).val
  simp only [slice_val_from]; exact hr

theorem rel_Slice_to_vec (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (c1 : core.clone.Clone T1) (c2 : core.clone.Clone T2) (hc : RelClone RT c1 c2)
    (s1 : Slice T1) (s2 : Slice T2) (hs : RelSlice RT s1 s2) :
    RelResult (RelVec RT) (alloc.slice.Slice.to_vec c1 s1) (alloc.slice.Slice.to_vec c2 s2) := by
  unfold alloc.slice.Slice.to_vec
  apply relResult_bind (relSlice_clone hc.1 hs)
  intro r1 r2 hr
  exact relResult_ok hr

theorem rel_Slice_copy_from_slice (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (_ : core.marker.Copy T1) (_ : core.marker.Copy T2) (_ : RelCopy RT ‹_› ‹_›)
    (d1 : Slice T1) (d2 : Slice T2) (hd : RelSlice RT d1 d2)
    (s1 : Slice T1) (s2 : Slice T2) (hs : RelSlice RT s1 s2) :
    RelResult (RelSlice RT)
      (core.slice.Slice.copy_from_slice ‹_› d1 s1)
      (core.slice.Slice.copy_from_slice ‹_› d2 s2) := by
  have hl1 : d1.val.length = d2.val.length := hd.length_eq
  have hl2 : s1.val.length = s2.val.length := hs.length_eq
  unfold core.slice.Slice.copy_from_slice
  apply rel_ite _ (by simp [Slice.len, hl1, hl2])
  · exact relResult_ok hs
  · simp [RelResult, Result.fail, Result.match.vis]

theorem rel_Slice_fill (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (c1 : core.clone.Clone T1) (c2 : core.clone.Clone T2) (hc : RelClone RT c1 c2)
    (s1 : Slice T1) (s2 : Slice T2) (hs : RelSlice RT s1 s2)
    (x1 : T1) (x2 : T2) (hx : RT x1 x2) :
    RelResult (RelSlice RT) (core.slice.Slice.fill c1 s1 x1) (core.slice.Slice.fill c2 s2 x2) := by
  unfold core.slice.Slice.fill
  apply relResult_bind (relList_mapM_with_length (fun _ _ _ => hc.1 x1 x2 hx) hs)
  intro r1 r2 hr
  apply relResult_ok
  show List.Forall₂ RT (Slice.from r1.val _).val (Slice.from r2.val _).val
  simp only [Slice.val, Slice.from, listN_toList_fromList]
  exact hr

theorem rel_Slice_is_empty (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (s1 : Slice T1) (s2 : Slice T2) (hs : RelSlice RT s1 s2) :
    RelResult Eq (core.slice.Slice.is_empty s1) (core.slice.Slice.is_empty s2) := by
  have hlen : s1.val.length = s2.val.length := hs.length_eq
  unfold core.slice.Slice.is_empty
  exact relResult_ok (by simp [hlen])

theorem rel_Slice_swap (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (s1 : Slice T1) (s2 : Slice T2) (hs : RelSlice RT s1 s2)
    (a1 a2 : Usize) (ha : a1 = a2) (b1 b2 : Usize) (hb : b1 = b2) :
    RelResult (RelSlice RT) (core.slice.Slice.swap s1 a1 b1) (core.slice.Slice.swap s2 a2 b2) := by
  unfold core.slice.Slice.swap
  apply relResult_bind (rel_Slice_index_usize T1 T2 RT s1 s2 hs a1 a2 ha)
  intro av1 av2 hav
  apply relResult_bind (rel_Slice_index_usize T1 T2 RT s1 s2 hs b1 b2 hb)
  intro bv1 bv2 hbv
  apply relResult_bind (rel_Slice_update T1 T2 RT s1 s2 hs a1 a2 ha bv1 bv2 hbv)
  intro t1 t2 ht
  exact rel_Slice_update T1 T2 RT t1 t2 ht b1 b2 hb av1 av2 hav

private theorem relList_map_attach_slice {T1 : Type u} {T2 : Type v} {RT : T1 → T2 → Prop}
    {l1 : List (List T1)} {l2 : List (List T2)} (hl : List.Forall₂ (List.Forall₂ RT) l1 l2)
    (p1 : ∀ c ∈ l1, c.length ≤ Usize.max) (p2 : ∀ c ∈ l2, c.length ≤ Usize.max) :
    List.Forall₂ (RelSlice RT)
      (l1.attach.map fun ⟨c, hc⟩ => Slice.from c (p1 c hc))
      (l2.attach.map fun ⟨c, hc⟩ => Slice.from c (p2 c hc)) := by
  induction hl with
  | nil => exact List.Forall₂.nil
  | cons ha _ ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    refine List.Forall₂.cons ?_ (ih (fun c hc => p1 c (List.mem_cons_of_mem _ hc))
      (fun c hc => p2 c (List.mem_cons_of_mem _ hc)))
    show List.Forall₂ RT (Slice.from _ _).val (Slice.from _ _).val
    simp only [Slice.val, Slice.from, listN_toList_fromList]
    exact ha

theorem rel_Slice_chunks_exact (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (s1 : Slice T1) (s2 : Slice T2) (hs : RelSlice RT s1 s2)
    (n1 n2 : Usize) (hn : n1 = n2) :
    RelResult (RelChunksExact RT)
      (core.slice.Slice.chunks_exact s1 n1) (core.slice.Slice.chunks_exact s2 n2) := by
  subst hn
  unfold core.slice.Slice.chunks_exact
  apply rel_dite _ Iff.rfl
  · intro hcs _
    have hch := relList_toChunksExact n1.val hcs s1.val s2.val hs
    apply relResult_ok
    refine ⟨relList_map_attach_slice hch.1 _ _, ?_⟩
    show List.Forall₂ RT (Slice.from _ _).val (Slice.from _ _).val
    simp only [Slice.val, Slice.from, listN_toList_fromList]
    exact hch.2
  · intro _ _
    simp [RelResult, Result.fail, Result.match.vis]

/-! ## Vec Primitives -/

theorem rel_Vec_with_capacity (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (n1 n2 : Usize) (_ : n1 = n2) :
    RelVec RT (alloc.vec.Vec.with_capacity T1 n1) (alloc.vec.Vec.with_capacity T2 n2) :=
  List.Forall₂.nil

theorem rel_Vec_new (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop) :
    RelVec RT (alloc.vec.Vec.new T1) (alloc.vec.Vec.new T2) :=
  List.Forall₂.nil

theorem rel_Vec_len (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (v1 : alloc.vec.Vec T1) (v2 : alloc.vec.Vec T2) (hv : RelVec RT v1 v2) :
    alloc.vec.Vec.len v1 = alloc.vec.Vec.len v2 := by
  apply UScalar.eq_of_val_eq
  simpa [alloc.vec.Vec.len] using hv.length_eq

theorem rel_Vec_deref (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (v1 : alloc.vec.Vec T1) (v2 : alloc.vec.Vec T2) (hv : RelVec RT v1 v2) :
    RelSlice RT (alloc.vec.Vec.deref v1) (alloc.vec.Vec.deref v2) := by
  unfold alloc.vec.Vec.deref
  show List.Forall₂ RT (Slice.from _ _).val (Slice.from _ _).val
  simp only [slice_val_from]; exact hv

theorem rel_Vec_deref_mut (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (v1 : alloc.vec.Vec T1) (v2 : alloc.vec.Vec T2) (hv : RelVec RT v1 v2) :
    RelProd (RelSlice RT) (fun b1 b2 => ∀ s1 s2, RelSlice RT s1 s2 → RelVec RT (b1 s1) (b2 s2))
      (alloc.vec.Vec.deref_mut v1) (alloc.vec.Vec.deref_mut v2) := by
  unfold alloc.vec.Vec.deref_mut
  exact ⟨hv, fun _ _ hs => hs⟩

theorem rel_Vec_push (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (v1 : alloc.vec.Vec T1) (v2 : alloc.vec.Vec T2) (hv : RelVec RT v1 v2)
    (x1 : T1) (x2 : T2) (hx : RT x1 x2) :
    RelResult (RelVec RT) (alloc.vec.Vec.push v1 x1) (alloc.vec.Vec.push v2 x2) := by
  have hlen : v1.val.length = v2.val.length := hv.length_eq
  unfold alloc.vec.Vec.push
  apply rel_dite (RelResult (RelVec RT)) (by rw [hlen])
  · intro _ _
    apply relResult_ok
    show List.Forall₂ RT (alloc.vec.Vec.from (v1.val.concat x1) _).val (alloc.vec.Vec.from (v2.val.concat x2) _).val
    simp only [vec_val_from, List.concat_eq_append]
    exact relList_append hv (List.Forall₂.cons hx List.Forall₂.nil)
  · intro _ _
    simp [RelResult, Result.fail, Result.match.vis]

theorem rel_Vec_extend_from_slice (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (c1 : core.clone.Clone T1) (c2 : core.clone.Clone T2) (hc : RelClone RT c1 c2)
    (v1 : alloc.vec.Vec T1) (v2 : alloc.vec.Vec T2) (hv : RelVec RT v1 v2)
    (s1 : Slice T1) (s2 : Slice T2) (hs : RelSlice RT s1 s2) :
    RelResult (RelVec RT)
      (alloc.vec.Vec.extend_from_slice c1 v1 s1) (alloc.vec.Vec.extend_from_slice c2 v2 s2) := by
  have hlen1 : v1.length = v2.length := hv.length_eq
  have hlen2 : s1.length = s2.length := hs.length_eq
  unfold alloc.vec.Vec.extend_from_slice
  apply rel_dite _ (by rw [hlen1, hlen2])
  · intro _ _
    apply relResult_bind (relList_clone hc.1 hs)
    intro r1 r2 hr
    apply relResult_ok
    show List.Forall₂ RT (alloc.vec.Vec.from (v1.val ++ r1.val) _).val (alloc.vec.Vec.from (v2.val ++ r2.val) _).val
    simp only [vec_val_from]
    exact relList_append hv hr
  · intro _ _
    simp [RelResult, Result.fail, Result.match.vis]

theorem rel_Vec_resize (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (c1 : core.clone.Clone T1) (c2 : core.clone.Clone T2) (hc : RelClone RT c1 c2)
    (v1 : alloc.vec.Vec T1) (v2 : alloc.vec.Vec T2) (hv : RelVec RT v1 v2)
    (n1 n2 : Usize) (hn : n1 = n2)
    (x1 : T1) (x2 : T2) (hx : RT x1 x2) :
    RelResult (RelVec RT)
      (alloc.vec.Vec.resize c1 v1 n1 x1) (alloc.vec.Vec.resize c2 v2 n2 x2) := by
  subst hn
  have hlen : v1.length = v2.length := hv.length_eq
  unfold alloc.vec.Vec.resize
  apply rel_ite _ (by rw [hlen])
  · apply relResult_ok
    show List.Forall₂ RT (alloc.vec.Vec.from (v1.val.resize n1.val x1) _).val
      (alloc.vec.Vec.from (v2.val.resize n1.val x2) _).val
    simp only [vec_val_from]
    exact relList_resize hv n1.val hx
  · apply relResult_bind (hc.1 x1 x2 hx)
    intro y1 y2 hy
    apply relResult_ok
    show List.Forall₂ RT (alloc.vec.Vec.from (v1.val.resize n1.val y1) _).val
      (alloc.vec.Vec.from (v2.val.resize n1.val y2) _).val
    simp only [vec_val_from]
    exact relList_resize hv n1.val hy

theorem rel_vec_from_elem (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (c1 : core.clone.Clone T1) (c2 : core.clone.Clone T2) (hc : RelClone RT c1 c2)
    (x1 : T1) (x2 : T2) (hx : RT x1 x2)
    (n1 n2 : Usize) (hn : n1 = n2) :
    RelResult (RelVec RT)
      (alloc.vec.from_elem c1 x1 n1) (alloc.vec.from_elem c2 x2 n2) := by
  subst hn
  unfold alloc.vec.from_elem
  apply relResult_bind (relList_clone hc.1 (relList_replicate n1.val hx))
  intro r1 r2 hr
  apply relResult_ok
  show List.Forall₂ RT (alloc.vec.Vec.from r1.val _).val (alloc.vec.Vec.from r2.val _).val
  simp only [vec_val_from]
  exact hr

theorem rel_CloneVec_clone (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (c1 : core.clone.Clone T1) (c2 : core.clone.Clone T2) (hc : RelClone RT c1 c2)
    (v1 : alloc.vec.Vec T1) (v2 : alloc.vec.Vec T2) (hv : RelVec RT v1 v2) :
    RelResult (RelVec RT)
      (alloc.vec.CloneVec.clone c1 v1) (alloc.vec.CloneVec.clone c2 v2) := by
  unfold alloc.vec.CloneVec.clone
  apply relResult_bind (relSlice_clone hc.1 hv)
  intro r1 r2 hr
  exact relResult_ok hr

/-! ## Iterator & SliceIndex Primitives -/

theorem rel_IteratorRange_next (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop)
    (s1 : core.iter.range.Step A1) (s2 : core.iter.range.Step A2) (hs : RelStep RA s1 s2)
    (r1 : core.ops.range.Range A1) (r2 : core.ops.range.Range A2) (hr : RelRange RA r1 r2) :
    RelResult (RelProd (RelOption RA) (RelRange RA))
      (core.iter.range.IteratorRange.next s1 r1)
      (core.iter.range.IteratorRange.next s2 r2) := by
  unfold core.iter.range.IteratorRange.next
  apply relResult_bind (hs.2.1.2.2.1 _ _ hr.1 _ _ hr.2)
  intro b1 b2 hb; subst hb
  cases b1 with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact relResult_ok ⟨trivial, hr⟩
  | true =>
    simp only [ite_true]
    apply relResult_bind (hs.1.1 _ _ hr.1)
    intro r1' r2' hr'
    apply relResult_bind (hs.2.2.2.1 _ _ hr' _ _ rfl)
    intro o1 o2 ho
    cases o1 with
    | none =>
      cases o2 with
      | none => simp [RelResult, Result.fail, Result.match.vis]
      | some _ => cases ho
    | some n1 =>
      cases o2 with
      | some n2 => exact relResult_ok ⟨hr', ⟨ho, hr.2⟩⟩
      | none => cases ho

theorem rel_IteratorChunksExact_next (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (c1 : core.slice.iter.ChunksExact T1) (c2 : core.slice.iter.ChunksExact T2)
    (hc : RelChunksExact RT c1 c2) :
    RelResult (RelProd (RelOption (RelSlice RT)) (RelChunksExact RT))
      (core.slice.iter.IteratorChunksExact.next c1)
      (core.slice.iter.IteratorChunksExact.next c2) := by
  cases c1 with | mk l1 rem1 =>
  cases c2 with | mk l2 rem2 =>
  obtain ⟨hl, hrem⟩ := hc
  cases hl with
  | nil => exact relResult_ok ⟨trivial, ⟨List.Forall₂.nil, hrem⟩⟩
  | cons ha ht => exact relResult_ok ⟨ha, ⟨ht, hrem⟩⟩

theorem rel_IteratorSliceIter_next (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (it1 : core.slice.iter.Iter T1) (it2 : core.slice.iter.Iter T2) (hit : RelIter RT it1 it2) :
    RelResult (RelProd (RelOption RT) (RelIter RT))
      (core.slice.iter.IteratorSliceIter.next it1)
      (core.slice.iter.IteratorSliceIter.next it2) := by
  cases it1 with | mk s1 i1 =>
  cases it2 with | mk s2 i2 =>
  obtain ⟨hs, hi⟩ := hit
  dsimp only at hs hi; subst hi
  have hlen : s1.val.length = s2.val.length := hs.length_eq
  unfold core.slice.iter.IteratorSliceIter.next
  apply rel_dite _ (by simp [Slice.len, hlen])
  · intro h1 h2
    apply relResult_ok
    refine ⟨?_, hs, rfl⟩
    exact relList_getElem hs i1 h1 h2
  · intro _ _
    exact relResult_ok ⟨trivial, hs, rfl⟩

theorem rel_IteratorIterMut_next (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (it1 : core.slice.iter.IterMut T1) (it2 : core.slice.iter.IterMut T2) (hit : RelIterMut RT it1 it2) :
    RelResult (RelProd (RelOption RT) (RelProd (RelIterMut RT)
        (fun b1 b2 => ∀ j1 j2, RelIterMut RT j1 j2 → ∀ o1 o2, RelOption RT o1 o2 → RelIterMut RT (b1 j1 o1) (b2 j2 o2))))
      (core.slice.iter.IteratorIterMut.next it1)
      (core.slice.iter.IteratorIterMut.next it2) := by
  cases it1 with | mk s1 i1 =>
  cases it2 with | mk s2 i2 =>
  obtain ⟨hs, hi⟩ := hit
  dsimp only at hs hi; subst hi
  have hlen : s1.val.length = s2.val.length := hs.length_eq
  unfold core.slice.iter.IteratorIterMut.next
  apply rel_dite _ (by simp [Slice.len, hlen])
  · intro h1 h2
    apply relResult_ok
    refine ⟨relList_getElem hs i1 h1 h2, ⟨hs, rfl⟩, fun j1 j2 hj o1 o2 ho => ?_⟩
    cases o1 with
    | none => cases o2 with | none => exact hj | some _ => cases ho
    | some x1 =>
      cases o2 with
      | none => cases ho
      | some x2 =>
        refine ⟨?_, hj.2⟩
        show List.Forall₂ RT (Slice.setAtNat j1.slice i1 x1).val (Slice.setAtNat j2.slice i1 x2).val
        simp only [Slice.setAtNat, Slice.val, Slice.from, listN_toList_fromList]
        exact relList_set hj.1 i1 ho
  · intro _ _
    apply relResult_ok
    exact ⟨trivial, ⟨hs, rfl⟩, fun _ _ hj _ _ _ => hj⟩

theorem rel_SharedArray_into_iter (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (n1 n2 : Usize) (hn : n1 = n2)
    (a1 : Std.Array T1 n1) (a2 : Std.Array T2 n2) (ha : RelArray RT a1 a2) :
    RelResult (RelIter RT)
      (SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter a1)
      (SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter a2) :=
  relResult_ok ⟨rel_Array_to_slice T1 T2 RT n1 n2 hn a1 a2 ha, rfl⟩

theorem rel_SharedSlice_into_iter (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (s1 : Slice T1) (s2 : Slice T2) (hs : RelSlice RT s1 s2) :
    RelResult (RelIter RT)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s1)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s2) :=
  relResult_ok ⟨hs, rfl⟩

theorem rel_MutAArray_into_iter (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (n1 n2 : Usize) (hn : n1 = n2)
    (a1 : Std.Array T1 n1) (a2 : Std.Array T2 n2) (ha : RelArray RT a1 a2) :
    RelResult (RelProd (RelIterMut RT) (fun b1 b2 => ∀ j1 j2, RelIterMut RT j1 j2 → RelArray RT (b1 j1) (b2 j2)))
      (MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter a1)
      (MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter a2) := by
  subst hn
  apply relResult_ok
  refine ⟨⟨rel_Array_to_slice T1 T2 RT n1 n1 rfl a1 a2 ha, rfl⟩, fun j1 j2 hj => ?_⟩
  exact (rel_Array_to_slice_mut T1 T2 RT n1 n1 rfl a1 a2 ha).2 j1.slice j2.slice hj.1

private theorem relList_set_opt {A1 : Type u} {A2 : Type v} {R : A1 → A2 → Prop}
    {l1 : List A1} {l2 : List A2} (h : List.Forall₂ R l1 l2) (i : Nat)
    {o1 : Option A1} {o2 : Option A2} (ho : RelOption R o1 o2) :
    List.Forall₂ R (l1.set_opt i o1) (l2.set_opt i o2) := by
  induction h generalizing i with
  | nil => simp [List.set_opt]
  | cons ha ht ih =>
    simp only [List.set_opt]
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      cases o1 <;> cases o2 <;> simp [RelOption] at ho ⊢
      · exact ⟨ha, ht⟩
      · exact ⟨ho, ht⟩
    · simp only [hi, ite_false]
      exact List.Forall₂.cons ha (ih (i - 1))

theorem rel_SliceIndexUsizeSlice (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop) :
    RelSliceIndex Eq (RelSlice RT) RT
      (core.slice.index.SliceIndexUsizeSlice T1) (core.slice.index.SliceIndexUsizeSlice T2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i1 i2 hi s1 s2 hs; subst hi
    exact relResult_ok (relList_getElem? hs i1.val)
  · intro i1 i2 hi s1 s2 hs; subst hi
    unfold core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get_mut
    apply relResult_ok
    refine ⟨relList_getElem? hs i1.val, fun o1 o2 ho => ?_⟩
    show List.Forall₂ RT (Slice.set_opt s1 i1 o1).val (Slice.set_opt s2 i1 o2).val
    simp only [Slice.set_opt, slice_val_from]
    exact relList_set_opt hs i1.val ho
  · intro _ _ _ _ _ _; simp [core.slice.index.Usize.get_unchecked, RelResult, Result.fail, Result.match.vis]
  · intro _ _ _ _ _ _; simp [core.slice.index.Usize.get_unchecked_mut, RelResult, Result.fail, Result.match.vis]
  · intro i1 i2 hi s1 s2 hs; exact rel_Slice_index_usize T1 T2 RT s1 s2 hs i1 i2 hi
  · intro i1 i2 hi s1 s2 hs; subst hi
    unfold core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index_mut Slice.index_mut_usize
    simp only [bind_tc_eq]
    apply relResult_bind (rel_Slice_index_usize T1 T2 RT s1 s2 hs i1 i1 rfl)
    intro x1 x2 hx
    apply relResult_ok
    refine ⟨hx, fun y1 y2 hy => ?_⟩
    show List.Forall₂ RT (Slice.set s1 i1 y1).val (Slice.set s2 i1 y2).val
    simp only [Slice.set, Slice.setAtNat, slice_val_from]
    exact relList_set hs i1.val hy

theorem rel_SliceIndexRangeUsizeSlice (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop) :
    RelSliceIndex (RelRange Eq) (RelSlice RT) (RelSlice RT)
      (core.slice.index.SliceIndexRangeUsizeSlice T1) (core.slice.index.SliceIndexRangeUsizeSlice T2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r1 r2 hr s1 s2 hs
    cases r1 with | mk st1 en1 => cases r2 with | mk st2 en2 =>
    obtain ⟨hst, hen⟩ := hr; dsimp only at hst hen; subst hst; subst hen
    have hlen : s1.length = s2.length := hs.length_eq
    unfold core.slice.index.SliceIndexRangeUsizeSlice core.slice.index.SliceIndexRangeUsizeSlice.get
    apply rel_ite _ (by rw [hlen])
    · apply relResult_ok
      show List.Forall₂ RT (Slice.from _ _).val (Slice.from _ _).val
      simp only [slice_val_from]
      exact relList_slice hs st1.val en1.val
    · exact relResult_ok trivial
  · intro r1 r2 hr s1 s2 hs
    cases r1 with | mk st1 en1 => cases r2 with | mk st2 en2 =>
    obtain ⟨hst, hen⟩ := hr; dsimp only at hst hen; subst hst; subst hen
    have hlen : s1.length = s2.length := hs.length_eq
    unfold core.slice.index.SliceIndexRangeUsizeSlice core.slice.index.SliceIndexRangeUsizeSlice.get_mut
    apply rel_ite _ (by rw [hlen])
    · apply relResult_ok
      refine ⟨?_, fun o1 o2 ho => ?_⟩
      · show List.Forall₂ RT (Slice.from _ _).val (Slice.from _ _).val
        simp only [slice_val_from]
        exact relList_slice hs st1.val en1.val
      · cases o1 with
        | none => cases o2 with | none => exact hs | some _ => cases ho
        | some v1 =>
          cases o2 with
          | none => cases ho
          | some v2 =>
            have hvlen : v1.length = v2.length := ho.length_eq
            apply rel_dite _ (by rw [hvlen])
            · intro _ _
              show List.Forall₂ RT (Slice.from _ _).val (Slice.from _ _).val
              simp only [slice_val_from]
              exact relList_setSlice! hs ho st1.val
            · intro _ _; exact hs
    · exact relResult_ok ⟨trivial, fun _ _ _ => hs⟩
  · intro _ _ _ _ _ _; simp [core.slice.index.SliceIndexRangeUsizeSlice.get_unchecked, RelResult, Result.fail, Result.match.vis]
  · intro _ _ _ _ _ _; simp [core.slice.index.SliceIndexRangeUsizeSlice.get_unchecked_mut, RelResult, Result.fail, Result.match.vis]
  · intro r1 r2 hr s1 s2 hs
    cases r1 with | mk st1 en1 => cases r2 with | mk st2 en2 =>
    obtain ⟨hst, hen⟩ := hr; dsimp only at hst hen; subst hst; subst hen
    have hlen : s1.length = s2.length := hs.length_eq
    unfold core.slice.index.SliceIndexRangeUsizeSlice core.slice.index.SliceIndexRangeUsizeSlice.index
    apply rel_ite _ (by rw [hlen])
    · apply relResult_ok
      show List.Forall₂ RT (Slice.from _ _).val (Slice.from _ _).val
      simp only [slice_val_from]
      exact relList_slice hs st1.val en1.val
    · simp [RelResult, Result.fail, Result.match.vis]
  · intro r1 r2 hr s1 s2 hs
    cases r1 with | mk st1 en1 => cases r2 with | mk st2 en2 =>
    obtain ⟨hst, hen⟩ := hr; dsimp only at hst hen; subst hst; subst hen
    have hlen : s1.length = s2.length := hs.length_eq
    unfold core.slice.index.SliceIndexRangeUsizeSlice core.slice.index.SliceIndexRangeUsizeSlice.index_mut
    apply rel_ite _ (by rw [hlen])
    · apply relResult_ok
      refine ⟨?_, fun v1 v2 hv => ?_⟩
      · show List.Forall₂ RT (Slice.from _ _).val (Slice.from _ _).val
        simp only [slice_val_from]
        exact relList_slice hs st1.val en1.val
      · show List.Forall₂ RT (Slice.from _ _).val (Slice.from _ _).val
        simp only [slice_val_from]
        exact relList_setSlice! hs hv st1.val
    · simp [RelResult, Result.fail, Result.match.vis]

theorem rel_SliceIndexRangeFromUsizeSlice (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop) :
    RelSliceIndex (RelRangeFrom Eq) (RelSlice RT) (RelSlice RT)
      (core.slice.index.SliceIndexRangeFromUsizeSlice T1) (core.slice.index.SliceIndexRangeFromUsizeSlice T2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r1 r2 hr s1 s2 hs
    cases r1 with | mk st1 => cases r2 with | mk st2 =>
    dsimp only [RelRangeFrom] at hr; subst hr
    have hlen : s1.length = s2.length := hs.length_eq
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice core.slice.index.SliceIndexRangeFromUsizeSlice.get
    apply rel_ite _ (by rw [hlen])
    · apply relResult_ok
      show List.Forall₂ RT (Slice.drop s1 st1).val (Slice.drop s2 st1).val
      simp only [Slice.drop, slice_val_from]
      exact relList_drop hs st1.val
    · exact relResult_ok trivial
  · intro r1 r2 hr s1 s2 hs
    cases r1 with | mk st1 => cases r2 with | mk st2 =>
    dsimp only [RelRangeFrom] at hr; subst hr
    have hlen : s1.length = s2.length := hs.length_eq
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice core.slice.index.SliceIndexRangeFromUsizeSlice.get_mut
    apply rel_ite _ (by rw [hlen])
    · apply relResult_ok
      refine ⟨?_, fun o1 o2 ho => ?_⟩
      · show List.Forall₂ RT (Slice.drop s1 st1).val (Slice.drop s2 st1).val
        simp only [Slice.drop, slice_val_from]
        exact relList_drop hs st1.val
      · cases o1 with
        | none => cases o2 with | none => exact hs | some _ => cases ho
        | some v1 =>
          cases o2 with
          | none => cases ho
          | some v2 =>
            have hvlen : v1.length = v2.length := ho.length_eq
            apply rel_dite _ (by rw [hvlen, hlen])
            · intro _ _
              show List.Forall₂ RT (Slice.from _ _).val (Slice.from _ _).val
              simp only [slice_val_from]
              exact relList_append ho (relList_drop hs st1.val)
            · intro _ _; exact hs
    · exact relResult_ok ⟨trivial, fun _ _ _ => hs⟩
  · intro _ _ _ _ _ _; simp [core.slice.index.SliceIndexRangeFromUsizeSlice.get_unchecked, RelResult, Result.fail, Result.match.vis]
  · intro _ _ _ _ _ _; simp [core.slice.index.SliceIndexRangeFromUsizeSlice.get_unchecked_mut, RelResult, Result.fail, Result.match.vis]
  · intro r1 r2 hr s1 s2 hs
    cases r1 with | mk st1 => cases r2 with | mk st2 =>
    dsimp only [RelRangeFrom] at hr; subst hr
    have hlen : s1.length = s2.length := hs.length_eq
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice core.slice.index.SliceIndexRangeFromUsizeSlice.index
    apply rel_ite _ (by rw [hlen])
    · apply relResult_ok
      show List.Forall₂ RT (Slice.drop s1 st1).val (Slice.drop s2 st1).val
      simp only [Slice.drop, slice_val_from]
      exact relList_drop hs st1.val
    · simp [RelResult, Result.fail, Result.match.vis]
  · intro r1 r2 hr s1 s2 hs
    cases r1 with | mk st1 => cases r2 with | mk st2 =>
    dsimp only [RelRangeFrom] at hr; subst hr
    have hlen : s1.length = s2.length := hs.length_eq
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
    apply rel_ite _ (by rw [hlen])
    · apply relResult_ok
      refine ⟨?_, fun v1 v2 hv => ?_⟩
      · show List.Forall₂ RT (Slice.drop s1 st1).val (Slice.drop s2 st1).val
        simp only [Slice.drop, slice_val_from]
        exact relList_drop hs st1.val
      · show List.Forall₂ RT (Slice.from _ _).val (Slice.from _ _).val
        simp only [slice_val_from]
        exact relList_setSlice! hs hv st1.val
    · simp [RelResult, Result.fail, Result.match.vis]

theorem rel_SliceIndexRangeToUsizeSlice (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop) :
    RelSliceIndex (RelRangeTo Eq) (RelSlice RT) (RelSlice RT)
      (core.slice.index.SliceIndexRangeToUsizeSlice T1) (core.slice.index.SliceIndexRangeToUsizeSlice T2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r1 r2 hr s1 s2 hs
    cases r1 with | mk en1 => cases r2 with | mk en2 =>
    dsimp only [RelRangeTo] at hr; subst hr
    have hlen : s1.length = s2.length := hs.length_eq
    unfold core.slice.index.SliceIndexRangeToUsizeSlice core.slice.index.SliceIndexRangeToUsizeSlice.get
    apply rel_ite _ (by rw [hlen])
    · apply relResult_ok
      show List.Forall₂ RT (Slice.from _ _).val (Slice.from _ _).val
      simp only [slice_val_from]
      exact relList_slice hs 0 en1.val
    · exact relResult_ok trivial
  · intro r1 r2 hr s1 s2 hs
    cases r1 with | mk en1 => cases r2 with | mk en2 =>
    dsimp only [RelRangeTo] at hr; subst hr
    have hlen : s1.length = s2.length := hs.length_eq
    unfold core.slice.index.SliceIndexRangeToUsizeSlice core.slice.index.SliceIndexRangeToUsizeSlice.get_mut
    apply rel_ite _ (by rw [hlen])
    · apply relResult_ok
      refine ⟨?_, fun o1 o2 ho => ?_⟩
      · show List.Forall₂ RT (Slice.from _ _).val (Slice.from _ _).val
        simp only [slice_val_from]
        exact relList_slice hs 0 en1.val
      · cases o1 with
        | none => cases o2 with | none => exact hs | some _ => cases ho
        | some v1 =>
          cases o2 with
          | none => cases ho
          | some v2 =>
            have hvlen : v1.length = v2.length := ho.length_eq
            apply rel_dite _ (by rw [hvlen])
            · intro _ _
              show List.Forall₂ RT (Slice.from _ _).val (Slice.from _ _).val
              simp only [slice_val_from]
              exact relList_setSlice! hs ho 0
            · intro _ _; exact hs
    · exact relResult_ok ⟨trivial, fun _ _ _ => hs⟩
  · intro _ _ _ _ _ _; simp [core.slice.index.SliceIndexRangeToUsizeSlice.get_unchecked, RelResult, Result.fail, Result.match.vis]
  · intro _ _ _ _ _ _; simp [core.slice.index.SliceIndexRangeToUsizeSlice.get_unchecked_mut, RelResult, Result.fail, Result.match.vis]
  · intro r1 r2 hr s1 s2 hs
    cases r1 with | mk en1 => cases r2 with | mk en2 =>
    dsimp only [RelRangeTo] at hr; subst hr
    have hlen : s1.length = s2.length := hs.length_eq
    unfold core.slice.index.SliceIndexRangeToUsizeSlice core.slice.index.SliceIndexRangeToUsizeSlice.index
    apply rel_ite _ (by rw [hlen])
    · apply relResult_ok
      show List.Forall₂ RT (Slice.from _ _).val (Slice.from _ _).val
      simp only [slice_val_from]
      exact relList_slice hs 0 en1.val
    · simp [RelResult, Result.fail, Result.match.vis]
  · intro r1 r2 hr s1 s2 hs
    cases r1 with | mk en1 => cases r2 with | mk en2 =>
    dsimp only [RelRangeTo] at hr; subst hr
    have hlen : s1.length = s2.length := hs.length_eq
    unfold core.slice.index.SliceIndexRangeToUsizeSlice core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
    apply rel_ite _ (by rw [hlen])
    · apply relResult_ok
      refine ⟨?_, fun v1 v2 hv => ?_⟩
      · show List.Forall₂ RT (Slice.from _ _).val (Slice.from _ _).val
        simp only [slice_val_from]
        exact relList_slice hs 0 en1.val
      · show List.Forall₂ RT (Slice.from _ _).val (Slice.from _ _).val
        simp only [slice_val_from]
        exact relList_setSlice! hs hv 0
    · simp [RelResult, Result.fail, Result.match.vis]

/-! ## Indexing, Range, Enumerate, Option, Result, Cmp, and Trait Instance Primitives -/

theorem rel_Vec_index (T1 : Type u1) (T2 : Type v1) (RT : T1 → T2 → Prop)
    (I1 : Type u2) (I2 : Type v2) (RI : I1 → I2 → Prop)
    (O1 : Type u3) (O2 : Type v3) (RO : O1 → O2 → Prop)
    (inst1 : core.slice.index.SliceIndex I1 (Slice T1) O1)
    (inst2 : core.slice.index.SliceIndex I2 (Slice T2) O2)
    (hinst : RelSliceIndex RI (RelSlice RT) RO inst1 inst2)
    (v1 : alloc.vec.Vec T1) (v2 : alloc.vec.Vec T2) (hv : RelVec RT v1 v2)
    (i1 : I1) (i2 : I2) (hi : RI i1 i2) :
    RelResult RO (alloc.vec.Vec.index inst1 v1 i1) (alloc.vec.Vec.index inst2 v2 i2) :=
  hinst.2.2.2.2.1 i1 i2 hi v1.slice v2.slice hv

theorem rel_Vec_index_mut (T1 : Type u1) (T2 : Type v1) (RT : T1 → T2 → Prop)
    (I1 : Type u2) (I2 : Type v2) (RI : I1 → I2 → Prop)
    (O1 : Type u3) (O2 : Type v3) (RO : O1 → O2 → Prop)
    (inst1 : core.slice.index.SliceIndex I1 (Slice T1) O1)
    (inst2 : core.slice.index.SliceIndex I2 (Slice T2) O2)
    (hinst : RelSliceIndex RI (RelSlice RT) RO inst1 inst2)
    (v1 : alloc.vec.Vec T1) (v2 : alloc.vec.Vec T2) (hv : RelVec RT v1 v2)
    (i1 : I1) (i2 : I2) (hi : RI i1 i2) :
    RelResult (RelProd RO (fun b1 b2 => ∀ o1 o2, RO o1 o2 → RelVec RT (b1 o1) (b2 o2)))
      (alloc.vec.Vec.index_mut inst1 v1 i1) (alloc.vec.Vec.index_mut inst2 v2 i2) := by
  unfold alloc.vec.Vec.index_mut
  simp only [bind_tc_eq, pure_tc_eq]
  apply relResult_bind (hinst.2.2.2.2.2 i1 i2 hi v1.slice v2.slice hv)
  rintro ⟨o1, b1⟩ ⟨o2, b2⟩ ⟨ho, hb⟩
  exact relResult_ok ⟨ho, fun x1 x2 hx => hb x1 x2 hx⟩

private theorem rel_Array_from_slice {T1 : Type u1} {T2 : Type v1} {RT : T1 → T2 → Prop}
    {n : Usize} {a1 : Std.Array T1 n} {a2 : Std.Array T2 n} (ha : RelArray RT a1 a2)
    {s1 : Slice T1} {s2 : Slice T2} (hs : RelSlice RT s1 s2) :
    RelArray RT (Std.Array.from_slice a1 s1) (Std.Array.from_slice a2 s2) := by
  have hlen : s1.val.length = s2.val.length := hs.length_eq
  unfold Std.Array.from_slice
  apply rel_dite _ (by rw [hlen])
  · intro _ _
    show List.Forall₂ RT (Std.Array.from s1.val _).val (Std.Array.from s2.val _).val
    simp only [array_val_from]; exact hs
  · intro _ _; exact ha

theorem rel_core_array_Array_index (T1 : Type u1) (T2 : Type v1) (RT : T1 → T2 → Prop)
    (I1 : Type u2) (I2 : Type v2) (RI : I1 → I2 → Prop)
    (O1 : Type u3) (O2 : Type v3) (RO : O1 → O2 → Prop)
    (n1 n2 : Usize) (hn : n1 = n2)
    (inst1 : core.ops.index.Index (Slice T1) I1 O1)
    (inst2 : core.ops.index.Index (Slice T2) I2 O2)
    (hinst : RelIndex (RelSlice RT) RI RO inst1 inst2)
    (a1 : Std.Array T1 n1) (a2 : Std.Array T2 n2) (ha : RelArray RT a1 a2)
    (i1 : I1) (i2 : I2) (hi : RI i1 i2) :
    RelResult RO (core.array.Array.index inst1 a1 i1) (core.array.Array.index inst2 a2 i2) := by
  subst hn
  exact hinst a1.to_slice a2.to_slice (by simpa [RelSlice, RelArray, array_val_to_slice] using ha) i1 i2 hi

theorem rel_core_array_Array_index_mut (T1 : Type u1) (T2 : Type v1) (RT : T1 → T2 → Prop)
    (I1 : Type u2) (I2 : Type v2) (RI : I1 → I2 → Prop)
    (O1 : Type u3) (O2 : Type v3) (RO : O1 → O2 → Prop)
    (n1 n2 : Usize) (hn : n1 = n2)
    (inst1 : core.ops.index.IndexMut (Slice T1) I1 O1)
    (inst2 : core.ops.index.IndexMut (Slice T2) I2 O2)
    (hinst : RelIndexMut (RelSlice RT) RI RO inst1 inst2)
    (a1 : Std.Array T1 n1) (a2 : Std.Array T2 n2) (ha : RelArray RT a1 a2)
    (i1 : I1) (i2 : I2) (hi : RI i1 i2) :
    RelResult (RelProd RO (fun b1 b2 => ∀ o1 o2, RO o1 o2 → RelArray RT (b1 o1) (b2 o2)))
      (core.array.Array.index_mut inst1 a1 i1) (core.array.Array.index_mut inst2 a2 i2) := by
  subst hn
  unfold core.array.Array.index_mut
  simp only [bind_tc_eq]
  apply relResult_bind (hinst.2 a1.to_slice a2.to_slice (by simpa [RelSlice, RelArray, array_val_to_slice] using ha) i1 i2 hi)
  rintro ⟨o1, b1⟩ ⟨o2, b2⟩ ⟨ho, hb⟩
  exact relResult_ok ⟨ho, fun x1 x2 hx => rel_Array_from_slice ha (hb x1 x2 hx)⟩

theorem rel_Slice_index (T1 : Type u1) (T2 : Type v1) (RT : T1 → T2 → Prop)
    (I1 : Type u2) (I2 : Type v2) (RI : I1 → I2 → Prop)
    (O1 : Type u3) (O2 : Type v3) (RO : O1 → O2 → Prop)
    (inst1 : core.slice.index.SliceIndex I1 (Slice T1) O1)
    (inst2 : core.slice.index.SliceIndex I2 (Slice T2) O2)
    (hinst : RelSliceIndex RI (RelSlice RT) RO inst1 inst2)
    (s1 : Slice T1) (s2 : Slice T2) (hs : RelSlice RT s1 s2)
    (i1 : I1) (i2 : I2) (hi : RI i1 i2) :
    RelResult RO (core.slice.index.Slice.index inst1 s1 i1) (core.slice.index.Slice.index inst2 s2 i2) :=
  hinst.2.2.2.2.1 i1 i2 hi s1 s2 hs

theorem rel_Slice_index_mut (T1 : Type u1) (T2 : Type v1) (RT : T1 → T2 → Prop)
    (I1 : Type u2) (I2 : Type v2) (RI : I1 → I2 → Prop)
    (O1 : Type u3) (O2 : Type v3) (RO : O1 → O2 → Prop)
    (inst1 : core.slice.index.SliceIndex I1 (Slice T1) O1)
    (inst2 : core.slice.index.SliceIndex I2 (Slice T2) O2)
    (hinst : RelSliceIndex RI (RelSlice RT) RO inst1 inst2)
    (s1 : Slice T1) (s2 : Slice T2) (hs : RelSlice RT s1 s2)
    (i1 : I1) (i2 : I2) (hi : RI i1 i2) :
    RelResult (RelProd RO (fun b1 b2 => ∀ o1 o2, RO o1 o2 → RelSlice RT (b1 o1) (b2 o2)))
      (core.slice.index.Slice.index_mut inst1 s1 i1) (core.slice.index.Slice.index_mut inst2 s2 i2) :=
  hinst.2.2.2.2.2 i1 i2 hi s1 s2 hs

theorem rel_Slice_get (T1 : Type u1) (T2 : Type v1) (RT : T1 → T2 → Prop)
    (I1 : Type u2) (I2 : Type v2) (RI : I1 → I2 → Prop)
    (O1 : Type u3) (O2 : Type v3) (RO : O1 → O2 → Prop)
    (inst1 : core.slice.index.SliceIndex I1 (Slice T1) O1)
    (inst2 : core.slice.index.SliceIndex I2 (Slice T2) O2)
    (hinst : RelSliceIndex RI (RelSlice RT) RO inst1 inst2)
    (s1 : Slice T1) (s2 : Slice T2) (hs : RelSlice RT s1 s2)
    (i1 : I1) (i2 : I2) (hi : RI i1 i2) :
    RelResult (RelOption RO) (core.slice.Slice.get inst1 s1 i1) (core.slice.Slice.get inst2 s2 i2) :=
  hinst.1 i1 i2 hi s1 s2 hs

theorem rel_IndexSlice (T1 : Type u1) (T2 : Type v1) (RT : T1 → T2 → Prop)
    (I1 : Type u2) (I2 : Type v2) (RI : I1 → I2 → Prop)
    (O1 : Type u3) (O2 : Type v3) (RO : O1 → O2 → Prop)
    (inst1 : core.slice.index.SliceIndex I1 (Slice T1) O1)
    (inst2 : core.slice.index.SliceIndex I2 (Slice T2) O2)
    (hinst : RelSliceIndex RI (RelSlice RT) RO inst1 inst2) :
    RelIndex (RelSlice RT) RI RO (core.ops.index.IndexSlice inst1) (core.ops.index.IndexSlice inst2) :=
  fun s1 s2 hs i1 i2 hi => hinst.2.2.2.2.1 i1 i2 hi s1 s2 hs

theorem rel_IndexMutSlice (T1 : Type u1) (T2 : Type v1) (RT : T1 → T2 → Prop)
    (I1 : Type u2) (I2 : Type v2) (RI : I1 → I2 → Prop)
    (O1 : Type u3) (O2 : Type v3) (RO : O1 → O2 → Prop)
    (inst1 : core.slice.index.SliceIndex I1 (Slice T1) O1)
    (inst2 : core.slice.index.SliceIndex I2 (Slice T2) O2)
    (hinst : RelSliceIndex RI (RelSlice RT) RO inst1 inst2) :
    RelIndexMut (RelSlice RT) RI RO (core.ops.index.IndexMutSlice inst1) (core.ops.index.IndexMutSlice inst2) :=
  ⟨fun s1 s2 hs i1 i2 hi => hinst.2.2.2.2.1 i1 i2 hi s1 s2 hs,
   fun s1 s2 hs i1 i2 hi => hinst.2.2.2.2.2 i1 i2 hi s1 s2 hs⟩

theorem rel_RangeInclusive_new (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop)
    (s1 : A1) (s2 : A2) (hs : RA s1 s2) (e1 : A1) (e2 : A2) (he : RA e1 e2) :
    RelResult (RelRangeInclusive RA)
      (core.ops.range.RangeInclusive.new s1 e1) (core.ops.range.RangeInclusive.new s2 e2) :=
  relResult_ok ⟨hs, he, rfl⟩

theorem rel_RangeInclusive_next (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop)
    (st1 : core.iter.range.Step A1) (st2 : core.iter.range.Step A2) (hst : RelStep RA st1 st2)
    (r1 : core.ops.range.RangeInclusive A1) (r2 : core.ops.range.RangeInclusive A2)
    (hr : RelRangeInclusive RA r1 r2) :
    RelResult (RelProd (RelOption RA) (RelRangeInclusive RA))
      (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next st1 r1)
      (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next st2 r2) := by
  rcases hr with ⟨hs, he, hex⟩
  unfold core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
  have hempty : RelResult Eq
      (core.ops.range.RangeInclusive.is_empty st1.partialOrdInst r1)
      (core.ops.range.RangeInclusive.is_empty st2.partialOrdInst r2) := by
    unfold core.ops.range.RangeInclusive.is_empty
    apply rel_ite _ (by rw [hex])
    · exact relResult_ok rfl
    · apply relResult_bind (hst.2.1.2.2.2.1 r1.start r2.start hs r1.end r2.end he)
      intro b1 b2 hb; subst hb; exact relResult_ok rfl
  apply relResult_bind hempty
  intro b1 b2 hb; subst hb
  apply rel_ite _ Iff.rfl
  · exact relResult_ok ⟨trivial, hs, he, hex⟩
  · apply relResult_bind (hst.2.1.2.2.1 r1.start r2.start hs r1.end r2.end he)
    intro b1 b2 hb; subst hb
    apply rel_ite _ Iff.rfl
    · apply relResult_bind (hst.2.2.2.1 r1.start r2.start hs 1#usize 1#usize rfl)
      intro o1 o2 ho
      cases o1 with
      | none => cases o2 with | none => exact rel_Result_fail _ _ _ _ _ rfl | some _ => cases ho
      | some n1 => cases o2 with | none => cases ho | some n2 => exact relResult_ok ⟨hs, ho, he, hex⟩
    · apply relResult_bind (hst.1.1 r1.start r2.start hs)
      intro n1 n2 hn
      exact relResult_ok ⟨hn, hs, he, rfl⟩

theorem rel_IteratorEnumerate_next (I1 : Type u1) (I2 : Type v1) (RI : I1 → I2 → Prop)
    (A1 : Type u2) (A2 : Type v2) (RA : A1 → A2 → Prop)
    (it1 : core.iter.traits.iterator.Iterator I1 A1)
    (it2 : core.iter.traits.iterator.Iterator I2 A2)
    (hit : RelIterator RI RA it1 it2)
    (e1 : core.iter.adapters.enumerate.Enumerate I1)
    (e2 : core.iter.adapters.enumerate.Enumerate I2)
    (he : RelEnumerate RI e1 e2) :
    RelResult (RelProd (RelOption (RelProd Eq RA)) (RelEnumerate RI))
      (core.iter.adapters.enumerate.IteratorEnumerate.next it1 e1)
      (core.iter.adapters.enumerate.IteratorEnumerate.next it2 e2) := by
  rcases he with ⟨hi, hc⟩
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  apply relResult_bind (hit.1 e1.iter e2.iter hi)
  rintro ⟨o1, i1'⟩ ⟨o2, i2'⟩ ⟨ho, hi'⟩
  cases o1 with
  | none => cases o2 with | none => exact relResult_ok ⟨trivial, hi', hc⟩ | some _ => cases ho
  | some a1 =>
    cases o2 with
    | none => cases ho
    | some a2 =>
      rw [hc]
      apply relResult_bind (relResult_eq_of_eq rfl)
      intro c1 c2 hc'; subst hc'
      exact relResult_ok ⟨⟨rfl, ho⟩, hi', rfl⟩

theorem rel_Iterator_enumerate_trait_default (S1 : Type u1) (S2 : Type v1) (RS : S1 → S2 → Prop)
    (A1 : Type u2) (A2 : Type v2) (RA : A1 → A2 → Prop)
    (_ : core.iter.traits.iterator.Iterator S1 A1)
    (_ : core.iter.traits.iterator.Iterator S2 A2)
    (_ : RelIterator RS RA ‹_› ‹_›)
    (s1 : S1) (s2 : S2) (hs : RS s1 s2) :
    RelResult (RelEnumerate RS)
      (core.iter.traits.iterator.Iterator.enumerate.trait_default ‹_› s1)
      (core.iter.traits.iterator.Iterator.enumerate.trait_default ‹_› s2) :=
  relResult_ok ⟨hs, rfl⟩

theorem rel_Option_expect (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (o1 : Option T1) (o2 : Option T2) (ho : RelOption RT o1 o2)
    (m1 m2 : Str) (_ : RelSlice Eq m1 m2) :
    RelResult RT (core.option.Option.expect o1 m1) (core.option.Option.expect o2 m2) := by
  cases o1 <;> cases o2
  · exact rel_Result_fail _ _ _ _ _ rfl
  · cases ho
  · cases ho
  · exact relResult_ok ho

theorem rel_Option_unwrap (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (o1 : Option T1) (o2 : Option T2) (ho : RelOption RT o1 o2) :
    RelResult RT (core.option.Option.unwrap o1) (core.option.Option.unwrap o2) := by
  cases o1 <;> cases o2
  · exact rel_Result_fail _ _ _ _ _ rfl
  · cases ho
  · cases ho
  · exact relResult_ok ho

theorem rel_Option_is_some (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (o1 : Option T1) (o2 : Option T2) (ho : RelOption RT o1 o2) :
    core.option.Option.is_some o1 = core.option.Option.is_some o2 := by
  cases o1 <;> cases o2 <;> first | rfl | cases ho

theorem rel_Option_is_none (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (o1 : Option T1) (o2 : Option T2) (ho : RelOption RT o1 o2) :
    core.option.Option.is_none o1 = core.option.Option.is_none o2 := by
  cases o1 <;> cases o2 <;> first | rfl | cases ho

theorem rel_Result_map
    (T1 : Type u1) (T2 : Type v1) (RT : T1 → T2 → Prop)
    (E1 : Type u2) (E2 : Type v2) (RE : E1 → E2 → Prop)
    (U1 : Type (max u3 u2)) (U2 : Type (max v3 v2)) (RU : U1 → U2 → Prop)
    (F1 : Type u4) (F2 : Type v4) (RF : F1 → F2 → Prop)
    (fn1 : core.ops.function.FnOnce F1 T1 U1) (fn2 : core.ops.function.FnOnce F2 T2 U2)
    (hfn : RelFnOnce RF RT RU fn1 fn2)
    (x1 : core.result.Result T1 E1) (x2 : core.result.Result T2 E2)
    (hx : RelCoreResult RT RE x1 x2)
    (f1 : F1) (f2 : F2) (hf : RF f1 f2) :
    RelResult (RelCoreResult RU RE)
      (core.result.Result.map fn1 x1 f1) (core.result.Result.map fn2 x2 f2) := by
  cases x1 <;> cases x2
  · unfold core.result.Result.map; simp only [bind_tc_eq]
    apply relResult_bind (hfn f1 f2 hf _ _ hx)
    intro y1 y2 hy; exact relResult_ok hy
  · cases hx
  · cases hx
  · exact relResult_ok hx

theorem rel_Result_map_err
    (T1 : Type u1) (T2 : Type v1) (RT : T1 → T2 → Prop)
    (E1 : Type u2) (E2 : Type v2) (RE : E1 → E2 → Prop)
    (F1 : Type (max u3 u1)) (F2 : Type (max v3 v1)) (RF : F1 → F2 → Prop)
    (O1 : Type u4) (O2 : Type v4) (RO : O1 → O2 → Prop)
    (fn1 : core.ops.function.FnOnce O1 E1 F1) (fn2 : core.ops.function.FnOnce O2 E2 F2)
    (hfn : RelFnOnce RO RE RF fn1 fn2)
    (x1 : core.result.Result T1 E1) (x2 : core.result.Result T2 E2)
    (hx : RelCoreResult RT RE x1 x2)
    (o1 : O1) (o2 : O2) (ho : RO o1 o2) :
    RelResult (RelCoreResult RT RF)
      (core.result.Result.map_err fn1 x1 o1) (core.result.Result.map_err fn2 x2 o2) := by
  cases x1 <;> cases x2
  · exact relResult_ok hx
  · cases hx
  · cases hx
  · unfold core.result.Result.map_err; simp only [bind_tc_eq]
    apply relResult_bind (hfn o1 o2 ho _ _ hx)
    intro y1 y2 hy; exact relResult_ok hy

theorem rel_Result_unwrap (T1 : Type u1) (T2 : Type v1) (RT : T1 → T2 → Prop)
    (E1 : Type u2) (E2 : Type v2) (RE : E1 → E2 → Prop)
    (d1 : core.fmt.Debug E1) (d2 : core.fmt.Debug E2) (_ : RelDebug RE d1 d2)
    (x1 : core.result.Result T1 E1) (x2 : core.result.Result T2 E2)
    (hx : RelCoreResult RT RE x1 x2) :
    RelResult RT (core.result.Result.unwrap d1 x1) (core.result.Result.unwrap d2 x2) := by
  cases x1 <;> cases x2
  · exact relResult_ok hx
  · cases hx
  · cases hx
  · exact rel_Result_fail _ _ _ _ _ rfl

theorem rel_Result_unwrap_mut (T1 : Type u1) (T2 : Type v1) (RT : T1 → T2 → Prop)
    (E1 : Type u2) (E2 : Type v2) (RE : E1 → E2 → Prop)
    (d1 : core.fmt.Debug E1) (d2 : core.fmt.Debug E2) (_ : RelDebug RE d1 d2)
    (x1 : core.result.Result T1 E1) (x2 : core.result.Result T2 E2)
    (hx : RelCoreResult RT RE x1 x2) :
    RelResult (RelProd RT (fun b1 b2 => ∀ t1 t2, RT t1 t2 → RelCoreResult RT RE (b1 t1) (b2 t2)))
      (core.result.Result.unwrap.mut d1 x1) (core.result.Result.unwrap.mut d2 x2) := by
  cases x1 <;> cases x2
  · exact relResult_ok ⟨hx, fun _ _ ht => ht⟩
  · cases hx
  · cases hx
  · exact rel_Result_fail _ _ _ _ _ rfl

theorem rel_Result_branch (T1 : Type u1) (T2 : Type v1) (RT : T1 → T2 → Prop)
    (E1 : Type u2) (E2 : Type v2) (RE : E1 → E2 → Prop)
    (x1 : core.result.Result T1 E1) (x2 : core.result.Result T2 E2)
    (hx : RelCoreResult RT RE x1 x2) :
    RelResult (RelCoreCF (RelCoreResult Eq RE) RT)
      (core.result.Result.Insts.CoreOpsTry.branch x1)
      (core.result.Result.Insts.CoreOpsTry.branch x2) := by
  cases x1 <;> cases x2
  · exact relResult_ok hx
  · cases hx
  · cases hx
  · exact relResult_ok hx

theorem rel_Result_from_residual
    (T1 : Type u1) (T2 : Type v1) (RT : T1 → T2 → Prop)
    (E1 : Type u2) (E2 : Type v2) (RE : E1 → E2 → Prop)
    (F1 : Type (max u3 u1)) (F2 : Type (max v3 v1)) (RF : F1 → F2 → Prop)
    (fr1 : core.convert.From F1 E1) (fr2 : core.convert.From F2 E2)
    (hfr : RelFrom RF RE fr1 fr2)
    (r1 : core.result.Result Never E1) (r2 : core.result.Result Never E2)
    (hr : RelCoreResult Eq RE r1 r2) :
    RelResult (RelCoreResult RT RF)
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T1 fr1 r1)
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T2 fr2 r2) := by
  cases r1 with
  | Ok n => nomatch n
  | Err e1 =>
    cases r2 with
    | Ok n => nomatch n
    | Err e2 =>
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      simp only [bind_tc_eq]
      apply relResult_bind (hfr e1 e2 hr)
      intro v1 v2 hv; exact relResult_ok hv

theorem rel_cmp_min (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (o1 : core.cmp.Ord T1) (o2 : core.cmp.Ord T2) (ho : RelOrd RT o1 o2)
    (x1 : T1) (x2 : T2) (hx : RT x1 x2) (y1 : T1) (y2 : T2) (hy : RT y1 y2) :
    RelResult RT (core.cmp.min o1 x1 y1) (core.cmp.min o2 x2 y2) :=
  ho.2.2.2.2.1 x1 x2 hx y1 y2 hy

theorem rel_Ord_min_default (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (lt1 : T1 → T1 → Result Bool) (lt2 : T2 → T2 → Result Bool)
    (hlt : ∀ a1 a2, RT a1 a2 → ∀ b1 b2, RT b1 b2 → RelResult Eq (lt1 a1 b1) (lt2 a2 b2))
    (x1 : T1) (x2 : T2) (hx : RT x1 x2) (y1 : T1) (y2 : T2) (hy : RT y1 y2) :
    RelResult RT (core.cmp.Ord.min.default lt1 x1 y1) (core.cmp.Ord.min.default lt2 x2 y2) := by
  unfold core.cmp.Ord.min.default core.cmp.Ord.min_body
  apply relResult_bind (hlt y1 y2 hy x1 x2 hx)
  intro b1 b2 hb; subst hb
  apply rel_ite _ Iff.rfl (relResult_ok hy) (relResult_ok hx)

theorem rel_PartialEq_ne_default (S1 : Type u1) (S2 : Type v1) (RS : S1 → S2 → Prop)
    (R1 : Type u2) (R2 : Type v2) (RR : R1 → R2 → Prop)
    (eq1 : S1 → R1 → Result Bool) (eq2 : S2 → R2 → Result Bool)
    (heq : ∀ a1 a2, RS a1 a2 → ∀ b1 b2, RR b1 b2 → RelResult Eq (eq1 a1 b1) (eq2 a2 b2))
    (x1 : S1) (x2 : S2) (hx : RS x1 x2) (y1 : R1) (y2 : R2) (hy : RR y1 y2) :
    RelResult Eq (core.cmp.PartialEq.ne.default eq1 x1 y1) (core.cmp.PartialEq.ne.default eq2 x2 y2) := by
  unfold core.cmp.PartialEq.ne.default
  simp only [bind_tc_eq]
  apply relResult_bind (heq x1 x2 hx y1 y2 hy)
  intro b1 b2 hb; subst hb; exact relResult_ok rfl

theorem rel_PartialEq_ne_trait_default (S1 : Type u1) (S2 : Type v1) (RS : S1 → S2 → Prop)
    (R1 : Type u2) (R2 : Type v2) (RR : R1 → R2 → Prop)
    (p1 : core.cmp.PartialEq S1 R1) (p2 : core.cmp.PartialEq S2 R2) (hp : RelPartialEq RS RR p1 p2)
    (x1 : S1) (x2 : S2) (hx : RS x1 x2) (y1 : R1) (y2 : R2) (hy : RR y1 y2) :
    RelResult Eq (core.cmp.PartialEq.ne.trait_default p1 x1 y1) (core.cmp.PartialEq.ne.trait_default p2 x2 y2) :=
  rel_PartialEq_ne_default S1 S2 RS R1 R2 RR p1.eq p2.eq hp.1 x1 x2 hx y1 y2 hy

theorem rel_PartialOrd_le_body (S1 : Type u1) (S2 : Type v1) (RS : S1 → S2 → Prop)
    (R1 : Type u2) (R2 : Type v2) (RR : R1 → R2 → Prop)
    (pc1 : S1 → R1 → Result (Option Ordering)) (pc2 : S2 → R2 → Result (Option Ordering))
    (hpc : ∀ a1 a2, RS a1 a2 → ∀ b1 b2, RR b1 b2 → RelResult (RelOption Eq) (pc1 a1 b1) (pc2 a2 b2))
    (x1 : S1) (x2 : S2) (hx : RS x1 x2) (y1 : R1) (y2 : R2) (hy : RR y1 y2) :
    RelResult Eq (core.cmp.PartialOrd.le_body pc1 x1 y1) (core.cmp.PartialOrd.le_body pc2 x2 y2) := by
  unfold core.cmp.PartialOrd.le_body; simp only [bind_tc_eq]
  apply relResult_bind (hpc x1 x2 hx y1 y2 hy)
  intro o1 o2 ho
  have heq : o1 = o2 := by cases o1 <;> cases o2 <;> first | rfl | (cases ho; try rfl)
  subst heq; exact relResult_ok rfl

theorem rel_PartialOrd_gt_body (S1 : Type u1) (S2 : Type v1) (RS : S1 → S2 → Prop)
    (R1 : Type u2) (R2 : Type v2) (RR : R1 → R2 → Prop)
    (pc1 : S1 → R1 → Result (Option Ordering)) (pc2 : S2 → R2 → Result (Option Ordering))
    (hpc : ∀ a1 a2, RS a1 a2 → ∀ b1 b2, RR b1 b2 → RelResult (RelOption Eq) (pc1 a1 b1) (pc2 a2 b2))
    (x1 : S1) (x2 : S2) (hx : RS x1 x2) (y1 : R1) (y2 : R2) (hy : RR y1 y2) :
    RelResult Eq (core.cmp.PartialOrd.gt_body pc1 x1 y1) (core.cmp.PartialOrd.gt_body pc2 x2 y2) := by
  unfold core.cmp.PartialOrd.gt_body; simp only [bind_tc_eq]
  apply relResult_bind (hpc x1 x2 hx y1 y2 hy)
  intro o1 o2 ho
  have heq : o1 = o2 := by cases o1 <;> cases o2 <;> first | rfl | (cases ho; try rfl)
  subst heq; exact relResult_ok rfl

theorem rel_PartialOrd_ge_body (S1 : Type u1) (S2 : Type v1) (RS : S1 → S2 → Prop)
    (R1 : Type u2) (R2 : Type v2) (RR : R1 → R2 → Prop)
    (pc1 : S1 → R1 → Result (Option Ordering)) (pc2 : S2 → R2 → Result (Option Ordering))
    (hpc : ∀ a1 a2, RS a1 a2 → ∀ b1 b2, RR b1 b2 → RelResult (RelOption Eq) (pc1 a1 b1) (pc2 a2 b2))
    (x1 : S1) (x2 : S2) (hx : RS x1 x2) (y1 : R1) (y2 : R2) (hy : RR y1 y2) :
    RelResult Eq (core.cmp.PartialOrd.ge_body pc1 x1 y1) (core.cmp.PartialOrd.ge_body pc2 x2 y2) := by
  unfold core.cmp.PartialOrd.ge_body; simp only [bind_tc_eq]
  apply relResult_bind (hpc x1 x2 hx y1 y2 hy)
  intro o1 o2 ho
  have heq : o1 = o2 := by cases o1 <;> cases o2 <;> first | rfl | (cases ho; try rfl)
  subst heq; exact relResult_ok rfl

theorem rel_Ord_max_body (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (lt1 : T1 → T1 → Result Bool) (lt2 : T2 → T2 → Result Bool)
    (hlt : ∀ a1 a2, RT a1 a2 → ∀ b1 b2, RT b1 b2 → RelResult Eq (lt1 a1 b1) (lt2 a2 b2))
    (x1 : T1) (x2 : T2) (hx : RT x1 x2) (y1 : T1) (y2 : T2) (hy : RT y1 y2) :
    RelResult RT (core.cmp.Ord.max_body lt1 x1 y1) (core.cmp.Ord.max_body lt2 x2 y2) := by
  unfold core.cmp.Ord.max_body
  apply relResult_bind (hlt y1 y2 hy x1 x2 hx)
  intro b1 b2 hb; subst hb
  apply rel_ite _ Iff.rfl (relResult_ok hx) (relResult_ok hy)

theorem rel_Ord_clamp_body (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (le1 : T1 → T1 → Result Bool) (le2 : T2 → T2 → Result Bool)
    (hle : ∀ a1 a2, RT a1 a2 → ∀ b1 b2, RT b1 b2 → RelResult Eq (le1 a1 b1) (le2 a2 b2))
    (lt1 : T1 → T1 → Result Bool) (lt2 : T2 → T2 → Result Bool)
    (hlt : ∀ a1 a2, RT a1 a2 → ∀ b1 b2, RT b1 b2 → RelResult Eq (lt1 a1 b1) (lt2 a2 b2))
    (gt1 : T1 → T1 → Result Bool) (gt2 : T2 → T2 → Result Bool)
    (hgt : ∀ a1 a2, RT a1 a2 → ∀ b1 b2, RT b1 b2 → RelResult Eq (gt1 a1 b1) (gt2 a2 b2))
    (s1 : T1) (s2 : T2) (hs : RT s1 s2)
    (mn1 : T1) (mn2 : T2) (hmn : RT mn1 mn2)
    (mx1 : T1) (mx2 : T2) (hmx : RT mx1 mx2) :
    RelResult RT (core.cmp.Ord.clamp_body le1 lt1 gt1 s1 mn1 mx1)
      (core.cmp.Ord.clamp_body le2 lt2 gt2 s2 mn2 mx2) := by
  unfold core.cmp.Ord.clamp_body
  apply relResult_bind (hle mn1 mn2 hmn mx1 mx2 hmx)
  intro b1 b2 hb; subst hb
  apply relResult_bind (relResult_massert _ _ Iff.rfl _ _ Iff.rfl)
  intro _ _ _
  apply relResult_bind (hlt s1 s2 hs mn1 mn2 hmn)
  intro b1 b2 hb; subst hb
  apply rel_ite _ Iff.rfl (relResult_ok hmn)
  apply relResult_bind (hgt s1 s2 hs mx1 mx2 hmx)
  intro b1 b2 hb; subst hb
  apply rel_ite _ Iff.rfl (relResult_ok hmx) (relResult_ok hs)

theorem rel_DebugShared (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (d1 : core.fmt.Debug T1) (d2 : core.fmt.Debug T2) (hd : RelDebug RT d1 d2) :
    RelDebug RT (core.fmt.DebugShared d1) (core.fmt.DebugShared d2) := hd

theorem rel_FromSame (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop) :
    RelFrom RT RT (core.convert.FromSame T1) (core.convert.FromSame T2) :=
  fun _ _ hx => relResult_ok hx

theorem rel_Array_AsRefSlice (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (n1 n2 : Usize) (hn : n1 = n2) :
    RelAsRef (RelArray RT) (RelSlice RT)
      (Std.Array.Insts.CoreConvertAsRefSlice T1 n1) (Std.Array.Insts.CoreConvertAsRefSlice T2 n2) := by
  subst hn
  intro a1 a2 ha
  exact relResult_ok (by simpa [RelSlice, RelArray, array_val_to_slice] using ha)

theorem rel_Array_Debug (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (n1 n2 : Usize) (hn : n1 = n2)
    (d1 : core.fmt.Debug T1) (d2 : core.fmt.Debug T2) (_ : RelDebug RT d1 d2) :
    RelDebug (RelArray RT)
      (Std.Array.Insts.CoreFmtDebug n1 d1) (Std.Array.Insts.CoreFmtDebug n2 d2) := by
  subst hn
  intro _ _ _ f1 f2 hf; subst hf; exact relResult_ok ⟨rfl, rfl⟩

theorem rel_Array_Copy (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (n1 n2 : Usize) (hn : n1 = n2)
    (c1 : core.marker.Copy T1) (c2 : core.marker.Copy T2) (hc : RelCopy RT c1 c2) :
    RelCopy (RelArray RT)
      (Std.Array.Insts.CoreMarkerCopy n1 c1) (Std.Array.Insts.CoreMarkerCopy n2 c2) := by
  subst hn
  refine ⟨fun a1 a2 ha => rel_core_array_CloneArray_clone T1 T2 RT n1 n1 rfl c1.cloneInst c2.cloneInst hc a1 a2 ha,
    fun a1 a2 ha b1 b2 hb => ?_⟩
  exact rel_core_array_CloneArray_clone T1 T2 RT n1 n1 rfl c1.cloneInst c2.cloneInst hc b1 b2 hb

theorem relSubtype_refl {A : Type u} {p : A → Prop} {R : A → A → Prop}
    (hR : ∀ x, R x x) (x : Subtype p) : RelSubtype R x x :=
  hR x.val

theorem eq_of_relSubtype_sub {A : Type u} {p : A → Prop} {R : A → A → Prop}
    (hSub : ∀ a b, R a b → a = b) {x1 x2 : Subtype p} (h : RelSubtype R x1 x2) : x1 = x2 :=
  Subtype.ext (hSub x1.val x2.val h)

theorem rel_Subtype_mk (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop)
    (p1 : A1 → Prop) (p2 : A2 → Prop) (_ : ∀ a1 a2, RA a1 a2 → (p1 a1 ↔ p2 a2))
    (a1 : A1) (a2 : A2) (ha : RA a1 a2) (h1 : p1 a1) (h2 : p2 a2) :
    RelSubtype RA (Subtype.mk a1 h1) (Subtype.mk a2 h2) := ha

theorem rel_CloneArray (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (n1 n2 : Usize) (hn : n1 = n2)
    (c1 : core.clone.Clone T1) (c2 : core.clone.Clone T2) (hc : RelClone RT c1 c2) :
    RelClone (RelArray RT) (core.clone.CloneArray n1 c1) (core.clone.CloneArray n2 c2) := by
  subst hn
  exact ⟨fun a1 a2 ha => rel_core_array_CloneArray_clone T1 T2 RT n1 n1 rfl c1 c2 hc a1 a2 ha,
    fun _ _ _ b1 b2 hb => rel_core_array_CloneArray_clone T1 T2 RT n1 n1 rfl c1 c2 hc b1 b2 hb⟩

theorem rel_CloneallocvecVec (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (c1 : core.clone.Clone T1) (c2 : core.clone.Clone T2) (hc : RelClone RT c1 c2) :
    RelClone (RelVec RT) (core.clone.CloneallocvecVec c1) (core.clone.CloneallocvecVec c2) :=
  ⟨fun v1 v2 hv => rel_CloneVec_clone T1 T2 RT c1 c2 hc v1 v2 hv,
   fun _ _ _ v1 v2 hv => rel_CloneVec_clone T1 T2 RT c1 c2 hc v1 v2 hv⟩

theorem rel_IteratorRange (A1 : Type u) (A2 : Type v) (RA : A1 → A2 → Prop)
    (s1 : core.iter.range.Step A1) (s2 : core.iter.range.Step A2) (hs : RelStep RA s1 s2) :
    RelIterator (RelRange RA) RA (core.iter.traits.iterator.IteratorRange s1)
      (core.iter.traits.iterator.IteratorRange s2) :=
  ⟨fun r1 r2 hr => rel_IteratorRange_next A1 A2 RA s1 s2 hs r1 r2 hr,
   fun r1 r2 hr n1 n2 hn => by
     subst hn
     apply rel_ite _ Iff.rfl (rel_Result_fail _ _ _ _ _ rfl) (relResult_ok ⟨hr, rfl⟩),
   fun r1 r2 hr => relResult_ok ⟨hr, rfl⟩,
   fun r1 r2 hr n1 n2 hn => by subst hn; exact relResult_ok ⟨hr, rfl⟩⟩

theorem rel_IteratorChunksExact (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop) :
    RelIterator (RelChunksExact RT) (RelSlice RT)
      (core.iter.traits.iterator.IteratorChunksExact T1)
      (core.iter.traits.iterator.IteratorChunksExact T2) :=
  ⟨fun c1 c2 hc => rel_IteratorChunksExact_next T1 T2 RT c1 c2 hc,
   fun c1 c2 hc n1 n2 hn => by
     subst hn
     apply rel_ite _ Iff.rfl (rel_Result_fail _ _ _ _ _ rfl) (relResult_ok ⟨hc, rfl⟩),
   fun c1 c2 hc => relResult_ok ⟨hc, rfl⟩,
   fun c1 c2 hc n1 n2 hn => by subst hn; exact relResult_ok ⟨hc, rfl⟩⟩

theorem relDefault_eq_refl {A : Type u} (i : core.default.Default A) : RelDefault Eq i i :=
  relResult_eq_of_eq rfl

#print axioms rel_core_array_from_fn
#print axioms rel_Slice_chunks_exact
#print axioms rel_SliceIndexRangeUsizeSlice
#print axioms rel_Vec_index_mut
#print axioms rel_RangeInclusive_next
end V2.ClientProof.Iso
