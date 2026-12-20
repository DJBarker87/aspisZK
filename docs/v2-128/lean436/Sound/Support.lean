import Sound.Reconstruction

open Polynomial Finset
open scoped Classical
noncomputable section
namespace V2.Sound.IOP

variable {B E K I J : Type} [Field B] [Field E] [Field K]

def onSet {n : ℕ} (x : I → K) (d : ℕ) (S : Finset I)
    (u : Fin (n+1) → I → K) (a : K) :=
  fits x d S (mix u a) → ∀ j, fits x d S (u j)

def parents (S : Finset Line₁) := S.image Prod.fst
def children (S : Finset Line₁) := S ×ˢ (univ : Finset Lane)

theorem sizes {S : Finset Line₁} (h : 25488 ≤ S.card) :
    6372 ≤ (parents S).card ∧ 101951 ≤ (children S).card := by
  have sub : S ⊆ parents S ×ˢ (univ : Finset Lane) := fun i hi =>
    mem_product.mpr ⟨mem_image_of_mem _ hi, mem_univ _⟩
  have size := card_le_card sub
  simp only [children, card_product, card_univ, Lane, Fintype.card_fin] at size ⊢
  omega

/-- Only the actual three sets matter, even for an exceptional parameter. -/
structure Local (x : Nodes K) (a : Batch K) (u : Fold Line₁ K) (v : Fold Line₂ K)
    (S : Finset Line₁) (g : Coeff K) (α β : K) : Prop where
  large : 25488 ≤ S.card
  line : ∀ j, onSet x.x 1024 (children S) (a.line j (rest j g)) (g j)
  first : onSet x.y 255 S u.channels α
  second : onSet x.z 63 (parents S) v.channels β

variable (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
  [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m)
variable (p : Strategy (Game D m))

abbrev msg (i : Test) := play (Game D m) p i w

def Enough := Local D.nodes (msg D m w p .affineBatch) (msg D m w p .fold₀)
  (msg D m w p .fold₁) (msg D m w p .queries) (w .affineBatch) (w .fold₀) (w .fold₁)

def Hit := (w .queries : Sample).val ⊆ (msg D m w p .queries : Finset Line₁)

attribute [-instance] Fintype.decidablePiFintype in
/-- Extend the previous event by failure of lifting on the sampled support. -/
def modelFailure :=
  failure m D.e D.nodes p ∪ event (fun r : Coins D m => Hit D m r p ∧ ¬ Enough D m r p)

attribute [-instance] Fintype.decidablePiFintype in
theorem covered : modelFailure D m p ⊆ groups (rowEvent (Game D m) p) := by
  unfold modelFailure
  refine union_subset (accounted m D.e D.nodes p) ?_
  refine group_inclusion (Game D m) p (fun r => Hit D m r p ∧ ¬ Enough D m r p) ?_
  rintro r ⟨hit,hn⟩
  by_contra! h
  have large : 25488 ≤ (msg D m r p .queries : Finset Line₁).card :=
    Nat.lt_of_not_ge (fun le => h .queries ⟨le,hit⟩)
  apply hn
  exact ⟨large, fun j => Classical.byContradiction fun no =>
    h .affineBatch (Or.inl ⟨j,fun lifts' => no (lifts' _ (sizes large).2)⟩),
    Classical.byContradiction fun no => h .fold₀ (Or.inl fun l => no (l _ large)),
    Classical.byContradiction fun no => h .fold₁ (Or.inl fun l => no (l _ (sizes large).1))⟩

def Safe := ∀ i, ¬ lost m D.e D.nodes i (msg D m w p i) (w i)

attribute [-instance] Fintype.decidablePiFintype in
theorem safe_of_outside (h : w ∉ modelFailure D m p) : Safe D m w p :=
  by
    intro i hi
    apply h
    unfold modelFailure
    rw [mem_union]
    left
    unfold failure
    rw [occurs]
    exact Or.inl ⟨i,hi⟩

structure Oracles : Prop where
  set : (msg D m w p .queries : Finset Line₁) = support D m T w
  first : (msg D m w p .fold₀ : Fold Line₁ K).channels = U D m T w
  second : (msg D m w p .fold₁ : Fold Line₂ K).channels = Vchan D T
  slope : ∀ j, (msg D m w p .affineBatch : Batch K).line j (rest j (w .affineBatch)) 1 =
    fun i => D.e (word D T i j.succ)
  value : ∀ j, mix ((msg D m w p .affineBatch : Batch K).line j (rest j (w .affineBatch)))
    ((w .affineBatch : Coeff K) j) = Bword D m T w

def α : K := w .fold₀
def β : K := w .fold₁
def γ : Coeff K := w .affineBatch

structure Backwards (S : Finset Line₁) (c : Row → K) : Prop where
  size : 25488 ≤ S.card
  agrees : ∀ i ∈ children S, (D.circle.poly c).eval (D.nodes.x i) = Bword D m T w i
  middle : ∀ i ∈ S, (D.line.poly (fold (α D m w) c)).eval (D.nodes.y i) = T.V i
  final : fold (β D m w) (fold (α D m w) c) = T.final

theorem in_support (i : Line₁) :
    i ∈ support D m T w ↔ left D m T w i = 0 ∧ right D m T w i = 0 :=
  by simp only [support, mem_filter, mem_univ, true_and]

attribute [local irreducible] support

theorem recover (C : Codes D) (o : Oracles D m T w p) (h : Enough D m w p) :
    ∃ c, Backwards D m T w (support D m T w) c := by
  let S := support D m T w
  obtain ⟨size,_,l₁,l₂⟩ := h
  rw [o.set] at size l₁ l₂
  rw [o.first] at l₁
  rw [o.second] at l₂
  have sz := (sizes size).1
  have eq₂ : ∀ i ∈ parents S, mix (Vchan D T) (β D m w) i = (D.last.poly T.final).eval (D.nodes.z i) := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact sub_eq_zero.mp ((in_support D m T w u).mp hu).2
  obtain ⟨v,hv,ag⟩ := rebuild C.second D.nodes.iz (parents S) (lt_of_lt_of_le (by decide : 63 < 6372) sz) T.V (β D m w) T.final
    eq₂ (l₂ ⟨_, C.second.degree T.final,fun i hi => (eq₂ i hi).symm⟩)
  have mid : ∀ i ∈ S, (D.line.poly v).eval (D.nodes.y i) = T.V i :=
    fun i hi => ag i (mem_product.mpr ⟨mem_image_of_mem _ hi,mem_univ _⟩)
  have eq₁ : ∀ i ∈ S, mix (U D m T w) (α D m w) i = (D.line.poly v).eval (D.nodes.y i) :=
    fun i hi => (sub_eq_zero.mp ((in_support D m T w i).mp hi).1).trans (mid i hi).symm
  obtain ⟨c,hc,hg⟩ := rebuild C.first D.nodes.iy S (lt_of_lt_of_le (by decide : 255 < 25488) size) (Bword D m T w) (α D m w) v
    eq₁ (l₁ ⟨_,C.first.degree v,fun i hi => (eq₁ i hi).symm⟩)
  exact ⟨c,size,hg,by rw [hc]; exact mid,by rw [hc]; exact hv⟩

def mixPoly (g : Coeff K) (v : Tuple E) := batch g (fun j => (v j).map D.e)
def agreesOn (S : Finset Line₁) (v : Tuple E) :=
  ∀ i ∈ children S, ∀ j, (v j).eval (D.b (D.t i)) = word D T i j

theorem liftColumns (C : Codes D) (o : Oracles D m T w p) (h : Enough D m w p)
    {c} (b : Backwards D m T w (support D m T w) c) :
    ∃ v, listed D T v ∧ agreesOn D T (support D m T w) v ∧
      mixPoly D (γ D m w) v = D.circle.poly c := by
  let S := children (support D m T w)
  let W := fun j i => D.e (word D T i j)
  let g := γ D m w
  have sz : 101951 ≤ S.card := (sizes b.size).2
  have fit : fits D.nodes.x 1024 S (Bword D m T w) := ⟨_,C.first.upper c,b.agrees⟩
  have line := h.line
  rw [o.set] at line
  have all (j : Fin 29) : fits D.nodes.x 1024 S (W j.succ) := by
    rw [show W j.succ = _ from (o.slope j).symm]
    exact line j (by rw [o.value]; exact fit) 1
  unfold fits at all
  choose f df hf using all
  have each (j : Col) : fits D.nodes.x 1024 S (W j) := by
    cases j using Fin.cases with
    | succ j => exact ⟨_,df j,hf j⟩
    | zero =>
      refine ⟨D.circle.poly c - ∑ j, Polynomial.C (g j) * f j,
        (natDegree_sub_le _ _).trans (max_le (C.first.upper _) ?_),?_⟩
      · exact natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (df j)
      · intro i hi
        rw [eval_sub,b.agrees i hi,eval_finsetSum]
        simp only [eval_mul,eval_C,fun j => hf j i hi]
        exact add_sub_cancel_right (W 0 i) (∑ j, g j * W j.succ i)
  have col (j : Col) : ∃ q : E[X], q.natDegree ≤ 1024 ∧
      ∀ i ∈ S, q.eval (D.b (D.t i)) = word D T i j := by
    obtain ⟨q,dq,eq⟩ := each j
    obtain ⟨r,dr,_,hr⟩ := descent D.e (D.b ∘ D.t) (fun i => word D T i j)
      (D.b.injective.comp (distinctNodes D C)) (lt_of_lt_of_le (by decide : 1024 < 101951) sz) dq
      (fun i hi => by rw [Function.comp_apply, ← C.coord]; exact eq i hi)
    exact ⟨r,dr,hr⟩
  choose v dv hv using col
  have ag : agreesOn D T (support D m T w) v := fun i hi j => hv j i hi
  refine ⟨v,⟨dv,S,sz,ag⟩,ag,uniqueOn D.nodes.x D.nodes.ix
    (lt_of_lt_of_le (by decide : 1024 < 101951) sz) ?_ (C.first.upper _) ?_⟩
  · unfold mixPoly batch
    apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_map_le.trans (dv 0)) (natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_smul_le _ _).trans (natDegree_map_le.trans (dv j.succ)))
  · intro i hi
    rw [b.agrees i hi, C.coord]
    simp only [mixPoly,batch,eval_add,eval_finsetSum,eval_smul,eval_map_apply,fun j => hv j i hi]
    rfl

#print axioms covered
#print axioms recover
#print axioms liftColumns
end V2.Sound.IOP
