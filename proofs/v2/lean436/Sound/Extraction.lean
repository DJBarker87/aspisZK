import Sound.Core

open Polynomial Finset
open scoped Classical
noncomputable section
namespace V2.Sound.IOP

variable {B E K I J : Type} [Field B] [Field E] [Field K]

abbrev Witness (B : Type) := Fin 27 → Row → B

/-- The scan may visit the fibres in any order, without replacement. -/
structure Scan where
  order : List Line₁
  distinct : order.Nodup
  all : order.toFinset = univ

def takeGood [DecidableEq I] (l : List I) (S : Finset I) :=
  ((l.filter fun i => decide (i ∈ S)).take 256).toFinset

theorem select [Fintype I] [DecidableEq I] (l : List I) (nd : l.Nodup)
    (all : l.toFinset = univ) (S : Finset I) (h : 256 ≤ S.card) :
    takeGood l S ⊆ S ∧ (takeGood l S).card = 256 := by
  let good := l.filter fun i => decide (i ∈ S)
  have eq : good.toFinset = S := by
    ext i
    have mem : i ∈ l := List.mem_toFinset.mp (all.symm ▸ mem_univ i : i ∈ l.toFinset)
    simp [good,mem]
  have hn : good.Nodup := nd.filter _
  have size := List.toFinset_card_of_nodup hn
  rw [eq] at size
  refine ⟨fun i hi => ?_,?_⟩
  · rw [← eq]
    exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hi))
  · change (good.take 256).toFinset.card = _
    rw [List.toFinset_card_of_nodup (hn.take),List.length_take,min_eq_left (h.trans_eq size)]

variable (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
  [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m)
variable (p : Strategy (Game D m))

variable (scan : Scan) (perm : Row ≃ Row)

def saved := takeGood scan.order (support D m T w)

def observation (j : Fin 27) (k : Lane) (i : Line₁) : K :=
  D.inv₀ i (fun a => D.e (D.b (T.base (i,a) j))) k

/-- The unique solution in the first line basis. On singular input the
total inverse has an arbitrary value, so the caller checks the AIR. -/
def solve (S : Finset Line₁) (j : Fin 27) (k : Lane) : Mid → K :=
  Function.invFun D.line.poly (Lagrange.interpolate S D.nodes.y (observation D T j k))

def decode (S : Finset Line₁) : Witness B :=
  fun j r => Function.invFun (D.e.comp D.b) (solve D T S j r.2 r.1)

def liftTrace (a : Witness B) : Fin 27 → Row → E := fun j r => D.b (a j r)
def unpermute (a : Witness B) : Witness B := fun j i => a j (perm i)

attribute [local irreducible] support

theorem solve_eq (C : Codes D) {v} (s : Solution D A m T w v)
    {S : Finset Line₁} (sub : S ⊆ support D m T w) (size : S.card = 256)
    (j : Fin 27) (k : Lane) :
    solve D T S j k = fun i => D.e (trace D v j (i,k)) := by
  let c := fun i => D.e (trace D v j i)
  let u := fun i => c (i,k)
  have hit (i : Line₁) (hi : i ∈ S) :
      (D.line.poly u).eval (D.nodes.y i) = observation D T j k i := by
    rw [show (D.line.poly u).eval (D.nodes.y i) = _ from (C.first.localEval c i k).symm]
    have he : D.circle.poly c = (v (baseCol j)).map D.e := s.code (baseCol j)
    rw [he]
    have vals (a : Lane) : ((v (baseCol j)).map D.e).eval (D.nodes.x (i,a)) =
        D.e (D.b (T.base (i,a) j)) := by
      rw [C.coord,eval_map_apply,s.samples (i,a) (show (i,a) ∈ children (support D m T w) by
        unfold children
        rw [mem_product]
        exact ⟨sub hi,mem_univ _⟩)]
      simp only [word,baseCol,j.isLt,↓reduceDIte]
    unfold observation
    simp only [vals]
  have degree : (D.line.poly u).degree < ↑S.card := by
    rw [size]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      ((C.first.degree u).trans_lt (by decide : 255 < 256)))
  have eq := Lagrange.eq_interpolate_of_eval_eq _ D.nodes.iy.injOn degree hit
  unfold solve
  rw [← eq,Function.leftInverse_invFun C.first.injective]

theorem read_trace (C : Codes D) {v} (s : Solution D A m T w v)
    {S : Finset Line₁} (sub : S ⊆ support D m T w) (size : S.card = 256) :
    liftTrace D (decode D T S) = trace D v := by
  obtain ⟨a,ha⟩ := s.base
  ext j i
  unfold liftTrace decode
  simp only [solve_eq D A m T w C s sub size,Prod.mk.eta,ha]
  exact congrArg D.b (Function.leftInverse_invFun (D.e.comp D.b).injective (a j i))

/-- Statement-dependent equations on unpermuted trace columns. The first
31 lanes comprise seven permutation and 24 payment constraints. -/
structure Relation (B E : Type) [Field E] where
  lanes : Witness B → Row → Fin 31 → E
  copies : Witness B → Link → E[X]

variable (R : Relation B E)

def Valid (a : Witness B) := (∀ i j, R.lanes a i j = 0) ∧ ∀ i, R.copies a i = 0

/-- The public row functions agree with the first 31 lanes independently
of helper and mask data. Copy differences depend on the base trace alone. -/
structure RowLayout : Prop where
  rows : ∀ z (t : Trace E) (a : Witness B),
    (∀ j i, t (baseCol j) i = D.b (a j i)) →
    ∀ i j, R.lanes (unpermute perm a) i j =
      A.rows z t (perm i) (Fin.castLE (by decide : 31 ≤ 33) j)
  copies : ∀ a, R.copies (unpermute perm a) = A.link (liftTrace D a)

def extract : Option (Witness B) :=
  let S := saved D m T w scan
  let a := unpermute perm (decode D T S)
  if S.card = 256 ∧ Valid R a then some a else none

theorem checked {a} (h : extract D m T w scan perm R = some a) : Valid R a := by
  unfold extract at h
  dsimp only at h
  split at h
  · rename_i ha
    exact (Option.some.inj h) ▸ ha.2
  · contradiction

theorem extract_solution (C : Codes D) (air : RowLayout D A perm R) {v}
    (s : Solution D A m T w v) :
    ∃ a, extract D m T w scan perm R = some a ∧ Valid R a ∧
      ∀ j i, D.b (a j i) = trace D v j (perm i) := by
  let S := saved D m T w scan
  obtain ⟨sub,size⟩ := select scan.order scan.distinct scan.all (support D m T w)
    ((by decide : 256 ≤ 25488).trans s.folds.size)
  have eq : liftTrace D (decode D T S) = trace D v := read_trace D A m T w C s sub size
  let a := unpermute perm (decode D T S)
  have valid : Valid R a := by
    constructor
    · intro i j
      rw [show R.lanes a i j = _ from air.rows (w .copy) (data D v) (decode D T S)
        (fun k r => (congrFun (congrFun eq k) r).symm) i j]
      exact unpack (s.rows.1 _) _
    · intro i
      unfold a
      rw [air.copies,eq]
      exact s.links i
  exact ⟨a,if_pos ⟨size,valid⟩,valid,fun j i => congrFun (congrFun eq j) (perm i)⟩

theorem extraction {bits layout} (C : Codes D) (air : RowLayout D A perm R)
    (laws : Identities D A m T w p bits layout) (acc : Accept D A m T w)
    (outside : w ∉ modelFailure D m p) :
    ∃ a, extract D m T w scan perm R = some a ∧ Valid R a := by
  obtain ⟨v,s⟩ := core D A m T w p bits layout C laws acc outside
  obtain ⟨a,ha,hv,_⟩ := extract_solution D A m T w scan perm R C air s
  exact ⟨a,ha,hv⟩

#print axioms checked
#print axioms read_trace
#print axioms extraction
end V2.Sound.IOP
