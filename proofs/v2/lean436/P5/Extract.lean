import P5.Dense

open Polynomial Finset
namespace V2.Dense
open Sound Sound.IOP Eliminate
variable {B E K : Type} [Field B] [Field E] [Field K]
  (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
  [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m)
  (perm : Sound.IOP.Row ≃ Sound.IOP.Row) (R : Relation B E) (d : Data B K)
  [DecidableEq K]

structure Agreement : Prop where
  good : ∀ i, d.good i = true ↔ i ∈ support D m T w
  left : ∀ i j, d.left i j = (D.line.poly (Pi.single j 1)).eval (D.nodes.y i)
  right : ∀ i j, d.right i j = observation D T j.1 j.2 i
  down : ∀ a, d.down (D.e (D.b a)) = a
  move : ∀ i, d.move i = perm i
  check : ∀ a, d.check a = true ↔ Valid R a

attribute [local irreducible] Sound.IOP.support

variable {D m T w perm R d}
omit [DecidableEq K] in
theorem dot (h : Agreement D m T w perm R d) (idx : Mid → Line₁)
    (u : Mid → K) (r : Mid) :
    action u (system d idx r) = (D.line.poly u).eval (D.nodes.y (idx r)) := by
  have e : u = ∑ j : Mid, u j • (Pi.single j 1 : Mid → K) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [apply_action]
  conv => rhs; rw [e,map_sum,eval_finsetSum]
  simp only [system,Sum.elim_inl,h.left,map_smul,eval_smul,smul_eq_mul]

omit [DecidableEq K] in
theorem regular (h : Agreement D m T w perm R d) (C : Codes D)
    (idx : Mid → Line₁) {S : Finset Line₁}
    (all : ∀ i ∈ S, ∃ k, idx k = i) (size : S.card = 256) :
    Regular (system d idx) := by
  intro u hu
  have unique (v : Mid → K) (z : ∀ r, action v (system d idx r) = 0) :
      D.line.poly v = Lagrange.interpolate S D.nodes.y (fun _ => 0) := by
    have degree : (D.line.poly v).degree < ↑S.card := by
      rw [size]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
        ((C.first.degree v).trans_lt (by decide : 255 < 256)))
    apply Lagrange.eq_interpolate_of_eval_eq _ D.nodes.iy.injOn degree
    intro i hi
    obtain ⟨r,rfl⟩ := all i hi
    exact (dot h idx v r).symm.trans (z r)
  have eq := C.first.injective ((unique u hu).trans
    (unique 0 (by simp [apply_action])).symm)
  exact fun i => congrFun eq i

omit [DecidableEq K] in
theorem equations (h : Agreement D m T w perm R d) (C : Codes D) {v}
    (s : Solution D A m T w v) (idx : Mid → Line₁)
    (sub : ∀ r, idx r ∈ support D m T w) (j : Channel) (r : Mid) :
    action (fun i => D.e (trace D v j.1 (i,j.2))) (system d idx r) =
      system d idx r (.inr j) := by
  rw [dot h]
  let c := fun i => D.e (trace D v j.1 i)
  rw [← C.first.localEval c (idx r) j.2]
  have he : D.circle.poly c = (v (baseCol j.1)).map D.e := s.code (baseCol j.1)
  rw [he]
  have vals (a : Lane) : ((v (baseCol j.1)).map D.e).eval (D.nodes.x (idx r,a)) =
      D.e (D.b (T.base (idx r,a) j.1)) := by
    rw [C.coord,eval_map_apply,s.samples (idx r,a)
      (show (idx r,a) ∈ children (support D m T w) by
        unfold children
        rw [mem_product]
        exact ⟨sub r,mem_univ _⟩)]
    simp only [word,baseCol,j.1.isLt,↓reduceDIte]
  simp only [vals,system,Sum.elim_inr,h.right,observation]

theorem checked (h : Agreement D m T w perm R d) (scan : Scan) {a}
    (e : (run d scan).1 = some a) : Valid R a := by
  unfold run at e
  dsimp only at e
  split at e
  · simp only [Option.bind_eq_some_iff] at e
    obtain ⟨N,_,he⟩ := e
    split at he
    · rename_i hc
      exact Option.some.inj he ▸ (h.check _).mp hc
    · contradiction
  · contradiction

theorem extract_solution (h : Agreement D m T w perm R d) (C : Codes D)
    (air : RowLayout D A perm R) (scan : Scan) {v} (s : Solution D A m T w v) :
    ∃ a, (run d scan).1 = some a ∧ Valid R a ∧
      ∀ j i, D.b (a j i) = trace D v j (perm i) := by
  let l := (scan.order.filter d.good).take 256
  have eq : l.toFinset = saved D m T w scan := by
    ext i
    have g : d.good = fun i => decide (i ∈ support D m T w) := by
      funext i
      apply Bool.eq_iff_iff.mpr
      simp [h.good]
    simp only [l,g,saved,takeGood]
  obtain ⟨sub,size⟩ := select scan.order scan.distinct scan.all (support D m T w)
    ((by decide : 256 ≤ 25488).trans s.folds.size)
  change saved D m T w scan ⊆ _ at sub
  change (saved D m T w scan).card = _ at size
  rw [← eq] at sub size
  have len := (List.toFinset_card_of_nodup
    (show l.Nodup from (scan.distinct.filter _).take)).symm.trans size
  let idx := indices l len
  have reg := regular (S := l.toFinset) h C idx (fun i hi => (range l len i).mpr (List.mem_toFinset.mp hi)) size
  have mem : ∀ r, idx r ∈ support D m T w :=
    fun r => sub (List.mem_toFinset.mpr ((range l len _).mp ⟨r,rfl⟩))
  obtain ⟨N,hn,he⟩ := result _ reg _ (equations A h C s idx mem)
  obtain ⟨a,_,valid,ha⟩ := Sound.IOP.extract_solution D A m T w scan perm R C air s
  have recovered : read d N = a := by
    funext j i
    simp only [read,h.move,he,Prod.mk.eta,← ha,h.down]
  refine ⟨a,?_,valid,ha⟩
  unfold run
  dsimp only
  rw [dif_pos len]
  dsimp only
  rw [hn,Option.bind_some,recovered,if_pos ((h.check _).mpr valid)]

#print axioms dot
#print axioms regular
#print axioms equations
#print axioms checked
#print axioms extract_solution
end V2.Dense
