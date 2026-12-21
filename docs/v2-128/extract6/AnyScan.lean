import extract6.Extension

namespace V2Model.Extract6
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Cost V2.Cost.CostM V2.Cost2 V2.Cost3
open V2.Sound.RO.Exchange.Strict.Run V2.Campaign V2.Eliminate V2.Dense
open scoped V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

noncomputable section
open Polynomial Geom
local notation "D" => v2Geometry

def matAt (inp : ConcreteInput) (f : Mid → Line₁) :=
  (assembleM2 v2TableA v2TableB inp.baseWord f).val

/-- The same interpolation argument applies to any 256 distinct successful fibres. -/
theorem regularAt (inp : ConcreteInput) (l : List Line₁) (len : l.length = 256)
    (nd : l.Nodup) : Regular (matAt inp (indices l len)) := by
  let φ := (algebraMap F G).comp (algebraMap M F)
  intro u hu
  let v : Mid → G := φ ∘ u
  have vanish (r : Mid) : (v2Geometry.line.poly v).eval (v2Geometry.nodes.y (indices l len r)) = 0 := by
    have h := hu r
    rw [apply_action] at h
    have split : v = ∑ j : Mid, v j • (Pi.single j 1 : Mid → G) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    rw [split,map_sum,eval_finsetSum]
    have lhs (j : Mid) : (v2Geometry.line.poly (Pi.single j 1)).eval (v2Geometry.nodes.y (indices l len r)) =
        φ (matAt inp (indices l len) r (.inl j)) := by
      rw [v2Geometry_realizes.linePoly_eq]
      simp only [matAt,assembleM2,gridM_val,bind_val,readAt,assembleRowM2,mk_pure_val,Sum.elim_inl]
      rfl
    simpa only [map_sum,map_mul,map_zero,map_smul,eval_smul,smul_eq_mul,lhs,v,Function.comp_apply]
      using (congrArg φ h)
  let S := l.toFinset
  have size : S.card = 256 := (List.toFinset_card_of_nodup nd).trans len
  have unique (w : Mid → G) (hw : ∀ r, (v2Geometry.line.poly w).eval (v2Geometry.nodes.y (indices l len r)) = 0) :
      v2Geometry.line.poly w = Lagrange.interpolate S v2Geometry.nodes.y (fun _ => 0) := by
    have degree : (v2Geometry.line.poly w).degree < ↑S.card := by
      rw [size]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
        ((v2Codes.first.degree w).trans_lt (by decide : 255 < 256)))
    apply Lagrange.eq_interpolate_of_eval_eq _ v2Geometry.nodes.iy.injOn degree
    intro i hi
    obtain ⟨r,hr⟩ := (V2.Dense.range l len i).mpr (List.mem_toFinset.mp hi)
    rw [← hr]
    exact hw r
  have eq := v2Codes.first.injective ((unique v vanish).trans (unique 0 (by simp)).symm)
  intro i
  apply φ.injective
  rw [map_zero]
  exact congrFun eq i

/-- The base columns agree with a single word on successful fibres.
Neither the word nor its coefficients are inputs to the reader. -/
def coherent (inp : ConcreteInput) : Prop :=
  ∃ w : Witness M, ∀ u, good inp u = true → ∀ j : Channel,
    action (channel w j) (assembleRowM2 v2TableA v2TableB inp.baseWord u).val =
      (assembleRowM2 v2TableA v2TableB inp.baseWord u).val (.inr j)

private theorem contains {α : Type} [DecidableEq α] [Fintype α]
    (l : List α) (h : l.toFinset = Finset.univ) (i : α) : i ∈ l :=
  List.mem_toFinset.mp (by rw [h]; exact Finset.mem_univ i)

theorem row_eq_at (inp : ConcreteInput) (f : Mid → Line₁) (i : Mid) :
    matAt inp f i = (assembleRowM2 v2TableA v2TableB inp.baseWord (f i)).val := by
  simp only [matAt,assembleM2,gridM_val,bind_val,readAt]

theorem order_free (inp : ConcreteInput) (s : Payment.Statement)
    (ok : first.all (good inp) = true) (full : coherent inp) (sc : Scan) :
    (recoverD1M v2TableA v2TableB inp s sc).val =
    (recoverD1M v2TableA v2TableB inp s scan).val := by
  obtain ⟨w,hw⟩ := full
  have all (c : Scan) : (recoverD1M v2TableA v2TableB inp s c).val = some w := by
    let l := c.order.filter (good inp)
    have sub : first.toFinset ⊆ l.toFinset := by
      intro i hi
      have hm := List.mem_toFinset.mp hi
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨contains _ c.all i,
          List.all_eq_true.mp ok i hm⟩)
    have many : 256 ≤ l.length := by
      have h := (Finset.card_le_card sub).trans (List.toFinset_card_le l)
      rw [List.toFinset_card_of_nodup distinct, first_len] at h
      exact h
    have len : (l.take 256).length = 256 := by rw [List.length_take,min_eq_left many]
    have nd : (l.take 256).Nodup := (c.distinct.filter (good inp)).take
    rw [run_eq,filterFibresM2,filterTakeM_val]
    change afterPick inp (l.take 256) = some w
    rw [afterPick,dite_eq_left len]
    change finish (matAt inp (indices (l.take 256) len)) = some w
    apply finish_eq _ _ (regularAt inp _ len nd)
    intro j r
    let u := indices (l.take 256) len r
    have mem : u ∈ l := List.mem_of_mem_take (List.get_mem _ _)
    rw [row_eq_at]
    exact hw (indices (l.take 256) len r) (List.mem_filter.mp mem).2 j
  exact (all sc).trans (all scan).symm

def encoded (z : Exchange.Trace) (a : V2.Campaign.Offer) : Prop :=
  let idx := (indexByteTraceM z).val
  ∀ rc, replay idx a = some rc →
    coherent (inputOf rc (decode (atRoots idx.merkle rc.roots)))

theorem batch_eq (z : Exchange.Trace) (a : V2.Campaign.Offer) (root : Digest) (y : Witness M)
    (ok : check z a root y = true) (full : encoded z a) :
    B3Replay.replayRows (Q := 2517) ⟨z,[]⟩ a = some y := by
  rw [empty_commits]
  apply Eq.trans _ (check_sound z a root y ok).2
  obtain ⟨rc,hr,_⟩ := (check_sound z a root y ok).1
  have hc := full rc hr
  unfold check at ok
  simp only [index_eq,hr] at ok
  simp only [Bool.and_eq_true,leaves,cache_eq,memo_eq] at ok
  unfold replay at hr
  rw [replay_eq] at hr
  have val (sc : Scan) : run z a sc =
      (recoverD1M v2TableA v2TableB
        (inputOf rc (decode (atRoots (indexByteTraceM z).val.merkle rc.roots)))
        a.pay.toStatement sc).val := by
    rw [run,readD1M,bind_val,hr]
    dsimp only
    rw [bind_val,bind_val,← atRoots_eq,← decode_eq]
    rfl
  rw [val,val]
  exact order_free _ _ ok.1.2 hc _

#print axioms regularAt
#print axioms order_free
#print axioms batch_eq
end
end V2Model.Extract6
