import Contracts9


namespace V2.Prover10
open Aeneas Aeneas.Std AspisV2Prover V2.Prover7 V2.Prover8 V2.Prover9
open V2.ProverRefine2 V2.Sound.RO.Exchange alloc.vec
open aspis_statement.pool_v1.pair_forest_hiding aspis_statement.pool_v1.pair_tree_hiding
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

-- Inversion for the Result monad, as in Inversion9.
theorem outcome {α : Type} (r : Result α) :
    r = .div ∨ (∃ e, r = .fail e) ∨ ∃ a, r = .ok a := by
  cases r with
  | div => exact .inl rfl
  | ret a => exact .inr (.inr ⟨a,rfl⟩)
  | vis i k =>
    cases i with
    | fail e =>
      refine .inr (.inl ⟨e,?_⟩)
      rw [Result.fail_eq_vis]
      congr 1
      funext x
      exact x.elim

theorem bind_result {α β : Type} {p : Result α} {f : α → Result β} {b : β}
    (e : Aeneas.Std.bind p f = Result.ok b) : ∃ a, p = Result.ok a ∧ f a = Result.ok b := by
  rcases outcome p with rfl | ⟨err,rfl⟩ | ⟨a,rfl⟩
  · simp at e
  · simp at e
  exact ⟨a,rfl,by simpa only [bind_ok] using e⟩

abbrev SortOp := {T : Type} → core.cmp.Ord T → Slice T → Result (Slice T)
abbrev DedupOp := {T : Type} → Type → core.cmp.PartialEq T T → Vec T → Result (Vec T)

def at32 {S Z E} (l : Library S Z E) (sort : SortOp) (dedup : DedupOp) : Library S Z E :=
  { l with sort := sort core.cmp.OrdU32, dedup := dedup alloc.alloc.Global core.cmp.PartialEqU32 }

def sort16 (s : SortOp) := s core.cmp.OrdU16
def dedup16 (d : DedupOp) := d alloc.alloc.Global core.cmp.PartialEqU16

/-- The two external operations in the translated enumeration, at their actual types. -/
def enumerate (s : SortOp) (d : DedupOp) :
    Result (R (Vec U16) PoolV1PairHidingLayoutErrorV1) := do
  let r ← build_pool_v1_pair_forest_copy_row_schedule_v1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let rows ← pool_v1_pair_forest_copy_active_rows_v1_loop val (Vec.new U16) 0#usize
    let (xs, back) ← lift (Vec.deref_mut rows)
    let ys ← sort16 s xs
    let zs ← dedup16 d (back ys)
    Result.ok (.Ok zs)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (Vec U16) (core.convert.FromSame PoolV1PairHidingLayoutErrorV1) residual

theorem pinned_enum : enumerate (@core.slice.Slice.sort_unstable) (@Vec.dedup) =
    pool_v1_pair_forest_copy_active_rows_v1 := rfl

def Endpoints (rows : Vec U16) : Prop :=
  ∃ schedule, build_pool_v1_pair_forest_copy_row_schedule_v1 = Result.ok (.Ok schedule) ∧
    pool_v1_pair_forest_copy_active_rows_v1_loop schedule (Vec.new U16) 0#usize = Result.ok rows

theorem enum_iff (s : SortOp) (d : DedupOp) (zs : Vec U16) :
    enumerate s d = Result.ok (.Ok zs) ↔
      ∃ rows ys, Endpoints rows ∧ sort16 s (Vec.deref_mut rows).1 = Result.ok ys ∧
        dedup16 d ((Vec.deref_mut rows).2 ys) = Result.ok zs := by
  constructor
  · intro h
    unfold enumerate at h
    obtain ⟨r,he,h⟩ := bind_result h
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok schedule =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      obtain ⟨rows,hr,h⟩ := bind_result h
      simp only [bind_lift,Vec.deref_mut] at h
      obtain ⟨ys,hs,h⟩ := bind_result h
      obtain ⟨zs',hd,e⟩ := bind_result h
      have eq := core.result.Result.Ok.inj (Result.ok_injective e)
      subst zs'
      exact ⟨rows,ys,⟨schedule,he,hr⟩,hs,hd⟩
  · rintro ⟨rows,ys,⟨schedule,he,hr⟩,hs,hd⟩
    simp only [enumerate,he,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,hr,bind_lift]
    simp only [Vec.deref_mut] at hs hd ⊢
    change Aeneas.Std.bind (sort16 s rows.slice) (fun ys =>
      Aeneas.Std.bind (dedup16 d (Vec.mk ys)) (fun ws => Result.ok (core.result.Result.Ok ws))) = _
    erw [hs,bind_ok,hd,bind_ok]

private def toFin (t : UScalarTy) : UScalar t ≃ Fin (2^t.numBits) where
  toFun x := ⟨x.val,x.hBounds⟩
  invFun x := UScalar.ofNatCore x.val x.isLt
  left_inv x := by apply UScalar.val_eq_imp; simp
  right_inv x := by apply Fin.ext; simp

theorem widths : U16 ≠ U32 := by
  intro e
  have h := Fintype.card_congr (((toFin .U16).symm.trans (Equiv.cast e)).trans (toFin .U32))
  rw [Fintype.card_fin,Fintype.card_fin] at h
  exact absurd h (by decide)

def extend {F : Type → Type} (f : F U32) (otherwise : ∀ T, F T) (T : Type) : F T :=
  if h : T = U32 then h.symm ▸ f else otherwise T

def sorter (f : Slice U32 → Result (Slice U32)) : SortOp := fun {T} _ =>
  extend (F := fun A => Slice A → Result (Slice A)) f (fun _ _ => .div) T

def dedupper (f : Vec U32 → Result (Vec U32)) : DedupOp := fun {T} _ _ =>
  extend (F := fun A => Vec A → Result (Vec A)) f (fun _ _ => .div) T

theorem missing {S Z E} {l : Library S Z E} {host op O} (h : AllAt O l host op) :
    ∃ (s : SortOp) (d : DedupOp), AllAt O (at32 l s d) host op ∧
      (∀ z, enumerate s d ≠ Result.ok (.Ok z)) := by
  refine ⟨@sorter l.sort,@dedupper l.dedup,?_,?_⟩
  · simpa only [at32,sorter,dedupper,extend,_root_.dite_true] using h
  · intro z hz
    obtain ⟨_,_,_,hs,_⟩ := (enum_iff _ _ _).mp hz
    simp only [sort16,sorter,extend,dite_eq_right widths] at hs
    simp at hs

theorem countermodel (O : Bytes → Block) :
    ∃ (s : SortOp) (d : DedupOp),
      AllAt O (at32 (referenceAt O) s d) (fun p => .ok (O (keyBytes p))) (@runAny) ∧
      ∀ z, enumerate s d ≠ Result.ok (.Ok z) :=
  missing (Prover9.reference_ok O)

#print axioms pinned_enum
#print axioms enum_iff
#print axioms widths
#print axioms missing
#print axioms countermodel
end
end V2.Prover10
