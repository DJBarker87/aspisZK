import CompilerRowCopyHelper22
import I3BoundedRange
import I3DotChunkModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

instance instInhabitedCopyLogUpRow22 : Inhabited aspis_statement.logup.CopyLogUpRow :=
  ⟨{producer_values:=Array.repeat 2#usize aspis_core.field.QM31.ZERO,
    producer_weights:=Array.repeat 2#usize aspis_core.field.M31.ZERO,
    consumer_values:=Array.repeat 2#usize aspis_core.field.QM31.ZERO,
    consumer_weights:=Array.repeat 2#usize aspis_core.field.M31.ZERO}⟩

/-- Per-row statement a successful `build_copy_logup_helper` carries for each row. -/
def HelperRowsOk (rows : Slice aspis_statement.logup.CopyLogUpRow) (chi : aspis_core.field.QM31)
    (helper : alloc.vec.Vec aspis_core.field.QM31) (n : Nat) : Prop :=
  helper.val.length=n ∧ ∀ u : Usize, u.val<n → ∃ out,
    aspis_statement.logup.copy_logup_helper_row rows.val[u.val]! u chi=ok (.Ok out) ∧ helper.val[u.val]! = out

def HelperInv (rows : Slice aspis_statement.logup.CopyLogUpRow) (chi : aspis_core.field.QM31) (n : Nat)
    (p : core.ops.range.Range Usize × alloc.vec.Vec aspis_core.field.QM31) : Prop :=
  p.1.end.val=n ∧ p.1.start.val≤n ∧ HelperRowsOk rows chi p.2 p.1.start.val

def HelperPost (rows : Slice aspis_statement.logup.CopyLogUpRow) (chi : aspis_core.field.QM31) (n : Nat)
    (q : alloc.vec.Vec aspis_core.field.QM31 × Option aspis_statement.logup.LogUpError) : Prop :=
  q.2=none → HelperRowsOk rows chi q.1 n

def HelperStepPost (rows : Slice aspis_statement.logup.CopyLogUpRow) (chi : aspis_core.field.QM31) (n : Nat) :
    ControlFlow (core.ops.range.Range Usize × alloc.vec.Vec aspis_core.field.QM31)
      (alloc.vec.Vec aspis_core.field.QM31 × Option aspis_statement.logup.LogUpError) → Prop
  | .cont x' => HelperInv rows chi n x'
  | .done y => HelperPost rows chi n y

theorem helper_vec_push (v v1 : alloc.vec.Vec aspis_core.field.QM31) (x : aspis_core.field.QM31)
    (hl : v.val.length≤1024) (h : alloc.vec.Vec.push v x=ok v1) : v1.val=v.val++[x] := by
  have cap : v.val.length<Usize.max := by scalar_tac
  obtain ⟨out,hout,vals⟩ := I2.spec_return7 _ _ (alloc.vec.Vec.push_spec v x cap)
  have : out=v1 := Result.ok_injective (hout.symm.trans h)
  subst this
  exact vals

theorem helper_body_step (rows : Slice aspis_statement.logup.CopyLogUpRow) (chi : aspis_core.field.QM31)
    (n : Nat) (hn : n≤1024) (hlen : rows.val.length=n)
    (p : core.ops.range.Range Usize × alloc.vec.Vec aspis_core.field.QM31) (hp : HelperInv rows chi n p) :
    I1.Returns (HelperStepPost rows chi n)
      (aspis_statement.logup.build_copy_logup_helper_loop.body rows chi p.1 p.2) := by
  obtain ⟨hend,hstart,hlenv,hrows⟩ := hp
  intro cf hcf
  unfold aspis_statement.logup.build_copy_logup_helper_loop.body at hcf
  obtain ⟨⟨o,iter1⟩,hnext,hcf⟩ := I1.bind_returns _ _ _ hcf
  cases o with
  | none =>
    have hs := bounded_next_none n hn p.1 iter1 hend hstart hnext
    try simp only at hcf
    cases Result.ok_injective hcf
    dsimp only [HelperStepPost]
    intro _
    refine ⟨?_,?_⟩
    · rw [hlenv,hs]
    · intro u hu
      rw [hs] at hrows
      exact hrows u hu
  | some k =>
    obtain ⟨hk,hs1,he1,hlt⟩ := bounded_next_some n hn p.1 iter1 k hend hstart hnext
    try simp only at hcf
    obtain ⟨clur,hclur,hcf⟩ := I1.bind_returns _ _ _ hcf
    have eclur := slice_index_read_i3 rows k clur hclur
    obtain ⟨r,hr,hcf⟩ := I1.bind_returns _ _ _ hcf
    cases r with
    | Err e =>
      simp only at hcf
      cases Result.ok_injective hcf
      dsimp only [HelperStepPost]
      intro h; simp at h
    | Ok value =>
      simp only at hcf
      obtain ⟨helper1,hpush,hcf⟩ := I1.bind_returns _ _ _ hcf
      cases Result.ok_injective hcf
      dsimp only [HelperStepPost]
      have hv := helper_vec_push p.2 helper1 value (by omega) hpush
      dsimp only [HelperInv,HelperRowsOk]
      refine ⟨by rw [he1]; exact hend,by omega,?_,?_⟩
      · rw [hv]; simp [hlenv,hs1]
      · intro u hu
        rw [hs1] at hu
        by_cases hulast : u.val=p.1.start.val
        · have huk : u=k := by apply UScalar.eq_of_val_eq; rw [hulast,hk]
          subst huk
          refine ⟨value,?_,?_⟩
          · rw [← eclur]; exact hr
          · rw [hv]
            simp [hlenv,hulast]
        · have hu' : u.val<p.1.start.val := by omega
          obtain ⟨out,hout,hget⟩ := hrows u hu'
          refine ⟨out,hout,?_⟩
          have hlt' : u.val<p.2.val.length := by omega
          rw [hv]
          simp only [List.getElem!_eq_getElem?_getD,List.getElem?_append_left hlt'] at hget ⊢
          exact hget

theorem build_copy_logup_helper_rows (rows : Slice aspis_statement.logup.CopyLogUpRow)
    (chi : aspis_core.field.QM31) (n : Nat) (hn : n≤1024) (hlen : rows.val.length=n)
    (helper : alloc.vec.Vec aspis_core.field.QM31)
    (success : aspis_statement.logup.build_copy_logup_helper rows chi=ok (.Ok helper)) :
    HelperRowsOk rows chi helper n := by
  have hrl : (Slice.len rows).val=n := by simp [Slice.len,hlen]
  unfold aspis_statement.logup.build_copy_logup_helper at success
  simp only [bind_ok] at success
  obtain ⟨⟨h1,failure⟩,hloop,success⟩ := I1.bind_returns _ _ _ success
  have hf : failure=none := by
    cases failure with
    | none => rfl
    | some e => simp at success
  subst hf
  have hpost : HelperPost rows chi n (h1,none) := by
    unfold aspis_statement.logup.build_copy_logup_helper_loop at hloop
    exact I1.loop_return_invariant
      (fun p : core.ops.range.Range Usize × alloc.vec.Vec aspis_core.field.QM31 =>
        aspis_statement.logup.build_copy_logup_helper_loop.body rows chi p.1 p.2)
      (HelperInv rows chi n) (HelperPost rows chi n)
      (fun x hx y hy => by
        have h := helper_body_step rows chi n hn hlen x hx y hy
        cases y with
        | cont a => exact h
        | done b => exact h)
      ({start:=0#usize,«end»:=Slice.len rows},alloc.vec.Vec.with_capacity aspis_core.field.QM31 (Slice.len rows))
      ⟨hrl,by simp,by simp [HelperRowsOk,alloc.vec.Vec.with_capacity,alloc.vec.Vec.new]⟩ _ hloop
  have hh : h1=helper := by
    simp at success
    exact success
  subst hh
  exact hpost rfl

#print axioms build_copy_logup_helper_rows
end I3
