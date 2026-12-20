import Meter
import RowBody
import Coeff
import SlotLayout

namespace V2.Campaign.Meter
open Aeneas Aeneas.Std AspisV2 V2.Refine V2.Refine.Explicit
open AspisV2.aspis_r1_cost_probe f5w24_format
open ControlFlow
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

theorem quiet {α : Type} {n} {P : α → ℕ → Prop} {x : Result α}
    (h : ∀ a, P a n) : Pays (.silent x) n P := skip fun a _ => h a

theorem addSmall (x y : Usize) (h : x.val + y.val ≤ 12000) :
    (Usize.wrapping_add x y).val = x.val + y.val := by
  rw [Usize.wrapping_add_val_eq]
  have big := UScalar.hSize 12000#usize
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt h big)

theorem addByte (x : U8) (h : x.val < 30) :
    (U8.wrapping_add x 1#u8).val = x.val + 1 := by
  rw [U8.wrapping_add_val_eq, UScalar.ofNatCore_val_eq]
  apply Nat.mod_eq_of_lt
  rw [UScalar.size_def]
  change x.val + 1 < 256
  omega

open Lean Elab Tactic in
elab "branchProgram" : tactic => withMainContext do
  let goal ← Meta.whnfR (← getMainTarget)
  unless goal.isAppOf ``Pays do failure
  let x ← Meta.whnfR goal.getAppArgs[1]!
  if let some nm := x.getAppFn.constName? then
    if (`V2.Refine.Explicit).isPrefixOf nm && !nm.toString.contains "match" then failure
  evalTactic (← `(tactic| split))

macro "walk" : tactic => `(tactic|
  repeat' first
    | with_reducible_and_instances apply V2.Campaign.Meter.seq
    | with_reducible_and_instances apply V2.Campaign.Meter.ret
    | (with_reducible_and_instances apply quiet) <;> (intro)
    | ((with_reducible_and_instances apply pay) <;> (first | (intro) | decide | omega))
    | exact True.intro
    | branchProgram)

set_option maxHeartbeats 1500000

theorem absorb : ∀ t r v, Cost (TranscriptF5_absorb t r v) 1 := by
  intros
  unfold Cost TranscriptF5_absorb hostInto
  walk

#print axioms absorb

macro "bill " t:term : tactic => `(tactic|
  (with_reducible_and_instances refine spend $t ?_ ?_) <;>
    (first | (intro) | decide | omega))

theorem block : ∀ t r v, Cost (TranscriptF5_block t r v) 3 := by
  intros
  unfold Cost TranscriptF5_block hostInto
  apply V2.Campaign.Meter.seq
  bill (absorb _ _ _)
  walk

theorem scalarF : ∀ t r v b, Cost (TranscriptF5_scalar_f t r v b) 3 := by
  intros
  unfold Cost TranscriptF5_scalar_f
  apply V2.Campaign.Meter.seq
  bill (block _ _ _)
  walk

theorem scalarG : ∀ t r v b, Cost (TranscriptF5_scalar_g t r v b) 4 := by
  intros
  unfold Cost TranscriptF5_scalar_g hostInto
  apply V2.Campaign.Meter.seq
  bill (absorb _ _ _)
  walk

theorem initial : ∀ s f t, Cost (TranscriptF5_new s f t) 1 := by
  intros
  unfold Cost TranscriptF5_new hostDigest
  walk

theorem row : ∀ i b j s z v, Cost (read_row i b j s z v) 3 := by
  intros
  unfold Cost read_row hostInto
  walk

theorem tries : ∀ s buf b p c d, Cost (sample_ood_f_simul_loop0_loop0 s buf b p c d 0#u8) 16 := by
  intros
  unfold Cost sample_ood_f_simul_loop0_loop0
  apply iterate (fun (_,_,i) k => 16 ≤ i.val + k) (by simp)
  rintro ⟨a,x,i⟩ k (hk : 16 ≤ i.val + k)
  dsimp only [sample_ood_f_simul_loop0_loop0_body, hostInto, Aeneas.Std.lift]
  split
  · rename_i ht
    have lt : i.val < 16 := by rw [f5w24_verify.OOD_MAX_ATTEMPTS] at ht; exact ht
    walk
    simp only [step,addByte i (by omega)]
    omega
  · walk

#print axioms row
#print axioms tries

theorem outside : ∀ s buf b p c, Cost (sample_ood_f_simul_loop0 s buf b p c 0#u8) 49 := by
  intros
  unfold Cost sample_ood_f_simul_loop0
  apply iterate (fun (_,_,_,_,i) k => 1 ≤ k ∧ 49 ≤ 16*i.val + k) (by simp)
  rintro ⟨a,x,y,z,i⟩ k ⟨hk₀,hk⟩
  dsimp only [sample_ood_f_simul_loop0_body, hostInto, Aeneas.Std.lift]
  split
  · rename_i ht
    have lt : i.val < 3 := ht
    walk
    bill (tries _ _ _ _ _ _)
    walk
    simp only [step,addByte i (by omega)]
    omega
  · walk

theorem affineLoop : ∀ t a b c d, Cost (TranscriptF5_sample_affine_g_loop t a b c d 1#usize) 58 := by
  intros
  unfold Cost TranscriptF5_sample_affine_g_loop
  apply iterate (fun (_,_,_,_,i) k => 60 ≤ 2*i.val + k) (by simp)
  rintro ⟨a,x,y,z,i⟩ k (hk : 60 ≤ 2*i.val + k)
  dsimp only [TranscriptF5_sample_affine_g_loop_body, hostInto, Aeneas.Std.lift]
  split
  · rename_i ht
    have lt : i.val < 30 := by rw [COLS] at ht; exact ht
    have plus := addSmall i 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    walk
    simp only [step,plus,UScalar.ofNatCore_val_eq]
    omega
  · walk

theorem scanLoop : ∀ t a b c d e f, Cost (TranscriptF5_queries_loop0 t a b c d e f 0#usize) 16 := by
  intros
  unfold Cost TranscriptF5_queries_loop0
  apply iterate (fun (_,_,_,_,_,_,i) k => 16 ≤ 2*i.val + k) (by simp)
  rintro ⟨a,b,c,d,e,f,i⟩ k (hk : 16 ≤ 2*i.val + k)
  dsimp only [TranscriptF5_queries_loop0_body, hostInto, Aeneas.Std.lift]
  split
  · rename_i ht
    have lt : i.val < 8 := ht
    have plus := addSmall i 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    walk
    simp only [step,plus,UScalar.ofNatCore_val_eq]
    omega
  · walk

theorem rows : ∀ b s t w a, Cost (read_rows b s t w a) 81 := by
  intros
  unfold Cost read_rows
  apply V2.Campaign.Meter.seq
  unfold read_rows_loop
  apply iterate (fun (it,_,_,_,_,_) k => ∃ i, it = rowRange i ∧ i.val ≤ 27 ∧
    81 ≤ 3*i.val + k) (by exact ⟨0#u8,rfl,by decide,by simp⟩)
  rintro ⟨it,u,v,x,y,z⟩ k ⟨i,rfl,hi,hk⟩
  by_cases h : i.val < 27
  · obtain ⟨j,hj,next⟩ := row_next i h
    dsimp only [read_rows_loop_body]
    rw [next]
    walk
    bill (row _ _ _ _ _ _)
    walk
    all_goals first | exact ⟨j,rfl,by omega,by omega⟩ | (dsimp only [step]; walk)
  · have eq : i = 27#u8 := UScalar.val_eq_imp _ _ (by simp only [UScalar.ofNatCore_val_eq]; omega)
    subst i
    dsimp only [read_rows_loop_body]
    rw [row_done]
    walk
    dsimp only [step]
    walk

#print axioms rows
#print axioms scanLoop
#print axioms affineLoop
#print axioms outside

end
end V2.Campaign.Meter
