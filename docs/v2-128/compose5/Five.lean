import compose5.Images
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample Pool

open vault
def group (m v d a t : AI) := Array.make 5#usize [m,v,d,a,t]
def separate (m v d a t : AI) : Prop :=
  m.key ≠ v.key ∧
  m.key ≠ d.key ∧
  m.key ≠ a.key ∧
  m.key ≠ t.key ∧
  v.key ≠ d.key ∧
  v.key ≠ a.key ∧
  v.key ≠ t.key ∧
  d.key ≠ a.key ∧
  d.key ≠ t.key ∧
  a.key ≠ t.key
theorem different (eq : PoolPubkeyEqRow) {x y : PK} (h : x ≠ y) :
    AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq x y = .ok false := by
  obtain ⟨b,e,i⟩ := eq x y
  exact (Bool.eq_false_iff.mpr (mt i.mp h)) ▸ e

theorem same (eq : PoolPubkeyEqRow) (x : PK) :
    core.cmp.PartialEq.ne.trait_default
      AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey x x = .ok false := by
  obtain ⟨b,e,i⟩ := eq x x
  rw [i.mpr rfl] at e
  unfold core.cmp.PartialEq.ne.trait_default
  simp [core.cmp.PartialEq.ne.default,e]

theorem five_ok (eq : PoolPubkeyEqRow) {m v d a t : AI} (h : separate m v d a t) :
    exact_five_withdrawal_accounts (group m v d a t).to_slice =
      .ok (.Ok (group m v d a t), fun _ => ()) := by
  obtain ⟨mv,md,ma,mt,vd,va,vt,da,dt,at'⟩ := h
  let f := (group m v d a t).to_slice
  have size : f.len = 5#usize := rfl
  have i0 : f.index_usize 0#usize = .ok m := rfl
  have i1 : f.index_usize 1#usize = .ok v := rfl
  have i2 : f.index_usize 2#usize = .ok d := rfl
  have i3 : f.index_usize 3#usize = .ok a := rfl
  have i4 : f.index_usize 4#usize = .ok t := rfl
  change exact_five_withdrawal_accounts f = _
  unfold exact_five_withdrawal_accounts
  simp only [size,bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,i0,i1,i2,i3,i4,bind_ok,
    different eq mv,
    different eq md,
    different eq ma,
    different eq mt,
    different eq vd,
    different eq va,
    different eq vt,
    different eq da,
    different eq dt,
    different eq at']
  <;> rfl
#print axioms five_ok
end V2.Compose.Step3.Capture
