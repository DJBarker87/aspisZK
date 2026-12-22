import Layout14
import f10.Canonical
noncomputable section
namespace V2.Coupling.Canonical14
open Aeneas Aeneas.Std
open V2.ProverRefine2 (bind_lift)
open V2.Prover8.Term V2.Funds5P.InitState
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

abbrev Words := Array U32 10#usize
def Clean (d : Words) (n : ℕ) := ∀ j < n, ∀ m, d.val[j]? = some m → m.val < P24

section
open AspisV2Pool aspis_statement.poseidon24 aspis_statement.pool_v1.f5w24_types

private theorem readLoop (b : Array U8 40#usize) (d : Words) (n : ℕ) (i : Usize)
    (a : Words) (bound : n + i.val = 10) (old : Clean a i.val)
    (h : decode_digest24_canonical_loop b a i = .ok (.Ok d)) : Clean d 10 := by
  induction n generalizing i a with
  | zero =>
    have atEnd : i.val = 10 := by omega
    unfold decode_digest24_canonical_loop at h
    rw [loop.eq_1] at h
    dsimp only at h
    rw [decode_digest24_canonical_loop.body,POSEIDON24_DIGEST_ELEMS] at h
    simp only [
      ite_eq_right (show ¬ i < 10#usize by scalar_tac),bind_ok] at h
    have eq : a = d := core.result.Result.Ok.inj (Result.ok_injective h)
    rwa [← eq,← atEnd]
  | succ n ih =>
    have lt : i.val < 10 := by omega
    unfold decode_digest24_canonical_loop at h
    rw [loop.eq_1] at h
    dsimp only at h
    rw [decode_digest24_canonical_loop.body,POSEIDON24_DIGEST_ELEMS] at h
    simp only [
      ite_eq_left (show i < 10#usize by scalar_tac),bind_lift,Std.bind_assoc] at h
    iterate 4
      obtain ⟨_,_,h⟩ := bind_result h
    split at h
    · simp at h
    rename_i good
    simp only [Std.bind_assoc,bind_ok] at h
    obtain ⟨a',ha,h⟩ := bind_result h
    have next := usize_wrapping_add_val i 1#usize (by scalar_tac)
    apply ih (Usize.wrapping_add i 1#usize) a' (by rw [next]; simp; omega) _ h
    have hi : i.val < a.val.length := by rw [a.property]; exact lt
    simp [Array.update,List.getElem?_eq_getElem hi] at ha
    subst a'
    intro j hj m hm
    simp only [Array.from_val,List.getElem?_set] at hm
    by_cases eq : i.val = j
    · subst j
      simp [lt] at hm
      subst m
      rw [← m31_P_val]
      exact lt_of_not_ge good
    · exact old j (by rw [next] at hj; change j < i.val + 1 at hj; omega) m (by simpa [eq,Ne.symm eq] using hm)

theorem decoded (b : Array U8 40#usize) (d : Words)
    (h : decode_digest24_canonical b = .ok (.Ok d)) : Clean d 10 :=
  readLoop b d 10 0#usize _ rfl (fun j hj => by simp at hj) h

theorem derivedLane (d : Words) (ok : Clean d 10) (m : U32) (h : d.val[0]? = some m) :
    pair_forest_output_lane_24 d = .ok (.Ok (UScalar.cast .U8 m &&& 7#u8)) := by
  rw [pair_forest_output_lane_24,digest24_canonical_of_lt d ok,bind_ok]
  simp only [ite_true,array_index_usize_eq d 0#usize m h,bind_ok,bind_lift]
end

section
open AspisV2Prover aspis_statement.poseidon24 aspis_statement.pool_v1.f5w24_types

private theorem checked (d : Words) (h : digest24_canonical d = .ok true) : Clean d 10 := by
  intro j hj
  suffices ∀ n (i : Usize), n + i.val = j →
      digest24_canonical_loop d i = .ok true →
      ∀ m, d.val[j]? = some m → m.val < P24 from this j 0#usize rfl h
  intro n
  induction n with
  | zero =>
    intro i eq run m hm
    have hit : i.val = j := by omega
    unfold digest24_canonical_loop at run
    rw [loop.eq_1] at run
    rw [digest24_canonical_loop.body,POSEIDON24_DIGEST_ELEMS] at run
    simp only [
      ite_eq_left (show i < 10#usize by scalar_tac),
      array_index_usize_eq d i m (by rwa [hit]),bind_ok] at run
    split at run
    · simp at run
    · rename_i ge
      unfold aspis_core.field.P at ge
      exact lt_of_not_ge ge
  | succ n ih =>
    intro i eq run
    have lt : i.val < 10 := by omega
    obtain ⟨m,hm⟩ : ∃ m, d.val[i.val]? = some m :=
      ⟨_, List.getElem?_eq_getElem (by rw [d.property]; exact lt)⟩
    unfold digest24_canonical_loop at run
    rw [loop.eq_1] at run
    rw [digest24_canonical_loop.body,POSEIDON24_DIGEST_ELEMS] at run
    simp only [
      ite_eq_left (show i < 10#usize by scalar_tac),array_index_usize_eq d i m hm,bind_ok] at run
    split at run
    · simp at run
    · simp only [bind_lift,bind_ok] at run
      apply ih (Usize.wrapping_add i 1#usize) _ run
      rw [usize_wrapping_add_val _ _ (by scalar_tac)]
      simp; omega

def fields : PaymentPublic24 → Prop
  | .PrivateTransfer p => p.asset_id.val < P24 ∧ Clean p.anchor_root 10 ∧ Clean p.nullifier 10 ∧
      Clean p.recipient_commitment 10 ∧ Clean p.change_commitment 10 ∧ p.fee_amount.val < 2^30
  | .Withdrawal p => p.asset_id.val < P24 ∧ Clean p.anchor_root 10 ∧ Clean p.nullifier 10 ∧
      Clean p.change_commitment 10 ∧ p.fee_amount.val < 2^30 ∧ 0 < p.amount.val ∧ p.amount.val < 2^30

set_option hygiene false in
local macro "passed" : tactic => `(tactic| (
  obtain ⟨b,_,h⟩ := bind_result h
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h <;> try cases Result.ok_injective h))
set_option hygiene false in
local macro "canonical" ident:ident : tactic => `(tactic| (
  obtain ⟨b,hb,h⟩ := bind_result h
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h
  · cases Result.ok_injective h
  have $ident := checked _ hb))

theorem validated (p : PaymentPublic24) (h : p.validate = .ok (.Ok ())) : fields p := by
  cases p <;> simp only [PaymentPublic24.validate,fields] at *
  · passed
    passed
    split at h
    · cases Result.ok_injective h
    rename_i asset
    canonical anchor
    canonical nf
    canonical recipient
    canonical change
    obtain ⟨lim,hl,h⟩ := bind_result h
    have val : lim = 1073741824#u32 := Result.ok_injective (hl.symm.trans (by unfold aspis_statement.spend.VALUE_LIMIT; rfl))
    subst lim
    split at h
    · cases Result.ok_injective h
    rename_i fee
    unfold aspis_core.field.P at asset
    exact ⟨lt_of_not_ge asset,anchor,nf,recipient,change,lt_of_not_ge fee⟩
  · passed
    passed
    split at h
    · cases Result.ok_injective h
    rename_i asset
    split at h
    · cases Result.ok_injective h
    rename_i nz
    obtain ⟨lim,hl,h⟩ := bind_result h
    have val : lim = 1073741824#u32 := Result.ok_injective (hl.symm.trans (by unfold aspis_statement.spend.VALUE_LIMIT; rfl))
    subst lim
    split at h
    · cases Result.ok_injective h
    rename_i amount
    passed
    canonical anchor
    canonical nf
    canonical change
    split at h
    · cases Result.ok_injective h
    rename_i fee
    unfold aspis_core.field.P at asset
    exact ⟨lt_of_not_ge asset,anchor,nf,change,lt_of_not_ge fee,by scalar_tac,lt_of_not_ge amount⟩
end
#print axioms decoded
#print axioms derivedLane
#print axioms validated
end V2.Coupling.Canonical14
