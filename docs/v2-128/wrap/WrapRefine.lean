import AspisV2Wrap.Funs
import AspisV2.Funs
import AspisV2Prover.Funs

/-!
# WrapRefine — V2-PIN-5 Refinement for `AspisV2Wrap` (`v2-browser-wallet`)

Proves the statement-construction half of V1's `WrapD` refinement directly against the
unmodified Charon/Aeneas translation `AspisV2Wrap` of `v2-browser-wallet`, wired to pinned
`V2-PIN-5` `AspisV2` (`323ccaad`) and `AspisV2Prover` (`6dd16b61`):

1. **Structural bijections** between `AspisV2Wrap`'s `PrivateTransferPublic24`,
   `WithdrawalPublic24`, `PaymentPublic24`, `PairLiveSnapshot24`,
   `PairVerifiedAfterstate24`, `PairLatePublicStatement24`, and
   `PairForestTerminalStatement24` and the corresponding types in `AspisV2Prover`
   and `AspisV2` (`from_to` and `to_from` proved by `cases`/`rfl`).
2. **Exact Option B3 `PaymentPublic24.validate` refinement**: proves
   `digest24_canonical` and 32-byte `PartialEqArray.eq` from their pinned pure
   definitions, proves `AspisV2Wrap.PaymentPublic24.validate pub = ok (.Ok ())` iff
   `PaymentPublic24Valid (toProverPayment pub)` (matching `PublicBytesRefine.lean`),
   proves pointwise equivalence with `AspisV2Prover.PaymentPublic24.validate`, and
   proves explicit Option B3 acceptance when `cm[9] = 0`.
3. **Exact `PaymentPublic24.encode` soundness/rejection** relative to `validate`.
4. **Exact `note_format_v2` Option D1 + Option B3 + `AS2D` v2 specifications** for
   `NoteOpening24.new`, `NoteOpening24.from_digests`, `note_matches_spending_key_24`,
   `compute_note_commitment_24`, `derive_note_nullifier_24`, `derive_output_salts_24`,
   `derive_deposit_salt_24`, `construct_deposit_note_24_at`,
   `construct_transfer_outputs_24` (both `change_value > 0` and `change_value = 0`),
   and `construct_withdrawal_change_24` (both `change_value > 0` and `change_value = 0`).
5. **End-to-end wrapper statement-construction theorems** connecting
   `construct_transfer_outputs_24` and `construct_withdrawal_change_24` to validated
   `PaymentPublic24` values satisfying `PaymentPublic24Valid`.
6. **Pure retry / nonce-store specification** corresponding line-for-line to
   `crates/aspis-r1-cost-probe/src/f5w24_prover.rs:2060-2090` (whose direct Aeneas
   translation is blocked by `PrePasses.ml:575`: early returns inside loops),
   proving non-`S2` rejection, fail-closed `getrandom`/`reserve` ordering, the
   8-attempt stopping rule, and pairwise distinctness of consumed seeds under a
   duplicate-rejecting nonce store.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section
namespace V2.WrapRefine

open Aeneas Aeneas.Std Result ControlFlow
open AspisV2Wrap
open AspisV2Wrap.aspis_statement.pool_v1.f5w24_types
open AspisV2Wrap.note_format_v2

/-! ## 1. Structural bijections (`AspisV2Wrap` ↔ `AspisV2Prover` ↔ `AspisV2`) -/

abbrev WrapTransfer := AspisV2Wrap.aspis_statement.pool_v1.f5w24_types.PrivateTransferPublic24
abbrev WrapWithdrawal := AspisV2Wrap.aspis_statement.pool_v1.f5w24_types.WithdrawalPublic24
abbrev WrapPayment := AspisV2Wrap.aspis_statement.pool_v1.f5w24_types.PaymentPublic24
abbrev WrapLiveSnapshot := AspisV2Wrap.aspis_statement.pool_v1.f5w24_types.PairLiveSnapshot24
abbrev WrapAfterstate := AspisV2Wrap.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24
abbrev WrapLatePublic := AspisV2Wrap.aspis_statement.pool_v1.f5w24_types.PairLatePublicStatement24
abbrev WrapStatement := AspisV2Wrap.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24

abbrev ProverTransfer := AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PrivateTransferPublic24
abbrev ProverWithdrawal := AspisV2Prover.aspis_statement.pool_v1.f5w24_types.WithdrawalPublic24
abbrev ProverPayment := AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24
abbrev ProverLiveSnapshot := AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PairLiveSnapshot24
abbrev ProverAfterstate := AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24
abbrev ProverLatePublic := AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PairLatePublicStatement24
abbrev ProverStatement := AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24

abbrev VerifierTransfer := AspisV2.aspis_statement.pool_v1.f5w24_types.PrivateTransferPublic24
abbrev VerifierWithdrawal := AspisV2.aspis_statement.pool_v1.f5w24_types.WithdrawalPublic24
abbrev VerifierPayment := AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24

def toProverTransfer (p : WrapTransfer) : ProverTransfer :=
  { pool := p.pool
    deployment_domain := p.deployment_domain
    anchor_sequence := p.anchor_sequence
    anchor_root := p.anchor_root
    nullifier := p.nullifier
    asset_id := p.asset_id
    recipient_commitment := p.recipient_commitment
    change_commitment := p.change_commitment
    fee_amount := p.fee_amount
    fee_payout_token_account := p.fee_payout_token_account
    delivery_digest := p.delivery_digest }

def fromProverTransfer (p : ProverTransfer) : WrapTransfer :=
  { pool := p.pool
    deployment_domain := p.deployment_domain
    anchor_sequence := p.anchor_sequence
    anchor_root := p.anchor_root
    nullifier := p.nullifier
    asset_id := p.asset_id
    recipient_commitment := p.recipient_commitment
    change_commitment := p.change_commitment
    fee_amount := p.fee_amount
    fee_payout_token_account := p.fee_payout_token_account
    delivery_digest := p.delivery_digest }

def toProverWithdrawal (p : WrapWithdrawal) : ProverWithdrawal :=
  { pool := p.pool
    deployment_domain := p.deployment_domain
    anchor_sequence := p.anchor_sequence
    anchor_root := p.anchor_root
    nullifier := p.nullifier
    asset_id := p.asset_id
    amount := p.amount
    destination_token_account := p.destination_token_account
    change_commitment := p.change_commitment
    fee_amount := p.fee_amount
    fee_payout_token_account := p.fee_payout_token_account
    delivery_digest := p.delivery_digest }

def fromProverWithdrawal (p : ProverWithdrawal) : WrapWithdrawal :=
  { pool := p.pool
    deployment_domain := p.deployment_domain
    anchor_sequence := p.anchor_sequence
    anchor_root := p.anchor_root
    nullifier := p.nullifier
    asset_id := p.asset_id
    amount := p.amount
    destination_token_account := p.destination_token_account
    change_commitment := p.change_commitment
    fee_amount := p.fee_amount
    fee_payout_token_account := p.fee_payout_token_account
    delivery_digest := p.delivery_digest }

def toProverPayment : WrapPayment → ProverPayment
  | .PrivateTransfer p => .PrivateTransfer (toProverTransfer p)
  | .Withdrawal p => .Withdrawal (toProverWithdrawal p)

def fromProverPayment : ProverPayment → WrapPayment
  | .PrivateTransfer p => .PrivateTransfer (fromProverTransfer p)
  | .Withdrawal p => .Withdrawal (fromProverWithdrawal p)

def toVerifierTransfer (p : WrapTransfer) : VerifierTransfer :=
  { pool := p.pool
    deployment_domain := p.deployment_domain
    anchor_sequence := p.anchor_sequence
    anchor_root := p.anchor_root
    nullifier := p.nullifier
    asset_id := p.asset_id
    recipient_commitment := p.recipient_commitment
    change_commitment := p.change_commitment
    fee_amount := p.fee_amount
    fee_payout_token_account := p.fee_payout_token_account
    delivery_digest := p.delivery_digest }

def fromVerifierTransfer (p : VerifierTransfer) : WrapTransfer :=
  { pool := p.pool
    deployment_domain := p.deployment_domain
    anchor_sequence := p.anchor_sequence
    anchor_root := p.anchor_root
    nullifier := p.nullifier
    asset_id := p.asset_id
    recipient_commitment := p.recipient_commitment
    change_commitment := p.change_commitment
    fee_amount := p.fee_amount
    fee_payout_token_account := p.fee_payout_token_account
    delivery_digest := p.delivery_digest }

def toVerifierWithdrawal (p : WrapWithdrawal) : VerifierWithdrawal :=
  { pool := p.pool
    deployment_domain := p.deployment_domain
    anchor_sequence := p.anchor_sequence
    anchor_root := p.anchor_root
    nullifier := p.nullifier
    asset_id := p.asset_id
    amount := p.amount
    destination_token_account := p.destination_token_account
    change_commitment := p.change_commitment
    fee_amount := p.fee_amount
    fee_payout_token_account := p.fee_payout_token_account
    delivery_digest := p.delivery_digest }

def fromVerifierWithdrawal (p : VerifierWithdrawal) : WrapWithdrawal :=
  { pool := p.pool
    deployment_domain := p.deployment_domain
    anchor_sequence := p.anchor_sequence
    anchor_root := p.anchor_root
    nullifier := p.nullifier
    asset_id := p.asset_id
    amount := p.amount
    destination_token_account := p.destination_token_account
    change_commitment := p.change_commitment
    fee_amount := p.fee_amount
    fee_payout_token_account := p.fee_payout_token_account
    delivery_digest := p.delivery_digest }

def toVerifierPayment : WrapPayment → VerifierPayment
  | .PrivateTransfer p => .PrivateTransfer (toVerifierTransfer p)
  | .Withdrawal p => .Withdrawal (toVerifierWithdrawal p)

def fromVerifierPayment : VerifierPayment → WrapPayment
  | .PrivateTransfer p => .PrivateTransfer (fromVerifierTransfer p)
  | .Withdrawal p => .Withdrawal (fromVerifierWithdrawal p)

def toProverLiveSnapshot (s : WrapLiveSnapshot) : ProverLiveSnapshot :=
  { pool := s.pool
    deployment_domain := s.deployment_domain
    sequence := s.sequence
    next_pair_index := s.next_pair_index
    current_root := s.current_root
    frontier := s.frontier }

def toProverAfterstate (a : WrapAfterstate) : ProverAfterstate :=
  { next_pair_index := a.next_pair_index
    next_root := a.next_root
    next_frontier := a.next_frontier }

def toProverLatePublic (l : WrapLatePublic) : ProverLatePublic :=
  { live_snapshot := toProverLiveSnapshot l.live_snapshot
    candidate_afterstate := toProverAfterstate l.candidate_afterstate
    output_lane := l.output_lane
    checkpoint_sequence := l.checkpoint_sequence }

def toProverStatement (s : WrapStatement) : ProverStatement :=
  { payment := toProverPayment s.payment
    transition := toProverLatePublic s.transition }

@[simp] theorem fromProverPayment_toProverPayment (p : WrapPayment) :
    fromProverPayment (toProverPayment p) = p := by
  cases p <;> rfl

@[simp] theorem toProverPayment_fromProverPayment (p : ProverPayment) :
    toProverPayment (fromProverPayment p) = p := by
  cases p <;> rfl

@[simp] theorem fromVerifierPayment_toVerifierPayment (p : WrapPayment) :
    fromVerifierPayment (toVerifierPayment p) = p := by
  cases p <;> rfl

@[simp] theorem toVerifierPayment_fromVerifierPayment (p : VerifierPayment) :
    toVerifierPayment (fromVerifierPayment p) = p := by
  cases p <;> rfl

/-! ## 2. Pure helpers for `VALUE_LIMIT`, `digest24_canonical`, and `PartialEqArray.eq` -/

abbrev Digest24 := Array AspisV2Wrap.aspis_core.field.M31 10#usize

def Digest24CanonicalProp (d : Digest24) : Prop :=
  ∀ i : Fin 10,
    (d.val[i.val]'(by rw [d.property]; exact i.isLt)).val < AspisV2Wrap.aspis_core.field.P.val

theorem wrap_p_eq_prover_p :
    AspisV2Wrap.aspis_core.field.P = AspisV2Prover.aspis_core.field.P := by
  unfold AspisV2Wrap.aspis_core.field.P AspisV2Prover.aspis_core.field.P; rfl

theorem wrap_value_limit_ok :
    AspisV2Wrap.aspis_statement.spend.VALUE_LIMIT = ok (1073741824#u32) := by
  unfold AspisV2Wrap.aspis_statement.spend.VALUE_LIMIT
  change UScalar.shiftLeft_IScalar 1#u32 30#i32 = ok 1073741824#u32
  unfold UScalar.shiftLeft_IScalar
  rw [ite_eq_left (by decide : (30#i32).val ≥ 0)]
  unfold UScalar.shiftLeft
  rw [ite_eq_left (by decide : (30#i32).val.toNat < UScalarTy.U32.numBits)]
  exact congrArg ok (UScalar.val_eq_imp _ _ (by
    change ((1#u32).bv <<< 30).toNat = 1073741824; decide))

theorem prover_value_limit_ok :
    AspisV2Prover.aspis_statement.spend.VALUE_LIMIT = ok (1073741824#u32) := by
  unfold AspisV2Prover.aspis_statement.spend.VALUE_LIMIT
  change UScalar.shiftLeft_IScalar 1#u32 30#i32 = ok 1073741824#u32
  unfold UScalar.shiftLeft_IScalar
  rw [ite_eq_left (by decide : (30#i32).val ≥ 0)]
  unfold UScalar.shiftLeft
  rw [ite_eq_left (by decide : (30#i32).val.toNat < UScalarTy.U32.numBits)]
  exact congrArg ok (UScalar.val_eq_imp _ _ (by
    change ((1#u32).bv <<< 30).toNat = 1073741824; decide))

/-- Invert a `Result.bind` equality to `ok y`. -/
private theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind x f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  induction x using Result.cases with
  | ret a =>
    exact ⟨a, rfl, by simpa only [bind_ok] using h⟩
  | vis e k =>
    simp at h
  | div =>
    simp at h

/-- Helper: step one iteration of `AspisV2Prover.aspis_statement.poseidon24.digest24_canonical_loop`. -/
private theorem digest24_canonical_loop_step (d : Digest24) (i : Usize) (hi : i.val ≤ 10) :
    AspisV2Prover.aspis_statement.poseidon24.digest24_canonical_loop d i =
      ok (decide (∀ k : ℕ, (hk : k < 10) → i.val ≤ k →
        (d.val[k]'(by rw [d.property]; exact hk)).val < AspisV2Prover.aspis_core.field.P.val)) := by
  have h10 : AspisV2Prover.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val = 10 := by
    simp only [AspisV2Prover.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS]; rfl
  have hmain : ∀ n (i : Usize), 10 - i.val = n → i.val ≤ 10 →
      AspisV2Prover.aspis_statement.poseidon24.digest24_canonical_loop d i =
        ok (decide (∀ k : ℕ, (hk : k < 10) → i.val ≤ k →
          (d.val[k]'(by rw [d.property]; exact hk)).val < AspisV2Prover.aspis_core.field.P.val)) := by
    intro n
    induction n with
    | zero =>
      intro i hn hi
      have heq : i.val = 10 := by omega
      unfold AspisV2Prover.aspis_statement.poseidon24.digest24_canonical_loop
      rw [loop]
      unfold AspisV2Prover.aspis_statement.poseidon24.digest24_canonical_loop.body
      have hnotlt : ¬ (i < AspisV2Prover.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS) := by
        show ¬ (i.val < AspisV2Prover.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val); omega
      rw [ite_eq_right hnotlt]
      simp only [bind_ok]
      apply congrArg ok
      symm
      rw [decide_eq_true_iff]
      intro k hk hik; omega
    | succ m ih =>
      intro i hn hi
      have hlt10 : i.val < 10 := by omega
      have hlen : i.val < d.val.length := by rw [d.property]; exact hlt10
      unfold AspisV2Prover.aspis_statement.poseidon24.digest24_canonical_loop
      rw [loop]
      unfold AspisV2Prover.aspis_statement.poseidon24.digest24_canonical_loop.body
      have hlt : i < AspisV2Prover.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS := by
        show i.val < AspisV2Prover.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS.val; omega
      rw [ite_eq_left hlt]
      have hidx : Array.index_usize d i = ok (d.val[i.val]'hlen) := by
        simp [Array.index_usize, List.getElem?_eq_getElem hlen]
      rw [hidx, bind_ok]
      by_cases hge : (d.val[i.val]'hlen) ≥ AspisV2Prover.aspis_core.field.P
      · rw [ite_eq_left hge]
        simp only [bind_ok]
        apply congrArg ok
        symm
        rw [decide_eq_false_iff_not]
        intro hall
        have h0 := hall i.val hlt10 (Nat.le_refl _)
        have hge' : AspisV2Prover.aspis_core.field.P.val ≤ (d.val[i.val]'hlen).val := hge
        omega
      · rw [ite_eq_right hge]
        have hltP : (d.val[i.val]'hlen).val < AspisV2Prover.aspis_core.field.P.val := by
          have : ¬ (AspisV2Prover.aspis_core.field.P.val ≤ (d.val[i.val]'hlen).val) := hge
          omega
        let i1 : Usize := UScalar.wrapping_add i 1#usize
        have hi1 : i1.val = i.val + 1 := by
          have hltMax : i.val + 1 < 2 ^ System.Platform.numBits := by
            rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
          show (i.val + 1) % 2 ^ System.Platform.numBits = i.val + 1
          exact Nat.mod_eq_of_lt hltMax
        have hlift : lift (Std.Usize.wrapping_add i 1#usize) = ok i1 := rfl
        simp only [hlift, bind_ok]
        have hrec := ih i1 (by omega) (by omega)
        change AspisV2Prover.aspis_statement.poseidon24.digest24_canonical_loop d i1 = _
        rw [hrec]
        apply congrArg ok
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_iff]
        constructor
        · intro h k hk hik
          by_cases he : k = i.val
          · subst he; exact hltP
          · exact h k hk (by omega)
        · intro h k hk hik
          exact h k hk (by omega)
  exact hmain (10 - i.val) i rfl hi

theorem wrap_digest24_canonical_ok_iff (d : Digest24) :
    ∃ b : Bool,
      AspisV2Wrap.aspis_statement.poseidon24.digest24_canonical d = ok b ∧
      (b = true ↔ Digest24CanonicalProp d) := by
  have heq : AspisV2Wrap.aspis_statement.poseidon24.digest24_canonical d =
      AspisV2Prover.aspis_statement.poseidon24.digest24_canonical d := rfl
  have hP : AspisV2Wrap.aspis_core.field.P.val = AspisV2Prover.aspis_core.field.P.val :=
    congrArg UScalar.val wrap_p_eq_prover_p
  refine ⟨decide (∀ k : ℕ, (hk : k < 10) → 0 ≤ k →
      (d.val[k]'(by rw [d.property]; exact hk)).val < AspisV2Prover.aspis_core.field.P.val), ?_, ?_⟩
  · rw [heq]
    unfold AspisV2Prover.aspis_statement.poseidon24.digest24_canonical
    exact digest24_canonical_loop_step d 0#usize (by decide)
  · simp only [decide_eq_true_iff]
    constructor
    · intro h i; rw [hP]; exact h i.val i.isLt (Nat.zero_le _)
    · intro h k hk _; rw [← hP]; exact h ⟨k, hk⟩

private theorem list_allM_u8_eq (l1 l2 : List U8) (hlen : l1.length = l2.length) :
    List.allM (fun x : U8 × U8 => ok (decide (x.1.val = x.2.val))) (l1.zip l2) =
      ok (decide (l1 = l2)) := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a t1 ih =>
    cases l2 with
    | nil => simp at hlen
    | cons b t2 =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.allM_cons]
      change (do
        let hd ← ok (decide (a.val = b.val))
        if hd then List.allM (fun x : U8 × U8 => ok (decide (x.1.val = x.2.val))) (t1.zip t2)
        else ok false) = ok (decide (a :: t1 = b :: t2))
      rw [bind_ok]
      by_cases hab : a = b
      · subst hab
        simp [ih t2 hlen]
      · have hne : a.val ≠ b.val := fun e => hab (UScalar.val_eq_imp _ _ e)
        simp [hab, hne]

private theorem listN_eq_of_val_eq {α : Type} :
    ∀ {n : ℕ} {l1 l2 : Data.ListN.ListN α n}, l1.toList = l2.toList → l1 = l2
  | 0, .nil, .nil, _ => rfl
  | _ + 1, .cons a t1, .cons b t2, h => by
    simp only [Data.ListN.ListN.toList, List.cons.injEq] at h
    rcases h with ⟨rfl, ht⟩
    rw [listN_eq_of_val_eq ht]

theorem wrap_array_eq_u8_ok_iff {N : Usize} (a b : Array U8 N) :
    ∃ r : Bool,
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok r ∧
      (r = true ↔ a = b) := by
  refine ⟨decide (a = b), ?_, by simp⟩
  simp only [core.array.equality.PartialEqArray.eq, liftFun2, a.property, b.property, ↓reduceIte]
  have hfn : (fun x : U8 × U8 =>
      (ok (core.cmp.impls.PartialEqU8.ne x.1 x.2) >>= fun b => ok (decide (¬ b = true)))) =
      (fun x : U8 × U8 => ok (decide (x.1.val = x.2.val))) := by
    funext ⟨x, y⟩
    simp only [Bind.bind, bind_ok, core.cmp.impls.PartialEqU8.ne]
    apply congrArg ok
    apply Bool.eq_iff_iff.mpr
    simp
  rw [hfn]
  have h := list_allM_u8_eq a.val b.val (by rw [a.property, b.property])
  have hdec : decide (a.val = b.val) = decide (a = b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff]
    constructor
    · intro hv
      cases a with | mk la =>
      cases b with | mk lb =>
      exact congrArg Aeneas.Std.Array.mk (listN_eq_of_val_eq hv)
    · intro he; subst he; rfl
  rw [hdec] at h
  exact h

/-! ## 3. Exact Option B3 `PaymentPublic24.validate` & `encode` refinement -/

/-- Exact predicate checked by `PaymentPublic24.validate` under `V2-PIN-5` Option B3
(verbatim match with `docs/v2-128/prover-refine5/PublicBytesRefine.lean:30-54`). -/
def PaymentPublic24Valid (pub : ProverPayment) : Prop :=
  let zero32 : Array U8 32#usize := Array.repeat 32#usize 0#u8
  match pub with
  | .PrivateTransfer p =>
    p.pool ≠ zero32 ∧
    p.deployment_domain ≠ zero32 ∧
    p.asset_id.val < AspisV2Prover.aspis_core.field.P.val ∧
    (∀ i : Fin 10, (p.anchor_root.val[i.val]'(by rw [p.anchor_root.property]; exact i.isLt)).val < AspisV2Prover.aspis_core.field.P.val) ∧
    (∀ i : Fin 10, (p.nullifier.val[i.val]'(by rw [p.nullifier.property]; exact i.isLt)).val < AspisV2Prover.aspis_core.field.P.val) ∧
    (∀ i : Fin 10, (p.recipient_commitment.val[i.val]'(by rw [p.recipient_commitment.property]; exact i.isLt)).val < AspisV2Prover.aspis_core.field.P.val) ∧
    (∀ i : Fin 10, (p.change_commitment.val[i.val]'(by rw [p.change_commitment.property]; exact i.isLt)).val < AspisV2Prover.aspis_core.field.P.val) ∧
    p.fee_amount.val < 2 ^ 30 ∧
    ((p.fee_amount = 0#u32) ↔ (p.fee_payout_token_account = zero32))
  | .Withdrawal p =>
    p.pool ≠ zero32 ∧
    p.deployment_domain ≠ zero32 ∧
    p.asset_id.val < AspisV2Prover.aspis_core.field.P.val ∧
    p.amount ≠ 0#u32 ∧
    p.amount.val < 2 ^ 30 ∧
    p.fee_amount.val < 2 ^ 30 ∧
    p.destination_token_account ≠ zero32 ∧
    (∀ i : Fin 10, (p.anchor_root.val[i.val]'(by rw [p.anchor_root.property]; exact i.isLt)).val < AspisV2Prover.aspis_core.field.P.val) ∧
    (∀ i : Fin 10, (p.nullifier.val[i.val]'(by rw [p.nullifier.property]; exact i.isLt)).val < AspisV2Prover.aspis_core.field.P.val) ∧
    (∀ i : Fin 10, (p.change_commitment.val[i.val]'(by rw [p.change_commitment.property]; exact i.isLt)).val < AspisV2Prover.aspis_core.field.P.val) ∧
    ((p.fee_amount = 0#u32) ↔ (p.fee_payout_token_account = zero32))

private theorem ok_iff_not_true {b : Bool} {P : Prop} {t : Result (core.result.Result Unit Unit)}
    (hb : b = true ↔ P) :
    (if b = true then ok (core.result.Result.Err ()) else t) = ok (core.result.Result.Ok ()) ↔
      ¬ P ∧ t = ok (core.result.Result.Ok ()) := by
  cases b with
  | true =>
    have hP : P := hb.mp rfl
    simp [hP]
  | false =>
    have hnP : ¬ P := fun h => by cases hb.mpr h
    simp [hnP]

private theorem ok_iff_true {b : Bool} {P : Prop} {t : Result (core.result.Result Unit Unit)}
    (hb : b = true ↔ P) :
    (if b = true then t else ok (core.result.Result.Err ())) = ok (core.result.Result.Ok ()) ↔
      P ∧ t = ok (core.result.Result.Ok ()) := by
  cases b with
  | true =>
    have hP : P := hb.mp rfl
    simp [hP]
  | false =>
    have hnP : ¬ P := fun h => by cases hb.mpr h
    simp [hnP]

private theorem ok_iff_not_prop {P : Prop} [Decidable P] {t : Result (core.result.Result Unit Unit)} :
    (if P then ok (core.result.Result.Err ()) else t) = ok (core.result.Result.Ok ()) ↔
      ¬ P ∧ t = ok (core.result.Result.Ok ()) := by
  by_cases h : P <;> simp [h]

private theorem fee_guard_iff {fee : U32} {b : Bool} {Q : Prop} (hb : b = true ↔ Q) :
    (if (decide (fee = 0#u32) != b) = true
     then ok (core.result.Result.Err ())
     else ok (core.result.Result.Ok ())) = ok (core.result.Result.Ok ()) ↔
      ((fee = 0#u32) ↔ Q) := by
  by_cases hf : fee = 0#u32 <;> cases b <;> simp [hf] at hb ⊢ <;> tauto

private theorem u32_lt_iff_not_ge (a b : U32) : ¬ (a ≥ b) ↔ a.val < b.val := by
  change ¬ (b.val ≤ a.val) ↔ a.val < b.val; omega

/-- `AspisV2Wrap`'s `PaymentPublic24.validate` accepts a payment iff `PaymentPublic24Valid`
holds on the bridged `AspisV2Prover` payment. -/
theorem wrap_validate_ok_iff_valid (pub : WrapPayment) :
    AspisV2Wrap.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate pub =
      ok (core.result.Result.Ok ()) ↔
      PaymentPublic24Valid (toProverPayment pub) := by
  have hP : AspisV2Wrap.aspis_core.field.P.val = AspisV2Prover.aspis_core.field.P.val :=
    congrArg UScalar.val wrap_p_eq_prover_p
  have hlim : (1073741824#u32).val = 2 ^ 30 := by decide
  cases pub with
  | PrivateTransfer p =>
    unfold AspisV2Wrap.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate
    obtain ⟨b0, hb0, hb0iff⟩ := wrap_array_eq_u8_ok_iff p.pool (Array.repeat 32#usize 0#u8)
    obtain ⟨b1, hb1, hb1iff⟩ := wrap_array_eq_u8_ok_iff p.deployment_domain (Array.repeat 32#usize 0#u8)
    obtain ⟨b2, hb2, hb2iff⟩ := wrap_digest24_canonical_ok_iff p.anchor_root
    obtain ⟨b3, hb3, hb3iff⟩ := wrap_digest24_canonical_ok_iff p.nullifier
    obtain ⟨b4, hb4, hb4iff⟩ := wrap_digest24_canonical_ok_iff p.recipient_commitment
    obtain ⟨b5, hb5, hb5iff⟩ := wrap_digest24_canonical_ok_iff p.change_commitment
    obtain ⟨b6, hb6, hb6iff⟩ := wrap_array_eq_u8_ok_iff p.fee_payout_token_account (Array.repeat 32#usize 0#u8)
    simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, wrap_value_limit_ok, bind_ok]
    rw [ok_iff_not_true hb0iff, ok_iff_not_true hb1iff, ok_iff_not_prop,
      ok_iff_true hb2iff, ok_iff_true hb3iff, ok_iff_true hb4iff, ok_iff_true hb5iff,
      ok_iff_not_prop, fee_guard_iff hb6iff]
    simp only [PaymentPublic24Valid, toProverPayment, toProverTransfer,
      Digest24CanonicalProp, u32_lt_iff_not_ge, hP, hlim]
  | Withdrawal p =>
    unfold AspisV2Wrap.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate
    obtain ⟨b0, hb0, hb0iff⟩ := wrap_array_eq_u8_ok_iff p.pool (Array.repeat 32#usize 0#u8)
    obtain ⟨b1, hb1, hb1iff⟩ := wrap_array_eq_u8_ok_iff p.deployment_domain (Array.repeat 32#usize 0#u8)
    obtain ⟨b2, hb2, hb2iff⟩ := wrap_array_eq_u8_ok_iff p.destination_token_account (Array.repeat 32#usize 0#u8)
    obtain ⟨b3, hb3, hb3iff⟩ := wrap_digest24_canonical_ok_iff p.anchor_root
    obtain ⟨b4, hb4, hb4iff⟩ := wrap_digest24_canonical_ok_iff p.nullifier
    obtain ⟨b5, hb5, hb5iff⟩ := wrap_digest24_canonical_ok_iff p.change_commitment
    obtain ⟨b6, hb6, hb6iff⟩ := wrap_array_eq_u8_ok_iff p.fee_payout_token_account (Array.repeat 32#usize 0#u8)
    simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, wrap_value_limit_ok, bind_ok]
    rw [ok_iff_not_true hb0iff, ok_iff_not_true hb1iff, ok_iff_not_prop,
      ok_iff_not_prop, ok_iff_not_prop, ok_iff_not_true hb2iff,
      ok_iff_true hb3iff, ok_iff_true hb4iff, ok_iff_true hb5iff,
      ok_iff_not_prop, fee_guard_iff hb6iff]
    simp only [PaymentPublic24Valid, toProverPayment, toProverWithdrawal,
      Digest24CanonicalProp, u32_lt_iff_not_ge, hP, hlim]
    tauto

/-- `AspisV2Prover`'s `PaymentPublic24.validate` accepts iff `PaymentPublic24Valid`. -/
theorem prover_validate_ok_iff_valid (pub : ProverPayment) :
    AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate pub =
      ok (core.result.Result.Ok ()) ↔
      PaymentPublic24Valid pub := by
  have hP : AspisV2Wrap.aspis_core.field.P.val = AspisV2Prover.aspis_core.field.P.val :=
    congrArg UScalar.val wrap_p_eq_prover_p
  have hlim : (1073741824#u32).val = 2 ^ 30 := by decide
  cases pub with
  | PrivateTransfer p =>
    unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate
    obtain ⟨b0, hb0, hb0iff⟩ := wrap_array_eq_u8_ok_iff p.pool (Array.repeat 32#usize 0#u8)
    obtain ⟨b1, hb1, hb1iff⟩ := wrap_array_eq_u8_ok_iff p.deployment_domain (Array.repeat 32#usize 0#u8)
    obtain ⟨b2, hb2, hb2iff⟩ := wrap_digest24_canonical_ok_iff p.anchor_root
    obtain ⟨b3, hb3, hb3iff⟩ := wrap_digest24_canonical_ok_iff p.nullifier
    obtain ⟨b4, hb4, hb4iff⟩ := wrap_digest24_canonical_ok_iff p.recipient_commitment
    obtain ⟨b5, hb5, hb5iff⟩ := wrap_digest24_canonical_ok_iff p.change_commitment
    obtain ⟨b6, hb6, hb6iff⟩ := wrap_array_eq_u8_ok_iff p.fee_payout_token_account (Array.repeat 32#usize 0#u8)
    change AspisV2Prover.aspis_statement.poseidon24.digest24_canonical _ = ok _ at hb2 hb3 hb4 hb5
    simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, prover_value_limit_ok, bind_ok]
    rw [ok_iff_not_true hb0iff, ok_iff_not_true hb1iff, ok_iff_not_prop,
      ok_iff_true hb2iff, ok_iff_true hb3iff, ok_iff_true hb4iff, ok_iff_true hb5iff,
      ok_iff_not_prop, fee_guard_iff hb6iff]
    simp only [PaymentPublic24Valid, Digest24CanonicalProp, u32_lt_iff_not_ge, hP, hlim]
  | Withdrawal p =>
    unfold AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate
    obtain ⟨b0, hb0, hb0iff⟩ := wrap_array_eq_u8_ok_iff p.pool (Array.repeat 32#usize 0#u8)
    obtain ⟨b1, hb1, hb1iff⟩ := wrap_array_eq_u8_ok_iff p.deployment_domain (Array.repeat 32#usize 0#u8)
    obtain ⟨b2, hb2, hb2iff⟩ := wrap_array_eq_u8_ok_iff p.destination_token_account (Array.repeat 32#usize 0#u8)
    obtain ⟨b3, hb3, hb3iff⟩ := wrap_digest24_canonical_ok_iff p.anchor_root
    obtain ⟨b4, hb4, hb4iff⟩ := wrap_digest24_canonical_ok_iff p.nullifier
    obtain ⟨b5, hb5, hb5iff⟩ := wrap_digest24_canonical_ok_iff p.change_commitment
    obtain ⟨b6, hb6, hb6iff⟩ := wrap_array_eq_u8_ok_iff p.fee_payout_token_account (Array.repeat 32#usize 0#u8)
    change AspisV2Prover.aspis_statement.poseidon24.digest24_canonical _ = ok _ at hb3 hb4 hb5
    simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, prover_value_limit_ok, bind_ok]
    rw [ok_iff_not_true hb0iff, ok_iff_not_true hb1iff, ok_iff_not_prop,
      ok_iff_not_prop, ok_iff_not_prop, ok_iff_not_true hb2iff,
      ok_iff_true hb3iff, ok_iff_true hb4iff, ok_iff_true hb5iff,
      ok_iff_not_prop, fee_guard_iff hb6iff]
    simp only [PaymentPublic24Valid, Digest24CanonicalProp, u32_lt_iff_not_ge, hP, hlim]
    tauto

/-- Pointwise agreement between `AspisV2Wrap` and `AspisV2Prover` payment validation. -/
theorem wrap_validate_eq_prover_validate (pub : WrapPayment) :
    AspisV2Wrap.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate pub =
      ok (core.result.Result.Ok ()) ↔
      AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate
        (toProverPayment pub) = ok (core.result.Result.Ok ()) :=
  (wrap_validate_ok_iff_valid pub).trans (prover_validate_ok_iff_valid (toProverPayment pub)).symm

private theorem set_nine_zero_lt_P (d : Digest24)
    (hd : ∀ i : Fin 10,
      (d.val[i.val]'(by rw [d.property]; exact i.isLt)).val < AspisV2Prover.aspis_core.field.P.val) :
    let d' : Digest24 := Aeneas.Std.Array.set d 9#usize 0#u32
    ∀ i : Fin 10,
      (d'.val[i.val]'(by rw [d'.property]; exact i.isLt)).val < AspisV2Prover.aspis_core.field.P.val := by
  intro d' i
  have hval_eq : (d'.val[i.val]'(by rw [d'.property]; exact i.isLt)) =
      (d.val.set 9 0#u32)[i.val]'(by rw [List.length_set, d.property]; exact i.isLt) := by
    simp only [d', Aeneas.Std.Array.set_val_eq]; rfl
  rw [hval_eq]
  by_cases hi : i.val = 9
  · have h0 : (d.val.set 9 0#u32)[i.val]'(by rw [List.length_set, d.property]; exact i.isLt) = 0#u32 := by
      simp [hi]
    rw [h0]
    exact show (0#u32).val < AspisV2Prover.aspis_core.field.P.val by
      rw [← congrArg UScalar.val wrap_p_eq_prover_p]
      unfold AspisV2Wrap.aspis_core.field.P
      decide
  · have hk : (d.val.set 9 0#u32)[i.val]'(by rw [List.length_set, d.property]; exact i.isLt) =
        d.val[i.val]'(by rw [d.property]; exact i.isLt) := by
      simp [List.getElem_set, show 9 ≠ i.val from Ne.symm hi]
    rw [hk]; exact hd i

/-- Option B3 acceptance: `PaymentPublic24.validate` never inspects `cm[9] != 0`, so zero
in limb 9 of both output commitments is accepted whenever canonical and bound checks hold. -/
theorem wrap_validate_accepts_zero_cm9_transfer (p : WrapTransfer)
    (hvalid : PaymentPublic24Valid (toProverPayment (.PrivateTransfer p))) :
    let zeroRec : Digest24 := Aeneas.Std.Array.set p.recipient_commitment 9#usize 0#u32
    let zeroChg : Digest24 := Aeneas.Std.Array.set p.change_commitment 9#usize 0#u32
    AspisV2Wrap.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate
      (.PrivateTransfer { p with recipient_commitment := zeroRec, change_commitment := zeroChg }) =
      ok (core.result.Result.Ok ()) := by
  dsimp only
  rw [wrap_validate_ok_iff_valid]
  rcases hvalid with ⟨hpool, hdom, hass, hanc, hnf, hrec, hchg, hfee, hfiff⟩
  exact ⟨hpool, hdom, hass, hanc, hnf,
    set_nine_zero_lt_P p.recipient_commitment hrec,
    set_nine_zero_lt_P p.change_commitment hchg, hfee, hfiff⟩

/-- Option B3 acceptance for withdrawals with `change_commitment[9] = 0`. -/
theorem wrap_validate_accepts_zero_cm9_withdrawal (p : WrapWithdrawal)
    (hvalid : PaymentPublic24Valid (toProverPayment (.Withdrawal p))) :
    let zeroChg : Digest24 := Aeneas.Std.Array.set p.change_commitment 9#usize 0#u32
    AspisV2Wrap.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate
      (.Withdrawal { p with change_commitment := zeroChg }) =
      ok (core.result.Result.Ok ()) := by
  dsimp only
  rw [wrap_validate_ok_iff_valid]
  rcases hvalid with ⟨hpool, hdom, hass, hamt_nz, hamt_lt, hfee, hdest, hanc, hnf, hchg, hfiff⟩
  exact ⟨hpool, hdom, hass, hamt_nz, hamt_lt, hfee, hdest, hanc, hnf,
    set_nine_zero_lt_P p.change_commitment hchg, hfiff⟩

/-- If `AspisV2Wrap.PaymentPublic24.encode` succeeds with `bytes`, then the bridged payment
satisfies `PaymentPublic24Valid`. -/
theorem wrap_encode_ok_implies_valid (pub : WrapPayment) (bytes : Array U8 316#usize)
    (henc : AspisV2Wrap.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode pub =
      ok (core.result.Result.Ok bytes)) :
    PaymentPublic24Valid (toProverPayment pub) := by
  rw [← wrap_validate_ok_iff_valid]
  unfold AspisV2Wrap.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode at henc
  obtain ⟨r, hr, henc⟩ := bind_eq_ok henc
  cases r with
  | Ok u => cases u; exact hr
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at henc

/-- If `PaymentPublic24.validate` rejects `pub`, then `PaymentPublic24.encode` rejects `pub`. -/
theorem wrap_encode_err_of_invalid (pub : WrapPayment)
    (hinv : AspisV2Wrap.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate pub =
      ok (core.result.Result.Err ())) :
    AspisV2Wrap.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode pub =
      ok (core.result.Result.Err ()) := by
  unfold AspisV2Wrap.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode
  simp [hinv, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-! ## 4. `note_format_v2` Option D1 + Option B3 + `AS2D` v2 refinement -/

theorem compute_note_commitment_24_eq
    (owner_key : Digest24) (value : U32) (asset_id : U32) (salt : Digest24) :
    note_format_v2.compute_note_commitment_24 owner_key value asset_id salt =
      AspisV2Wrap.aspis_statement.poseidon24.note_commitment_24 owner_key value asset_id salt := rfl

theorem derive_note_nullifier_24_eq (nk salt : Digest24) :
    note_format_v2.derive_note_nullifier_24 nk salt =
      AspisV2Wrap.aspis_statement.poseidon24.derive_nullifier_24 nk salt := rfl

theorem derive_output_salts_24_eq (nk salt : Digest24) :
    note_format_v2.derive_output_salts_24 nk salt =
      AspisV2Wrap.aspis_statement.poseidon24.derive_output_salts_24 nk salt := rfl

theorem owner_key_from_nullifier_key_24_eq (nk : Digest24) :
    note_format_v2.owner_key_from_nullifier_key_24 nk =
      AspisV2Wrap.aspis_statement.poseidon24.derive_owner_key_24 nk := rfl

theorem derive_deposit_salt_24_spec (lane_id : U8) (leaf_index : U64) :
    note_format_v2.derive_deposit_salt_24 lane_id leaf_index =
      (AspisV2Wrap.aspis_statement.poseidon24.is_valid_deposit_position_24 lane_id leaf_index >>= fun b =>
        if b then
          AspisV2Wrap.aspis_statement.poseidon24.derive_deposit_salt_24 lane_id leaf_index >>= fun s =>
            ok (core.result.Result.Ok s)
        else
          ok (core.result.Result.Err NoteFormatError.InvalidDepositPosition)) := rfl

theorem note_opening_new_ok_spec
    (owner_key : Array U8 40#usize) (value asset_id : U32) (salt : Array U8 40#usize)
    (op : NoteOpening24)
    (h : NoteOpening24.new owner_key value asset_id salt = ok (core.result.Result.Ok op)) :
    value.val < 2 ^ 30 ∧
    asset_id.val < AspisV2Wrap.aspis_core.field.P.val ∧
    op = { owner_key, value, asset_id, salt } ∧
    (∃ d_o, AspisV2Wrap.aspis_statement.poseidon24.decode_digest24_canonical owner_key =
      ok (core.result.Result.Ok d_o)) ∧
    (∃ d_s, AspisV2Wrap.aspis_statement.poseidon24.decode_digest24_canonical salt =
      ok (core.result.Result.Ok d_s)) := by
  unfold NoteOpening24.new at h
  rw [wrap_value_limit_ok, bind_ok] at h
  by_cases hv : value ≥ 1073741824#u32
  · simp [hv] at h
  · rw [ite_eq_right hv] at h
    by_cases ha : asset_id ≥ AspisV2Wrap.aspis_core.field.P
    · simp [ha] at h
    · rw [ite_eq_right ha] at h
      have hv_lt : value.val < 2 ^ 30 := by
        have : ¬ (1073741824 ≤ value.val) := hv; omega
      have ha_lt : asset_id.val < AspisV2Wrap.aspis_core.field.P.val := by
        have : ¬ (AspisV2Wrap.aspis_core.field.P.val ≤ asset_id.val) := ha; omega
      obtain ⟨ro, hro, h⟩ := bind_eq_ok h
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      cases ro with
      | Err e =>
        simp [core.result.Result.map_err,
          NoteOpening24.new.closure.Insts.CoreOpsFunctionFnOnceTupleTupleNoteFormatError.call_once] at hr1
        subst hr1
        simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        subst hcf
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok d_o =>
        simp [core.result.Result.map_err] at hr1
        subst hr1
        simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        subst hcf
        obtain ⟨rs, hrs, h⟩ := bind_eq_ok h
        obtain ⟨r3, hr3, h⟩ := bind_eq_ok h
        obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
        cases rs with
        | Err e =>
          simp [core.result.Result.map_err,
            NoteOpening24.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleNoteFormatError.call_once] at hr3
          subst hr3
          simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
          subst hcf1
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        | Ok d_s =>
          simp [core.result.Result.map_err] at hr3
          subst hr3
          simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
          subst hcf1
          simp only [ok.injEq, core.result.Result.Ok.injEq] at h
          exact ⟨hv_lt, ha_lt, h.symm, ⟨d_o, hro⟩, ⟨d_s, hrs⟩⟩

theorem note_opening_from_digests_ok_spec
    (owner_key : Digest24) (value asset_id : U32) (salt : Digest24) (op : NoteOpening24)
    (h : NoteOpening24.from_digests owner_key value asset_id salt = ok (core.result.Result.Ok op)) :
    ∃ ob sb,
      AspisV2Wrap.aspis_statement.poseidon24.encode_digest24_canonical owner_key = ok ob ∧
      AspisV2Wrap.aspis_statement.poseidon24.encode_digest24_canonical salt = ok sb ∧
      value.val < 2 ^ 30 ∧
      asset_id.val < AspisV2Wrap.aspis_core.field.P.val ∧
      op = { owner_key := ob, value, asset_id, salt := sb } := by
  unfold NoteOpening24.from_digests at h
  obtain ⟨ob, hob, h⟩ := bind_eq_ok h
  obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
  obtain ⟨hv, ha, hop, _, _⟩ := note_opening_new_ok_spec ob value asset_id sb op h
  exact ⟨ob, sb, hob, hsb, hv, ha, hop⟩

/-- `construct_deposit_note_24_at` enforces `0 < value < 2^30`, `asset_id < P`,
`is_valid_deposit_position_24 lane_id leaf_index = true`, derives `owner_key` from
`nullifier_key` and `salt` from `(lane_id, leaf_index)`, and has no `cm[9] != 0` refusal. -/
theorem construct_deposit_note_24_at_ok_spec
    (nk : Digest24) (value asset_id : U32) (lane_id : U8) (leaf_index : U64) (note : OwnedNote24)
    (h : construct_deposit_note_24_at nk value asset_id lane_id leaf_index =
      ok (core.result.Result.Ok note)) :
    0 < value.val ∧ value.val < 2 ^ 30 ∧
    asset_id.val < AspisV2Wrap.aspis_core.field.P.val ∧
    note.nullifier_key = nk ∧
    note.opening.value = value ∧
    note.opening.asset_id = asset_id ∧
    AspisV2Wrap.aspis_statement.poseidon24.is_valid_deposit_position_24 lane_id leaf_index = ok true ∧
    ∃ owner salt ob sb,
      AspisV2Wrap.aspis_statement.poseidon24.derive_owner_key_24 nk = ok owner ∧
      AspisV2Wrap.aspis_statement.poseidon24.derive_deposit_salt_24 lane_id leaf_index = ok salt ∧
      AspisV2Wrap.aspis_statement.poseidon24.encode_digest24_canonical owner = ok ob ∧
      AspisV2Wrap.aspis_statement.poseidon24.encode_digest24_canonical salt = ok sb ∧
      note.opening.owner_key = ob ∧
      note.opening.salt = sb := by
  unfold construct_deposit_note_24_at at h
  by_cases h0 : value = 0#u32
  · simp [h0] at h
  · rw [ite_eq_right h0] at h
    obtain ⟨lim, hlim_eq, h⟩ := bind_eq_ok h
    rw [wrap_value_limit_ok] at hlim_eq
    rw [ok.injEq] at hlim_eq; subst hlim_eq
    by_cases hv : value ≥ 1073741824#u32
    · simp [hv] at h
    · rw [ite_eq_right hv] at h
      by_cases ha : asset_id ≥ AspisV2Wrap.aspis_core.field.P
      · simp [ha] at h
      · rw [ite_eq_right ha] at h
        have hpos : 0 < value.val := Nat.pos_of_ne_zero (fun e => h0 (UScalar.val_eq_imp _ _ e))
        have hvlt : value.val < 2 ^ 30 := by
          have : ¬ (1073741824 ≤ value.val) := hv; omega
        have halt : asset_id.val < AspisV2Wrap.aspis_core.field.P.val := by
          have : ¬ (AspisV2Wrap.aspis_core.field.P.val ≤ asset_id.val) := ha; omega
        unfold owner_key_from_nullifier_key_24 derive_deposit_salt_24 at h
        obtain ⟨owner, ho, h⟩ := bind_eq_ok h
        obtain ⟨r, hr, h⟩ := bind_eq_ok h
        obtain ⟨b, hb, hr⟩ := bind_eq_ok hr
        cases b with
        | false =>
          rw [ite_eq_right (by decide)] at hr
          rw [ok.injEq] at hr; subst hr
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        | true =>
          rw [ite_eq_left rfl] at hr
          obtain ⟨salt, hs, hr⟩ := bind_eq_ok hr
          rw [ok.injEq] at hr; subst hr
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
          cases r1 with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
          | Ok op =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
              ok.injEq, core.result.Result.Ok.injEq] at h
            obtain ⟨ob, sb, hob, hsb, _, _, hop_eq⟩ :=
              note_opening_from_digests_ok_spec owner value asset_id salt op hr1
            subst h; subst hop_eq
            exact ⟨hpos, hvlt, halt, rfl, rfl, rfl, hb, owner, salt, ob, sb, ho, hs, hob, hsb, rfl, rfl⟩

/-- When `change_value > 0`, `construct_transfer_outputs_24` derives both output salts via
Option D1 `derive_output_salts_24(input_nk, input_salt)`, uses `self_nk` for change, does
not invoke `getrandom_2.fill`, and applies no `cm[9] != 0` refusal. -/
theorem construct_transfer_outputs_24_nonzero_ok_spec
    (input_nk input_salt rec_owner : Digest24) (rec_val : U32)
    (self_nk : Digest24) (chg_val asset_id : U32)
    (hchg_nz : chg_val ≠ 0#u32)
    (rec : NoteOpening24) (chg : OwnedNote24)
    (h : construct_transfer_outputs_24 input_nk input_salt rec_owner rec_val self_nk chg_val asset_id =
      ok (core.result.Result.Ok (rec, chg))) :
    0 < rec_val.val ∧ rec_val.val < 2 ^ 30 ∧
    0 < chg_val.val ∧ chg_val.val < 2 ^ 30 ∧
    asset_id.val < AspisV2Wrap.aspis_core.field.P.val ∧
    rec.value = rec_val ∧ rec.asset_id = asset_id ∧
    chg.nullifier_key = self_nk ∧
    chg.opening.value = chg_val ∧ chg.opening.asset_id = asset_id ∧
    ∃ chg_salt rec_salt chg_owner rec_ob rec_sb chg_ob chg_sb,
      AspisV2Wrap.aspis_statement.poseidon24.derive_output_salts_24 input_nk input_salt =
        ok (chg_salt, rec_salt) ∧
      AspisV2Wrap.aspis_statement.poseidon24.derive_owner_key_24 self_nk = ok chg_owner ∧
      AspisV2Wrap.aspis_statement.poseidon24.encode_digest24_canonical rec_owner = ok rec_ob ∧
      AspisV2Wrap.aspis_statement.poseidon24.encode_digest24_canonical rec_salt = ok rec_sb ∧
      AspisV2Wrap.aspis_statement.poseidon24.encode_digest24_canonical chg_owner = ok chg_ob ∧
      AspisV2Wrap.aspis_statement.poseidon24.encode_digest24_canonical chg_salt = ok chg_sb ∧
      rec.owner_key = rec_ob ∧ rec.salt = rec_sb ∧
      chg.opening.owner_key = chg_ob ∧ chg.opening.salt = chg_sb := by
  unfold construct_transfer_outputs_24 at h
  by_cases hr0 : rec_val = 0#u32
  · simp [hr0] at h
  · rw [ite_eq_right hr0] at h
    obtain ⟨lim, hlim_eq, h⟩ := bind_eq_ok h
    rw [wrap_value_limit_ok] at hlim_eq
    rw [ok.injEq] at hlim_eq; subst hlim_eq
    by_cases hrv : rec_val ≥ 1073741824#u32
    · simp [hrv] at h
    · rw [ite_eq_right hrv] at h
      by_cases hcv : chg_val ≥ 1073741824#u32
      · simp [hcv] at h
      · rw [ite_eq_right hcv] at h
        by_cases ha : asset_id ≥ AspisV2Wrap.aspis_core.field.P
        · simp [ha] at h
        · rw [ite_eq_right ha] at h
          have hrpos : 0 < rec_val.val := Nat.pos_of_ne_zero (fun e => hr0 (UScalar.val_eq_imp _ _ e))
          have hrlt : rec_val.val < 2 ^ 30 := by
            have : ¬ (1073741824 ≤ rec_val.val) := hrv; omega
          have hcpos : 0 < chg_val.val := Nat.pos_of_ne_zero (fun e => hchg_nz (UScalar.val_eq_imp _ _ e))
          have hclt : chg_val.val < 2 ^ 30 := by
            have : ¬ (1073741824 ≤ chg_val.val) := hcv; omega
          have halt : asset_id.val < AspisV2Wrap.aspis_core.field.P.val := by
            have : ¬ (AspisV2Wrap.aspis_core.field.P.val ≤ asset_id.val) := ha; omega
          unfold derive_output_salts_24 owner_key_from_nullifier_key_24 at h
          obtain ⟨⟨chg_salt, rec_salt⟩, hs, h⟩ := bind_eq_ok h
          obtain ⟨rr, hrr, h⟩ := bind_eq_ok h
          cases rr with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
          | Ok op_r =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
            rw [ite_eq_right hchg_nz] at h
            obtain ⟨chg_owner, hco, h⟩ := bind_eq_ok h
            obtain ⟨rc, hrc, h⟩ := bind_eq_ok h
            cases rc with
            | Err e =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
            | Ok op_c =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
                ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rec_ob, rec_sb, hrob, hrsb, _, _, hop_r_eq⟩ :=
                note_opening_from_digests_ok_spec rec_owner rec_val asset_id rec_salt op_r hrr
              obtain ⟨chg_ob, chg_sb, hcob, hcsb, _, _, hop_c_eq⟩ :=
                note_opening_from_digests_ok_spec chg_owner chg_val asset_id chg_salt op_c hrc
              rcases h with ⟨hrec, hchg⟩
              subst hrec; subst hchg; subst hop_r_eq; subst hop_c_eq
              exact ⟨hrpos, hrlt, hcpos, hclt, halt, rfl, rfl, rfl, rfl, rfl,
                chg_salt, rec_salt, chg_owner, rec_ob, rec_sb, chg_ob, chg_sb,
                hs, hco, hrob, hrsb, hcob, hcsb, rfl, rfl, rfl, rfl⟩

/-- When `change_value = 0` (accepted under Option B3), `construct_transfer_outputs_24`
draws a fresh dummy change key through `sample_uniform_key_24` and still derives both
output salts via Option D1 `derive_output_salts_24(input_nk, input_salt)`. -/
theorem construct_transfer_outputs_24_zero_change_ok_spec
    (input_nk input_salt rec_owner : Digest24) (rec_val : U32)
    (self_nk : Digest24) (asset_id : U32)
    (rec : NoteOpening24) (chg : OwnedNote24)
    (h : construct_transfer_outputs_24 input_nk input_salt rec_owner rec_val self_nk 0#u32 asset_id =
      ok (core.result.Result.Ok (rec, chg))) :
    0 < rec_val.val ∧ rec_val.val < 2 ^ 30 ∧
    asset_id.val < AspisV2Wrap.aspis_core.field.P.val ∧
    rec.value = rec_val ∧ rec.asset_id = asset_id ∧
    chg.opening.value = 0#u32 ∧ chg.opening.asset_id = asset_id ∧
    ∃ chg_salt rec_salt dummy_nk dummy_owner rec_ob rec_sb chg_ob chg_sb,
      AspisV2Wrap.aspis_statement.poseidon24.derive_output_salts_24 input_nk input_salt =
        ok (chg_salt, rec_salt) ∧
      sample_uniform_key_24 = ok (core.result.Result.Ok dummy_nk) ∧
      AspisV2Wrap.aspis_statement.poseidon24.derive_owner_key_24 dummy_nk = ok dummy_owner ∧
      AspisV2Wrap.aspis_statement.poseidon24.encode_digest24_canonical rec_owner = ok rec_ob ∧
      AspisV2Wrap.aspis_statement.poseidon24.encode_digest24_canonical rec_salt = ok rec_sb ∧
      AspisV2Wrap.aspis_statement.poseidon24.encode_digest24_canonical dummy_owner = ok chg_ob ∧
      AspisV2Wrap.aspis_statement.poseidon24.encode_digest24_canonical chg_salt = ok chg_sb ∧
      rec.owner_key = rec_ob ∧ rec.salt = rec_sb ∧
      chg.nullifier_key = dummy_nk ∧
      chg.opening.owner_key = chg_ob ∧ chg.opening.salt = chg_sb := by
  unfold construct_transfer_outputs_24 at h
  by_cases hr0 : rec_val = 0#u32
  · simp [hr0] at h
  · rw [ite_eq_right hr0] at h
    obtain ⟨lim, hlim_eq, h⟩ := bind_eq_ok h
    rw [wrap_value_limit_ok] at hlim_eq
    rw [ok.injEq] at hlim_eq; subst hlim_eq
    by_cases hrv : rec_val ≥ 1073741824#u32
    · simp [hrv] at h
    · rw [ite_eq_right hrv, ite_eq_right (by decide : ¬ (0#u32 ≥ 1073741824#u32))] at h
      by_cases ha : asset_id ≥ AspisV2Wrap.aspis_core.field.P
      · simp [ha] at h
      · rw [ite_eq_right ha] at h
        have hrpos : 0 < rec_val.val := Nat.pos_of_ne_zero (fun e => hr0 (UScalar.val_eq_imp _ _ e))
        have hrlt : rec_val.val < 2 ^ 30 := by
          have : ¬ (1073741824 ≤ rec_val.val) := hrv; omega
        have halt : asset_id.val < AspisV2Wrap.aspis_core.field.P.val := by
          have : ¬ (AspisV2Wrap.aspis_core.field.P.val ≤ asset_id.val) := ha; omega
        unfold derive_output_salts_24 owner_key_from_nullifier_key_24 at h
        obtain ⟨⟨chg_salt, rec_salt⟩, hs, h⟩ := bind_eq_ok h
        obtain ⟨rr, hrr, h⟩ := bind_eq_ok h
        cases rr with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        | Ok op_r =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ↓reduceIte] at h
          obtain ⟨rs, hrs, h⟩ := bind_eq_ok h
          cases rs with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
          | Ok dummy_nk =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
            obtain ⟨dummy_owner, hco, h⟩ := bind_eq_ok h
            obtain ⟨rc, hrc, h⟩ := bind_eq_ok h
            cases rc with
            | Err e =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
            | Ok op_c =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
                ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rec_ob, rec_sb, hrob, hrsb, _, _, hop_r_eq⟩ :=
                note_opening_from_digests_ok_spec rec_owner rec_val asset_id rec_salt op_r hrr
              obtain ⟨chg_ob, chg_sb, hcob, hcsb, _, _, hop_c_eq⟩ :=
                note_opening_from_digests_ok_spec dummy_owner 0#u32 asset_id chg_salt op_c hrc
              rcases h with ⟨hrec, hchg⟩
              subst hrec; subst hchg; subst hop_r_eq; subst hop_c_eq
              exact ⟨hrpos, hrlt, halt, rfl, rfl, rfl, rfl,
                chg_salt, rec_salt, dummy_nk, dummy_owner, rec_ob, rec_sb, chg_ob, chg_sb,
                hs, hrs, hco, hrob, hrsb, hcob, hcsb, rfl, rfl, rfl, rfl, rfl⟩

/-- When `change_value > 0`, `construct_withdrawal_change_24` derives the change salt via
Option D1 `derive_output_salts_24(input_nk, input_salt).1`, uses `self_nk`, does not invoke
`getrandom_2.fill`, and applies no `cm[9] != 0` refusal. -/
theorem construct_withdrawal_change_24_nonzero_ok_spec
    (input_nk input_salt self_nk : Digest24) (chg_val asset_id : U32)
    (hchg_nz : chg_val ≠ 0#u32) (chg : OwnedNote24)
    (h : construct_withdrawal_change_24 input_nk input_salt self_nk chg_val asset_id =
      ok (core.result.Result.Ok chg)) :
    0 < chg_val.val ∧ chg_val.val < 2 ^ 30 ∧
    asset_id.val < AspisV2Wrap.aspis_core.field.P.val ∧
    chg.nullifier_key = self_nk ∧
    chg.opening.value = chg_val ∧ chg.opening.asset_id = asset_id ∧
    ∃ chg_salt rec_salt chg_owner chg_ob chg_sb,
      AspisV2Wrap.aspis_statement.poseidon24.derive_output_salts_24 input_nk input_salt =
        ok (chg_salt, rec_salt) ∧
      AspisV2Wrap.aspis_statement.poseidon24.derive_owner_key_24 self_nk = ok chg_owner ∧
      AspisV2Wrap.aspis_statement.poseidon24.encode_digest24_canonical chg_owner = ok chg_ob ∧
      AspisV2Wrap.aspis_statement.poseidon24.encode_digest24_canonical chg_salt = ok chg_sb ∧
      chg.opening.owner_key = chg_ob ∧ chg.opening.salt = chg_sb := by
  unfold construct_withdrawal_change_24 at h
  obtain ⟨lim, hlim_eq, h⟩ := bind_eq_ok h
  rw [wrap_value_limit_ok] at hlim_eq
  rw [ok.injEq] at hlim_eq; subst hlim_eq
  by_cases hcv : chg_val ≥ 1073741824#u32
  · simp [hcv] at h
  · rw [ite_eq_right hcv] at h
    by_cases ha : asset_id ≥ AspisV2Wrap.aspis_core.field.P
    · simp [ha] at h
    · rw [ite_eq_right ha] at h
      have hcpos : 0 < chg_val.val := Nat.pos_of_ne_zero (fun e => hchg_nz (UScalar.val_eq_imp _ _ e))
      have hclt : chg_val.val < 2 ^ 30 := by
        have : ¬ (1073741824 ≤ chg_val.val) := hcv; omega
      have halt : asset_id.val < AspisV2Wrap.aspis_core.field.P.val := by
        have : ¬ (AspisV2Wrap.aspis_core.field.P.val ≤ asset_id.val) := ha; omega
      unfold derive_output_salts_24 owner_key_from_nullifier_key_24 at h
      obtain ⟨⟨chg_salt, rec_salt⟩, hs, h⟩ := bind_eq_ok h
      simp only [hchg_nz, ↓reduceIte] at h
      obtain ⟨chg_owner, hco, h⟩ := bind_eq_ok h
      obtain ⟨rc, hrc, h⟩ := bind_eq_ok h
      cases rc with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok op_c =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          ok.injEq, core.result.Result.Ok.injEq] at h
        obtain ⟨chg_ob, chg_sb, hcob, hcsb, _, _, hop_c_eq⟩ :=
          note_opening_from_digests_ok_spec chg_owner chg_val asset_id chg_salt op_c hrc
        subst h; subst hop_c_eq
        exact ⟨hcpos, hclt, halt, rfl, rfl, rfl, chg_salt, rec_salt, chg_owner, chg_ob, chg_sb,
          hs, hco, hcob, hcsb, rfl, rfl⟩

/-- When `change_value = 0` (accepted under Option B3), `construct_withdrawal_change_24`
samples a fresh dummy change key through `sample_uniform_key_24` and still derives the
change salt via Option D1 `derive_output_salts_24(input_nk, input_salt).1`. -/
theorem construct_withdrawal_change_24_zero_change_ok_spec
    (input_nk input_salt self_nk : Digest24) (asset_id : U32) (chg : OwnedNote24)
    (h : construct_withdrawal_change_24 input_nk input_salt self_nk 0#u32 asset_id =
      ok (core.result.Result.Ok chg)) :
    asset_id.val < AspisV2Wrap.aspis_core.field.P.val ∧
    chg.opening.value = 0#u32 ∧ chg.opening.asset_id = asset_id ∧
    ∃ chg_salt rec_salt dummy_nk dummy_owner chg_ob chg_sb,
      AspisV2Wrap.aspis_statement.poseidon24.derive_output_salts_24 input_nk input_salt =
        ok (chg_salt, rec_salt) ∧
      sample_uniform_key_24 = ok (core.result.Result.Ok dummy_nk) ∧
      AspisV2Wrap.aspis_statement.poseidon24.derive_owner_key_24 dummy_nk = ok dummy_owner ∧
      AspisV2Wrap.aspis_statement.poseidon24.encode_digest24_canonical dummy_owner = ok chg_ob ∧
      AspisV2Wrap.aspis_statement.poseidon24.encode_digest24_canonical chg_salt = ok chg_sb ∧
      chg.nullifier_key = dummy_nk ∧
      chg.opening.owner_key = chg_ob ∧ chg.opening.salt = chg_sb := by
  unfold construct_withdrawal_change_24 at h
  obtain ⟨lim, hlim_eq, h⟩ := bind_eq_ok h
  rw [wrap_value_limit_ok] at hlim_eq
  rw [ok.injEq] at hlim_eq; subst hlim_eq
  rw [ite_eq_right (by decide : ¬ (0#u32 ≥ 1073741824#u32))] at h
  by_cases ha : asset_id ≥ AspisV2Wrap.aspis_core.field.P
  · simp [ha] at h
  · rw [ite_eq_right ha] at h
    have halt : asset_id.val < AspisV2Wrap.aspis_core.field.P.val := by
      have : ¬ (AspisV2Wrap.aspis_core.field.P.val ≤ asset_id.val) := ha; omega
    unfold derive_output_salts_24 owner_key_from_nullifier_key_24 at h
    obtain ⟨⟨chg_salt, rec_salt⟩, hs, h⟩ := bind_eq_ok h
    simp only [↓reduceIte] at h
    obtain ⟨rs, hrs, h⟩ := bind_eq_ok h
    cases rs with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok dummy_nk =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨dummy_owner, hco, h⟩ := bind_eq_ok h
      obtain ⟨rc, hrc, h⟩ := bind_eq_ok h
      cases rc with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok op_c =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          ok.injEq, core.result.Result.Ok.injEq] at h
        obtain ⟨chg_ob, chg_sb, hcob, hcsb, _, _, hop_c_eq⟩ :=
          note_opening_from_digests_ok_spec dummy_owner 0#u32 asset_id chg_salt op_c hrc
        subst h; subst hop_c_eq
        exact ⟨halt, rfl, rfl, chg_salt, rec_salt, dummy_nk, dummy_owner, chg_ob, chg_sb,
          hs, hrs, hco, hcob, hcsb, rfl, rfl, rfl⟩

/-- If `getrandom_2.fill` returns `Err e`, `sample_uniform_key_24` fails closed with
`NoteFormatError.EntropyFailed`. -/
theorem sample_uniform_key_24_entropy_fail (e : getrandom_2.error.Error)
    (s_out : Slice U8)
    (hfill : getrandom_2.fill (Array.to_slice (Array.repeat 32#usize 0#u8)) =
      ok (core.result.Result.Err e, s_out)) :
    sample_uniform_key_24 = ok (core.result.Result.Err NoteFormatError.EntropyFailed) := by
  unfold sample_uniform_key_24
  dsimp only
  have hlift : lift (Array.to_slice_mut (Array.repeat 32#usize 0#u8)) =
      ok (Array.to_slice (Array.repeat 32#usize 0#u8),
          (Array.to_slice_mut (Array.repeat 32#usize 0#u8)).2) := rfl
  rw [hlift, bind_ok]
  let back := (Array.to_slice_mut (Array.repeat 32#usize 0#u8)).2
  change (do
    let (r, s1) ← getrandom_2.fill (Array.to_slice (Array.repeat 32#usize 0#u8))
    let r1 ← core.result.Result.map_err
      sample_uniform_key_24.closure.Insts.CoreOpsFunctionFnOnceTupleErrorNoteFormatError r ()
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | .Continue _ =>
      let nk ← derive_identity_key_24 (back s1)
      let _ ← AspisV2Wrap.Array.Insts.ZeroizeZeroize.zeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (back s1)
      ok (core.result.Result.Ok nk)
    | .Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Std.Array aspis_core.field.M31 10#usize) (core.convert.FromSame NoteFormatError) residual) =
    ok (core.result.Result.Err NoteFormatError.EntropyFailed)
  rw [hfill, bind_ok]
  simp [core.result.Result.map_err,
    sample_uniform_key_24.closure.Insts.CoreOpsFunctionFnOnceTupleErrorNoteFormatError.call_once,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

/-! ## 5. End-to-end wrapper statement-construction theorems -/

/-- Statement-construction theorem for a private transfer (mirroring V1 `wrapD_public_of_eq_publicOfPayment`):
given canonical outputs from `construct_transfer_outputs_24` (with either nonzero or zero change),
a canonical anchor root and nullifier, nonzero pool/domain, and a valid fee pair, the resulting
`PaymentPublic24.PrivateTransfer` passes `AspisV2Wrap.PaymentPublic24.validate`, satisfies
`PaymentPublic24Valid` on the bridged `AspisV2Prover` payment, and agrees with
`AspisV2Prover.PaymentPublic24.validate`. -/
theorem wrap_transfer_builds_model_payment
    (pool domain fee_payout delivery_digest : Array U8 32#usize)
    (anchor_seq : U64) (asset_id fee_amount rec_val chg_val : U32)
    (anchor_root nullifier rec_owner rec_salt chg_owner chg_salt rec_cm chg_cm : Digest24)
    (hpool : pool ≠ Array.repeat 32#usize 0#u8)
    (hdom : domain ≠ Array.repeat 32#usize 0#u8)
    (hasset : asset_id.val < AspisV2Prover.aspis_core.field.P.val)
    (hanc : Digest24CanonicalProp anchor_root)
    (hnf : Digest24CanonicalProp nullifier)
    (hrcm_eq : note_format_v2.compute_note_commitment_24 rec_owner rec_val asset_id rec_salt = ok rec_cm)
    (hccm_eq : note_format_v2.compute_note_commitment_24 chg_owner chg_val asset_id chg_salt = ok chg_cm)
    (hrcm_can : Digest24CanonicalProp rec_cm)
    (hccm_can : Digest24CanonicalProp chg_cm)
    (hfee : fee_amount.val < 2 ^ 30)
    (hfiff : (fee_amount = 0#u32) ↔ (fee_payout = Array.repeat 32#usize 0#u8)) :
    let pay : WrapPayment := .PrivateTransfer
      { pool, deployment_domain := domain, anchor_sequence := anchor_seq
        anchor_root, nullifier, asset_id
        recipient_commitment := rec_cm, change_commitment := chg_cm
        fee_amount, fee_payout_token_account := fee_payout, delivery_digest }
    AspisV2Wrap.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate pay =
      ok (core.result.Result.Ok ()) ∧
    PaymentPublic24Valid (toProverPayment pay) ∧
    AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate
      (toProverPayment pay) = ok (core.result.Result.Ok ()) ∧
    note_format_v2.compute_note_commitment_24 rec_owner rec_val asset_id rec_salt = ok rec_cm ∧
    note_format_v2.compute_note_commitment_24 chg_owner chg_val asset_id chg_salt = ok chg_cm := by
  have hP : AspisV2Wrap.aspis_core.field.P.val = AspisV2Prover.aspis_core.field.P.val :=
    congrArg UScalar.val wrap_p_eq_prover_p
  have hvalid : PaymentPublic24Valid (toProverPayment (.PrivateTransfer
      { pool, deployment_domain := domain, anchor_sequence := anchor_seq
        anchor_root, nullifier, asset_id
        recipient_commitment := rec_cm, change_commitment := chg_cm
        fee_amount, fee_payout_token_account := fee_payout, delivery_digest })) :=
    ⟨hpool, hdom, hasset,
      fun i => hP ▸ hanc i, fun i => hP ▸ hnf i,
      fun i => hP ▸ hrcm_can i, fun i => hP ▸ hccm_can i, hfee, hfiff⟩
  exact ⟨(wrap_validate_ok_iff_valid _).mpr hvalid,
    hvalid,
    (prover_validate_ok_iff_valid _).mpr hvalid,
    hrcm_eq, hccm_eq⟩

/-- Statement-construction theorem for a withdrawal (including `change_value = 0` under Option B3). -/
theorem wrap_withdrawal_builds_model_payment
    (pool domain dest fee_payout delivery_digest : Array U8 32#usize)
    (anchor_seq : U64) (asset_id amount fee_amount chg_val : U32)
    (anchor_root nullifier chg_owner chg_salt chg_cm : Digest24)
    (hpool : pool ≠ Array.repeat 32#usize 0#u8)
    (hdom : domain ≠ Array.repeat 32#usize 0#u8)
    (hasset : asset_id.val < AspisV2Prover.aspis_core.field.P.val)
    (hamt_nz : amount ≠ 0#u32)
    (hamt_lt : amount.val < 2 ^ 30)
    (hfee : fee_amount.val < 2 ^ 30)
    (hdest : dest ≠ Array.repeat 32#usize 0#u8)
    (hanc : Digest24CanonicalProp anchor_root)
    (hnf : Digest24CanonicalProp nullifier)
    (hccm_eq : note_format_v2.compute_note_commitment_24 chg_owner chg_val asset_id chg_salt = ok chg_cm)
    (hccm_can : Digest24CanonicalProp chg_cm)
    (hfiff : (fee_amount = 0#u32) ↔ (fee_payout = Array.repeat 32#usize 0#u8)) :
    let pay : WrapPayment := .Withdrawal
      { pool, deployment_domain := domain, anchor_sequence := anchor_seq
        anchor_root, nullifier, asset_id, amount
        destination_token_account := dest, change_commitment := chg_cm
        fee_amount, fee_payout_token_account := fee_payout, delivery_digest }
    AspisV2Wrap.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate pay =
      ok (core.result.Result.Ok ()) ∧
    PaymentPublic24Valid (toProverPayment pay) ∧
    AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate
      (toProverPayment pay) = ok (core.result.Result.Ok ()) ∧
    note_format_v2.compute_note_commitment_24 chg_owner chg_val asset_id chg_salt = ok chg_cm := by
  have hP : AspisV2Wrap.aspis_core.field.P.val = AspisV2Prover.aspis_core.field.P.val :=
    congrArg UScalar.val wrap_p_eq_prover_p
  have hvalid : PaymentPublic24Valid (toProverPayment (.Withdrawal
      { pool, deployment_domain := domain, anchor_sequence := anchor_seq
        anchor_root, nullifier, asset_id, amount
        destination_token_account := dest, change_commitment := chg_cm
        fee_amount, fee_payout_token_account := fee_payout, delivery_digest })) :=
    ⟨hpool, hdom, hasset, hamt_nz, hamt_lt, hfee, hdest,
      fun i => hP ▸ hanc i, fun i => hP ▸ hnf i, fun i => hP ▸ hccm_can i, hfiff⟩
  exact ⟨(wrap_validate_ok_iff_valid _).mpr hvalid,
    hvalid,
    (prover_validate_ok_iff_valid _).mpr hvalid,
    hccm_eq⟩

/-! ## 6. Pure-model specification of `prove_f5w24_with_nonce_store`

Direct Aeneas translation of `crates/aspis-r1-cost-probe/src/f5w24_prover.rs:2060-2090`
stops at `PrePasses.ml:575` ("Early returns inside of loops are not supported yet").
The pure specification below models lines 2069–2089 line-for-line and proves:
- non-`Variant.S2` rejects with `Error.Semantic` before any entropy, reserve, or attempt call;
- `getrandom` failure or `reserve = false` rejects with `Error.Entropy` without calling `attempt`;
- the loop advances only on `Error.Rejected`, returns `Ok (proof, ranks, a)` on success,
  propagates any other error immediately, and returns `Error.AttemptsExhausted` after 8 rejections;
- under any duplicate-rejecting store (`reserve stmt seed seen = (seed ∉ seen, insert seed seen)`),
  every seed passed to `attempt` within a call is pairwise distinct. -/

abbrev WrapErr := AspisV2Wrap.aspis_r1_cost_probe.verifier.Error
abbrev WrapVariant := AspisV2Wrap.aspis_r1_cost_probe.transport.Variant
abbrev Seed32 := List U8

structure RetryTrace (Proof Ranks : Type) where
  outcome : core.result.Result (Proof × Ranks × ℕ) WrapErr
  consumed : List Seed32
  finalSeen : List Seed32

def wrapRetryLoop {Proof Ranks : Type}
    (stmtHash : Seed32)
    (draw : ℕ → Option Seed32)
    (reserve : Seed32 → Seed32 → List Seed32 → Bool × List Seed32)
    (attempt : Seed32 → core.result.Result (Proof × Ranks) WrapErr) :
    ℕ → ℕ → List Seed32 → RetryTrace Proof Ranks
  | _, 0, seen => ⟨.Err .AttemptsExhausted, [], seen⟩
  | a, k + 1, seen =>
    match draw a with
    | none => ⟨.Err .Entropy, [], seen⟩
    | some seed =>
      let (okRes, seen') := reserve stmtHash seed seen
      if !okRes then
        ⟨.Err .Entropy, [], seen'⟩
      else
        match attempt seed with
        | .Ok (proof, ranks) => ⟨.Ok (proof, ranks, a), [seed], seen'⟩
        | .Err .Rejected =>
          let rest := wrapRetryLoop stmtHash draw reserve attempt (a + 1) k seen'
          ⟨rest.outcome, seed :: rest.consumed, rest.finalSeen⟩
        | .Err e => ⟨.Err e, [seed], seen'⟩

def wrapRetryDriver {Proof Ranks : Type}
    (variant : WrapVariant)
    (encodeStmt : Option (List U8))
    (hash : List U8 → Seed32)
    (draw : ℕ → Option Seed32)
    (reserve : Seed32 → Seed32 → List Seed32 → Bool × List Seed32)
    (attempt : Seed32 → core.result.Result (Proof × Ranks) WrapErr)
    (seen0 : List Seed32) : RetryTrace Proof Ranks :=
  match variant with
  | .S2 =>
    match encodeStmt with
    | none => ⟨.Err .Semantic, [], seen0⟩
    | some pubBytes => wrapRetryLoop (hash pubBytes) draw reserve attempt 0 8 seen0
  | .S1 | .D => ⟨.Err .Semantic, [], seen0⟩

theorem wrapRetryDriver_non_s2 {Proof Ranks : Type}
    (v : WrapVariant) (hv : v ≠ .S2)
    (enc : Option (List U8)) (h : List U8 → Seed32)
    (draw : ℕ → Option Seed32)
    (reserve : Seed32 → Seed32 → List Seed32 → Bool × List Seed32)
    (attempt : Seed32 → core.result.Result (Proof × Ranks) WrapErr)
    (seen0 : List Seed32) :
    wrapRetryDriver v enc h draw reserve attempt seen0 = ⟨.Err .Semantic, [], seen0⟩ := by
  cases v with
  | S1 => rfl
  | D => rfl
  | S2 => exact absurd rfl hv

theorem wrapRetryLoop_draw_none {Proof Ranks : Type}
    (stmt : Seed32) (draw : ℕ → Option Seed32)
    (reserve : Seed32 → Seed32 → List Seed32 → Bool × List Seed32)
    (attempt : Seed32 → core.result.Result (Proof × Ranks) WrapErr)
    (a k : ℕ) (seen : List Seed32) (hd : draw a = none) :
    wrapRetryLoop stmt draw reserve attempt a (k + 1) seen = ⟨.Err .Entropy, [], seen⟩ := by
  simp [wrapRetryLoop, hd]

theorem wrapRetryLoop_reserve_false {Proof Ranks : Type}
    (stmt seed : Seed32) (draw : ℕ → Option Seed32)
    (reserve : Seed32 → Seed32 → List Seed32 → Bool × List Seed32)
    (attempt : Seed32 → core.result.Result (Proof × Ranks) WrapErr)
    (a k : ℕ) (seen seen' : List Seed32)
    (hd : draw a = some seed) (hr : reserve stmt seed seen = (false, seen')) :
    wrapRetryLoop stmt draw reserve attempt a (k + 1) seen = ⟨.Err .Entropy, [], seen'⟩ := by
  simp [wrapRetryLoop, hd, hr]

/-- Every seed consumed by `wrapRetryLoop` under a fresh-set store is pairwise distinct
and disjoint from the initial `seen` list. -/
theorem wrapRetryLoop_fresh_seeds_nodup {Proof Ranks : Type}
    (stmt : Seed32) (draw : ℕ → Option Seed32)
    (attempt : Seed32 → core.result.Result (Proof × Ranks) WrapErr) :
    let freshReserve : Seed32 → Seed32 → List Seed32 → Bool × List Seed32 :=
      fun _ seed seen => if seed ∈ seen then (false, seen) else (true, seed :: seen)
    ∀ a k seen,
      (wrapRetryLoop stmt draw freshReserve attempt a k seen).consumed.Nodup ∧
      ∀ s ∈ (wrapRetryLoop stmt draw freshReserve attempt a k seen).consumed, s ∉ seen := by
  intro freshReserve a k
  induction k generalizing a with
  | zero =>
    intro seen; exact ⟨List.nodup_nil, by simp [wrapRetryLoop]⟩
  | succ m ih =>
    intro seen
    unfold wrapRetryLoop
    cases hd : draw a with
    | none => exact ⟨List.nodup_nil, by simp⟩
    | some seed =>
      dsimp only [freshReserve]
      by_cases hmem : seed ∈ seen
      · simp [hmem]
      · simp only [hmem, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases ha : attempt seed with
        | Ok pr =>
          rcases pr with ⟨proof, ranks⟩
          exact ⟨List.nodup_singleton seed, by simpa using hmem⟩
        | Err e =>
          cases e with
          | Rejected =>
            obtain ⟨hnodup, hdisj⟩ := ih (a + 1) (seed :: seen)
            refine ⟨List.nodup_cons.mpr ⟨?_, hnodup⟩, ?_⟩
            · intro hsin; exact hdisj seed hsin (List.mem_cons_self ..)
            · intro s hs
              rcases List.mem_cons.mp hs with rfl | hrest
              · exact hmem
              · intro hsin; exact hdisj s hrest (List.mem_cons_of_mem seed hsin)
          | Parse | Semantic | Transcript | Relation | Merkle | Query
          | Checkpoint | Allocation | AttemptsExhausted | Entropy =>
            exact ⟨List.nodup_singleton seed, by simpa using hmem⟩

end V2.WrapRefine
