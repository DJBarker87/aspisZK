import AspisHonestComposeW11

/-! W12 Goal 2: discharge the `invalid_withdrawal_amount` guard in
`ComposeW11.publicChecks_of_wallet` directly from `WalletW11.WalletHonest`,
projected public equality `hpub`, and `TerminalW7.PubCanon p`.
No extra premise is added; `hamt` is removed from `publicChecks_of_wallet_w12`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PublicW12
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase AspisWideTower
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisRefine.Semantic AspisR1

/-- Derives `invalid_withdrawal_amount p.withdrawal_amount = .ok false` from
the wallet-honest spend relation, public projection equality, and source field canonicity. -/
theorem invalid_withdrawal_amount_of_wallet
    (p : SemanticPublic) (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : WalletW11.WalletHonest x w)
    (hpub : SpendDataMap.mapPublic Semantic.maskEmbed (Semantic.semanticPublic p) =
      AspisRefine.WideW1X.pubE x)
    (pc : TerminalW7.PubCanon p) :
    invalid_withdrawal_amount p.withdrawal_amount = .ok false := by
  cases hpw : p.withdrawal_amount with
  | none =>
    simp [invalid_withdrawal_amount]
  | some a =>
    have hwa := congrArg R0P.Public.withdrawalAmount hpub
    simp only [SpendDataMap.mapPublic, Semantic.semanticPublic, AspisRefine.WideW1X.pubE,
      hpw, Option.map_some] at hwa
    cases hxv : x.variant with
    | privateTransfer =>
      have hcan := hw.1.1.1.1
      cases hxwa : x.withdrawalAmount with
      | none => rw [hxwa] at hwa; simp at hwa
      | some v => simp [PublicOptionShape.canonical, hxv, hxwa] at hcan
    | withdrawal =>
      have hxw : x.withdrawalAmount = some (w.outputValue.val : SemanticPublicWire.M31) :=
        HonestSpend.amount_withdrawal x w hw.1.1.1 hxv
      have hpos : 0 < w.outputValue.val :=
        HonestSpend.output_pos_of x w hw.1.1.1 hxv
      have hlt : w.outputValue.val < 2 ^ 30 := w.outputValue.isLt
      rw [hxw, Option.map_some] at hwa
      have heq : maskEmbed (semanticBase a) =
          AspisRefine.WideW1X.embed (w.outputValue.val : SemanticPublicWire.M31) :=
        Option.some.inj hwa
      have hq : semanticBase a = ⟨⟨(w.outputValue.val : M31Exact), 0⟩, 0⟩ :=
        maskEmbed.injective heq
      have h1 : absM31 a = (w.outputValue.val : M31Exact) :=
        congrArg (fun z : QM31Exact => z.1.1) hq
      have ha_canon : CanonM31 a := by
        have hcw := pc.2.2.2.2.2.2.2.2
        simpa [hpw, core.option.Option.unwrap_or] using hcw
      have hval : a.val = w.outputValue.val := by
        unfold absM31 at h1
        have hmod := congrArg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha_canon] at hmod
        change a.val = w.outputValue.val % 2147483647 at hmod
        omega
      have hne0 : a ≠ 0#u32 := by
        intro hz
        rw [hz] at hval
        change 0 = w.outputValue.val at hval
        omega
      have hsh : U32.wrapping_shl 1#u32 30#u32 = 1073741824#u32 := rfl
      have hnotge : ¬ (a ≥ 1073741824#u32) := by
        change ¬ (a.val ≥ 1073741824)
        omega
      unfold invalid_withdrawal_amount
      simp only [if_neg hne0, hsh, lift, bind_ok, decide_eq_false hnotge]

/-- `ComposeW11.publicChecks_of_wallet` with the `invalid_withdrawal_amount` premise discharged. -/
theorem publicChecks_of_wallet_w12
    (p : SemanticPublic) (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : WalletW11.WalletHonest x w)
    (hpub : SpendDataMap.mapPublic Semantic.maskEmbed (Semantic.semanticPublic p) =
      AspisRefine.WideW1X.pubE x)
    (pc : TerminalW7.PubCanon p)
    (hprov : TransitionW11.SourceTransitionProvenance p)
    (hfeeCanon : Semantic.CanonicalFee p.fee_amount p.fee_payout_token_account) :
    TerminalW10.PublicChecks p :=
  ComposeW11.publicChecks_of_wallet p x w hw hpub pc hprov hfeeCanon
    (invalid_withdrawal_amount_of_wallet p x w hw hpub pc)

#print axioms invalid_withdrawal_amount_of_wallet
#print axioms publicChecks_of_wallet_w12
end AspisRefine.PublicW12
