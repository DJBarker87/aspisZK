import AspisHonestPublicW12

/-! W14, part 2 (2 December 2026): Tree-capacity index bound (`WalletHonest20`, F-W12-1) and
construction of the source public witness `(pubR, sp, hsem, hpub, pc, hprov, hfeeCanon)` from `x`.

Rust tree capacity check:
- `crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs:205`:
  `|| source.next_pair_index >= POOL_V1_PAIR_CAPACITY`
- `crates/aspis-statement/src/pool_v1/pair_tree_profile.rs:35`:
  `pub const POOL_V1_PAIR_CAPACITY: u64 = 1u64 << POOL_V1_PAIR_TREE_DEPTH;` (= `2^20`).

`WalletHonest20` strengthens `WalletW11.WalletHonest` with `x.nextPairIndex < 2 ^ 20` as a new
definition that implies `WalletW11.WalletHonest`, discharges `TransitionW11.SourceTransitionProvenance`,
and constructs `(pubR, sp)` satisfying `r0.Public.semantic pubR = .ok sp`, projected equality
`hpub`, field canonicity `PubCanon sp`, provenance `SourceTransitionProvenance sp`, and
`Semantic.CanonicalFee sp.fee_amount sp.fee_payout_token_account` directly from `x`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PublicWitnessW14
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase AspisWideTower
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.payment_relation
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_terminal
open AspisRefine.Semantic AspisR1

/-- Wallet-honest relation with the Rust pair-tree capacity bound `x.nextPairIndex < 2^20`
(`pair_forest_semantic_terminal.rs:205`, `pair_tree_profile.rs:35`; finding F-W12-1). -/
def WalletHonest20 (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend) : Prop :=
  WalletW11.WalletHonest x w ∧ x.nextPairIndex < 2 ^ 20

/-- `WalletHonest20` implies `WalletW11.WalletHonest`. -/
theorem walletHonest20_to_w11 (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (h : WalletHonest20 x w) : WalletW11.WalletHonest x w := h.1

/-- `WalletHonest20` provides the tree-capacity bound `x.nextPairIndex < 2^20`. -/
theorem walletHonest20_index_lt (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (h : WalletHonest20 x w) : x.nextPairIndex < 2 ^ 20 := h.2

/-! ### Canonical representatives of model fields -/

def repM31 (v : M31Exact) : aspis_core.field.M31 :=
  Classical.choose (absM31_surjective v)

theorem repM31_canon (v : M31Exact) : CanonM31 (repM31 v) :=
  (Classical.choose_spec (absM31_surjective v)).1

theorem absM31_repM31 (v : M31Exact) : absM31 (repM31 v) = v :=
  (Classical.choose_spec (absM31_surjective v)).2

theorem maskEmbed_semanticBase_repM31 (v : M31Exact) :
    Semantic.maskEmbed (Semantic.semanticBase (repM31 v)) = AspisRefine.WideW1X.embed v := by
  have h1 : Semantic.semanticBase (repM31 v) = AspisRefine.WideW1X.embedQ v := by
    unfold Semantic.semanticBase
    rw [absM31_repM31]
    rfl
  rw [h1]
  rfl

def repDigest (d : R0P.Digest M31Exact) : Array aspis_core.field.M31 8#usize :=
  TerminalW7.arrOf (fun j => repM31 (d ⟨j.val, by have := j.isLt; scalar_tac⟩))

theorem repDigest_canon (d : R0P.Digest M31Exact) (j : Fin (8#usize).val) :
    CanonM31 (Semantic.arrayAt (repDigest d) j) := by
  simp only [repDigest, TerminalW7.arrayAt_arrOf]
  exact repM31_canon _

theorem mapDigest_semanticDigest_repDigest (d : R0P.Digest M31Exact) :
    (fun j : Fin 8 => Semantic.maskEmbed (Semantic.semanticDigest (repDigest d) j)) =
      (fun j : Fin 8 => AspisRefine.WideW1X.embed (d j)) := by
  funext j
  simp only [Semantic.semanticDigest, repDigest, TerminalW7.arrayAt_arrOf]
  exact maskEmbed_semanticBase_repM31 (d j)

def repBytes32 (bs : List (Fin 256)) (hlen : bs.length = 32) : Array U8 32#usize :=
  TerminalW7.arrOf (fun j => U8.ofNatCore
    (bs[j.val]'(by have := j.isLt; scalar_tac)).val
    (by have := (bs[j.val]'(by have := j.isLt; scalar_tac)).isLt; scalar_tac))

theorem repBytes32_roundtrip (bs : List (Fin 256)) (hlen : bs.length = 32) :
    (repBytes32 bs hlen).val.map (fun b => (⟨b.val, by scalar_tac⟩ : Fin 256)) = bs := by
  have hval : (repBytes32 bs hlen).val =
      List.ofFn (fun j : Fin (32#usize).val =>
        U8.ofNatCore (bs[j.val]'(by have := j.isLt; scalar_tac)).val
          (by have := (bs[j.val]'(by have := j.isLt; scalar_tac)).isLt; scalar_tac)) := rfl
  rw [hval]
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_ofFn]
    apply Fin.ext
    rfl

def repFn32 (f : Fin 32 → Fin 256) : Array U8 32#usize :=
  TerminalW7.arrOf (fun j => U8.ofNatCore (f ⟨j.val, by have := j.isLt; scalar_tac⟩).val
    (by have := (f ⟨j.val, by have := j.isLt; scalar_tac⟩).isLt; scalar_tac))

theorem repFn32_roundtrip (f : Fin 32 → Fin 256) (i : Fin 32) :
    (⟨((repFn32 f).val[i.val]'(by
      have h := (repFn32 f).property
      have h32 : (32#usize).val = 32 := by scalar_tac
      omega)).val, by scalar_tac⟩ : Fin 256) = f i := by
  apply Fin.ext
  have hval : (repFn32 f).val =
      List.ofFn (fun j : Fin (32#usize).val =>
        U8.ofNatCore (f ⟨j.val, by have := j.isLt; scalar_tac⟩).val
          (by have := (f ⟨j.val, by have := j.isLt; scalar_tac⟩).isLt; scalar_tac)) := rfl
  simp only [hval, List.getElem_ofFn]
  rfl

def repFrontier (fr : Fin 20 → R0P.Digest M31Exact) :
    Array (Array aspis_core.field.M31 8#usize) 20#usize :=
  TerminalW7.arrOf (fun k => repDigest (fr ⟨k.val, by have := k.isLt; scalar_tac⟩))

theorem repFrontier_canon (fr : Fin 20 → R0P.Digest M31Exact)
    (k : Fin (20#usize).val) (j : Fin (8#usize).val) :
    CanonM31 (Semantic.arrayAt (Semantic.arrayAt (repFrontier fr) k) j) := by
  simp only [repFrontier, TerminalW7.arrayAt_arrOf]
  exact repDigest_canon _ j

def repU64 (n : Nat) (hn : n < 2 ^ 64) : U64 :=
  U64.ofNatCore n (by change n < 2 ^ 64; exact hn)

def repU32 (n : Nat) (hn : n < 2 ^ 32) : U32 :=
  U32.ofNatCore n (by change n < 2 ^ 32; exact hn)

/-! ### Source public witness construction -/

/-- Constructs `(pubR, sp)` and discharges all six source-public obligations
`(hsem, hpub, pc, hprov, hfeeCanon)` directly from `WalletHonest20 x w`. -/
theorem sourcePublic_of_wallet20
    (x : R0P.Public SemanticPublicWire.M31) (w : SpendRelation.Wspend)
    (hw : WalletHonest20 x w) :
    ∃ (pubR : r0.Public) (sp : SemanticPublic),
      r0.Public.semantic pubR = .ok sp ∧
      SpendDataMap.mapPublic Semantic.maskEmbed (Semantic.semanticPublic sp) =
        AspisRefine.WideW1X.pubE x ∧
      TerminalW7.PubCanon sp ∧
      TransitionW11.SourceTransitionProvenance sp ∧
      Semantic.CanonicalFee sp.fee_amount sp.fee_payout_token_account := by
  have hcan : PublicOptionShape.canonical x := hw.1.1.1.1.1
  have hidx20 : x.nextPairIndex < 2 ^ 20 := hw.2
  have hidx64 : x.nextPairIndex < 2 ^ 64 := by omega
  have hidx1_64 : x.nextPairIndex + 1 < 2 ^ 64 := by omega
  have hlen_bind : PublicOptionShape.bindingLengths x ∧ PublicOptionShape.feeCanonical x := by
    cases hxv : x.variant with
    | privateTransfer =>
      simp only [PublicOptionShape.canonical, hxv] at hcan
      exact ⟨hcan.2.2.2.1, hcan.2.2.2.2⟩
    | withdrawal =>
      simp only [PublicOptionShape.canonical, hxv] at hcan
      exact ⟨hcan.2.2.2.2.1, hcan.2.2.2.2.2⟩
  have hpool_len : x.pool.length = 32 := hlen_bind.1.1
  have hdom_len : x.deploymentDomain.length = 32 := hlen_bind.1.2.1
  have hfee_can : PublicOptionShape.feeCanonical x := hlen_bind.2
  let poolA := repBytes32 x.pool hpool_len
  let domA := repBytes32 x.deploymentDomain hdom_len
  let feeAmt : U32 := repU32 x.fee_amount.val x.fee_amount.isLt
  let feePay := repFn32 x.fee_payout_token_account
  let deliv := repFn32 x.delivery_digest
  let ancSeq : U64 := repU64 x.anchor_sequence.val x.anchor_sequence.isLt
  let idxU64 : U64 := repU64 x.nextPairIndex hidx64
  let nextIdxU64 : U64 := repU64 (x.nextPairIndex + 1) hidx1_64
  let trans : PoolV1PairLatePublicStatementV1 :=
    { live_snapshot :=
        { pool := poolA,
          deployment_domain := domA,
          sequence := idxU64,
          next_pair_index := idxU64,
          current_root := repDigest x.anchor,
          frontier := repFrontier x.snapshotFrontier },
      candidate_afterstate :=
        { next_pair_index := nextIdxU64,
          next_root := repDigest x.nextRoot,
          next_frontier := repFrontier x.nextFrontier } }
  have hfeeCanon_val : Semantic.CanonicalFee feeAmt feePay := by
    unfold Semantic.CanonicalFee
    have hfp_val : feePay.val =
        List.ofFn (fun j : Fin (32#usize).val =>
          U8.ofNatCore (x.fee_payout_token_account ⟨j.val, by have := j.isLt; scalar_tac⟩).val
            (by have := (x.fee_payout_token_account ⟨j.val, by have := j.isLt; scalar_tac⟩).isLt; scalar_tac)) := rfl
    have hrep_val : (Array.repeat 32#usize 0#u8).val = List.replicate (32#usize).val 0#u8 := rfl
    constructor
    · intro h0
      have hv0 : x.fee_amount.val = 0 := by
        have := congrArg UScalar.val h0
        simpa [feeAmt, repU32] using this
      have hall0 : ∀ i : Fin 32, x.fee_payout_token_account i = 0 := hfee_can.2.mp hv0
      have hlist : feePay.to_slice.val = (Array.repeat 32#usize 0#u8).to_slice.val := by
        change feePay.val = (Array.repeat 32#usize 0#u8).val
        rw [hfp_val, hrep_val]
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          have hi32 : i < 32 := by
            have h32 : (32#usize).val = 32 := by scalar_tac
            simp only [List.length_ofFn] at hi1; omega
          have hzi := hall0 ⟨i, hi32⟩
          simp only [List.getElem_ofFn, List.getElem_replicate]
          apply UScalar.eq_of_val_eq
          change (x.fee_payout_token_account ⟨i, hi32⟩).val = 0
          rw [hzi]; rfl
      exact Slice.ext _ _ hlist
    · intro hs
      have hlist : feePay.val = (Array.repeat 32#usize 0#u8).val := congrArg Slice.val hs
      have hall0 : ∀ i : Fin 32, x.fee_payout_token_account i = 0 := by
        intro i
        have hi32 : i.val < (32#usize).val := by have := i.isLt; scalar_tac
        have hval := congrArg (fun l : List U8 => l[i.val]?) hlist
        rw [hfp_val, hrep_val, List.getElem?_ofFn, dif_pos hi32,
          List.getElem?_replicate, if_pos hi32] at hval
        have hu := Option.some.inj hval
        have hvu := congrArg UScalar.val hu
        apply Fin.ext
        exact hvu
      have hv0 : x.fee_amount.val = 0 := hfee_can.2.mpr hall0
      apply UScalar.eq_of_val_eq
      simpa [feeAmt, repU32] using hv0
  cases hxv : x.variant with
  | privateTransfer =>
    simp only [PublicOptionShape.canonical, hxv] at hcan
    obtain ⟨rec, hrec⟩ := Option.isSome_iff_exists.mp hcan.1
    have hwa : x.withdrawalAmount = none := hcan.2.1
    have hdest : x.destination = none := hcan.2.2.1
    let pubT : PoolV1PrivateTransferPublicV1 :=
      { pool := poolA,
        deployment_domain := domA,
        anchor_sequence := ancSeq,
        anchor_root := repDigest x.anchor,
        nullifier := repDigest x.nullifier,
        asset_id := repM31 x.assetId,
        recipient_commitment := repDigest rec,
        change_commitment := repDigest x.change,
        fee_amount := feeAmt,
        fee_payout_token_account := feePay,
        delivery_digest := deliv }
    let pubR : r0.Public := r0.Public.Transfer pubT trans
    let sp : SemanticPublic :=
      { variant := CompiledVariant.PrivateTransfer,
        pool := poolA,
        deployment_domain := domA,
        anchor := repDigest x.anchor,
        nullifier := repDigest x.nullifier,
        asset_id := repM31 x.assetId,
        recipient := some (repDigest rec),
        change := repDigest x.change,
        withdrawal_amount := none,
        fee_amount := feeAmt,
        fee_payout_token_account := feePay,
        delivery_digest := deliv,
        anchor_sequence := ancSeq,
        destination := none,
        transition := trans }
    refine ⟨pubR, sp, rfl, ?_, ?_, ?_, hfeeCanon_val⟩
    · -- hpub
      cases x with
      | mk var anc nul asset rcp chg wa npi sfr nr nfr pool dom dest fa fpa dd aseq =>
        dsimp only at hxv hrec hwa hdest hpool_len hdom_len
        subst hxv; subst hrec; subst hwa; subst hdest
        simp only [SpendDataMap.mapPublic, Semantic.semanticPublic, AspisRefine.WideW1X.pubE,
          sp, trans, absVariant, Option.map_some, Option.map_none]
        congr 1
        · exact mapDigest_semanticDigest_repDigest anc
        · exact mapDigest_semanticDigest_repDigest nul
        · exact maskEmbed_semanticBase_repM31 asset
        · exact congrArg some (mapDigest_semanticDigest_repDigest rec)
        · exact mapDigest_semanticDigest_repDigest chg
        · funext k; simp only [repFrontier, TerminalW7.arrayAt_arrOf]
          exact mapDigest_semanticDigest_repDigest (sfr k)
        · exact mapDigest_semanticDigest_repDigest nr
        · funext k; simp only [repFrontier, TerminalW7.arrayAt_arrOf]
          exact mapDigest_semanticDigest_repDigest (nfr k)
        · exact repBytes32_roundtrip pool hpool_len
        · exact repBytes32_roundtrip dom hdom_len
        · funext i; exact repFn32_roundtrip fpa i
        · funext i; exact repFn32_roundtrip dd i
    · -- PubCanon
      refine ⟨repDigest_canon x.anchor, repDigest_canon x.nullifier, ?_, repDigest_canon x.change,
        repFrontier_canon x.snapshotFrontier, repDigest_canon x.nextRoot,
        repFrontier_canon x.nextFrontier, repM31_canon x.assetId, ?_⟩
      · intro v hv j; cases Option.some.inj hv; exact repDigest_canon rec j
      · show CanonM31 (core.option.Option.unwrap_or none 0#u32)
        unfold CanonM31 core.option.Option.unwrap_or
        decide
    · -- SourceTransitionProvenance
      exact ⟨rfl, rfl, rfl, by simpa [sp, trans, idxU64, repU64] using hidx20,
        by simp [sp, trans, idxU64, nextIdxU64, repU64]⟩
  | withdrawal =>
    simp only [PublicOptionShape.canonical, hxv] at hcan
    have hrec : x.recipient = none := Option.isNone_iff_eq_none.mp hcan.1
    obtain ⟨amt, hamt⟩ := Option.isSome_iff_exists.mp hcan.2.1
    obtain ⟨dest, hdest⟩ := Option.isSome_iff_exists.mp hcan.2.2.2.1
    have hdest_len : dest.length = 32 := hlen_bind.1.2.2 dest hdest
    let destA := repBytes32 dest hdest_len
    let pubW : PoolV1WithdrawalPublicV1 :=
      { pool := poolA,
        deployment_domain := domA,
        anchor_sequence := ancSeq,
        anchor_root := repDigest x.anchor,
        nullifier := repDigest x.nullifier,
        asset_id := repM31 x.assetId,
        amount := repM31 amt,
        destination_token_account := destA,
        change_commitment := repDigest x.change,
        fee_amount := feeAmt,
        fee_payout_token_account := feePay,
        delivery_digest := deliv }
    let pubR : r0.Public := r0.Public.Withdrawal pubW trans
    let sp : SemanticPublic :=
      { variant := CompiledVariant.Withdrawal,
        pool := poolA,
        deployment_domain := domA,
        anchor := repDigest x.anchor,
        nullifier := repDigest x.nullifier,
        asset_id := repM31 x.assetId,
        recipient := none,
        change := repDigest x.change,
        withdrawal_amount := some (repM31 amt),
        fee_amount := feeAmt,
        fee_payout_token_account := feePay,
        delivery_digest := deliv,
        anchor_sequence := ancSeq,
        destination := some destA,
        transition := trans }
    refine ⟨pubR, sp, rfl, ?_, ?_, ?_, hfeeCanon_val⟩
    · -- hpub
      cases x with
      | mk var anc nul asset rcp chg wa npi sfr nr nfr pool dom dst fa fpa dd aseq =>
        dsimp only at hxv hrec hamt hdest hpool_len hdom_len
        subst hxv; subst hrec; subst hamt; subst hdest
        simp only [SpendDataMap.mapPublic, Semantic.semanticPublic, AspisRefine.WideW1X.pubE,
          sp, trans, absVariant, Option.map_some, Option.map_none]
        congr 1
        · exact mapDigest_semanticDigest_repDigest anc
        · exact mapDigest_semanticDigest_repDigest nul
        · exact maskEmbed_semanticBase_repM31 asset
        · exact mapDigest_semanticDigest_repDigest chg
        · exact congrArg some (maskEmbed_semanticBase_repM31 amt)
        · funext k; simp only [repFrontier, TerminalW7.arrayAt_arrOf]
          exact mapDigest_semanticDigest_repDigest (sfr k)
        · exact mapDigest_semanticDigest_repDigest nr
        · funext k; simp only [repFrontier, TerminalW7.arrayAt_arrOf]
          exact mapDigest_semanticDigest_repDigest (nfr k)
        · exact repBytes32_roundtrip pool hpool_len
        · exact repBytes32_roundtrip dom hdom_len
        · exact congrArg some (repBytes32_roundtrip dest hdest_len)
        · funext i; exact repFn32_roundtrip fpa i
        · funext i; exact repFn32_roundtrip dd i
    · -- PubCanon
      refine ⟨repDigest_canon x.anchor, repDigest_canon x.nullifier, ?_, repDigest_canon x.change,
        repFrontier_canon x.snapshotFrontier, repDigest_canon x.nextRoot,
        repFrontier_canon x.nextFrontier, repM31_canon x.assetId, ?_⟩
      · intro v hv; simp [sp] at hv
      · show CanonM31 (core.option.Option.unwrap_or (some (repM31 amt)) 0#u32)
        simpa [core.option.Option.unwrap_or] using repM31_canon amt
    · -- SourceTransitionProvenance
      exact ⟨rfl, rfl, rfl, by simpa [sp, trans, idxU64, repU64] using hidx20,
        by simp [sp, trans, idxU64, nextIdxU64, repU64]⟩

#print axioms walletHonest20_to_w11
#print axioms walletHonest20_index_lt
#print axioms sourcePublic_of_wallet20
end AspisRefine.PublicWitnessW14
