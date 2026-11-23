import AspisTokenKinds51
import AspisInitialState51
import AspisThreading43

/-! Round 51, part 4. A threaded history with a frozen vault, through `Transactions13` into `sequence_solvency51`.

The four transactions, from a before-state `s0` in which the vault image `s0 key` is the initial image:
 1. a third party freezes the vault (FreezeAccount, `freeze_class51`, class `token`): state `h1`;
 2. a Pool-program transaction whose Token CPI into the frozen vault is refused (a failed transaction, class `failed`, with a
    payer fee and nothing else rolled back): state `h2`;
 3. the third party thaws the vault (ThawAccount, `thaw_class51`, class `token`): state `h3`;
 4. a transfer of 1 unit into the vault succeeds (`transfer_in_class51`, class `token`): state `h4`.
`history_freeze_thaw51` proves that these four, in this order, are threaded by `Transactions13 [..] s0 h4` and are in `TxClass51`
at the vault `key`, so that `sequence_solvency51` gives `SolvencyConclusion4 pool token key obs s0 h4`; it also evaluates the vault
amounts at the five states (`A, A, A, A, A + 1` with `A = littleEndian1 ((initial data drop 64) take 8)`), the state bytes of the
vault (`1, 2, 2, 1, 1`) and the Pool deposit and debit sums over the history (both zero; the transfer in is a credit that no Pool
deposit matches).

`refused_while_frozen51`: for ANY execution relation satisfying row F (`frozenRefuses49`), the Token transfer of the second
transaction cannot succeed at `h1`, because the vault is frozen. This is what makes the failure of that transaction forced rather than
decorative: the failed transaction class itself does not look inside its instruction tree.

What this is not: the Pool instruction of transaction 2 is a plain Pool-program call, not the emitted deposit handler; the source of
the transfer in is an account whose own balance is not modelled (it is not a non-native Initialized image); the executions `exec` of
transactions 1, 3 and 4 allow exactly one call each. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix51
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultCons.Sequence17
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix43 AspisRefine.BorrowFix45 AspisRefine.BorrowFix48 AspisRefine.BorrowFix2
attribute [local instance] Classical.propDecidable

/-- Total forms of the two image edits (identity when the width is not 165). -/
def withStateT51 (img : account_write.AccountCopyV1) (v : U8) : account_write.AccountCopyV1 :=
  if hb : img.copied_data.deref.val.length = 165 then withState51 img v hb else img

theorem withStateT_eq51 (img : account_write.AccountCopyV1) (v : U8)
    (hb : img.copied_data.deref.val.length = 165) : withStateT51 img v = withState51 img v hb := by
  simp [withStateT51, hb]

def newImgT51 (img : account_write.AccountCopyV1) (x : U64) : account_write.AccountCopyV1 :=
  if hb : img.copied_data.deref.val.length = 165 then newImg45 img x hb else img

theorem newImgT_eq51 (img : account_write.AccountCopyV1) (x : U64)
    (hb : img.copied_data.deref.val.length = 165) : newImgT51 img x = newImg45 img x hb := by
  simp [newImgT51, hb]

def hist1_51 (s0 : PhysicalAccountState) (key : solana_pubkey.Pubkey) : PhysicalAccountState :=
  stateIn45 s0 key (withStateT51 (s0 key) 2#u8)

def hist2_51 (s0 : PhysicalAccountState) (key fp : solana_pubkey.Pubkey) (bal : U64) : PhysicalAccountState :=
  FeeRollback43 (hist1_51 s0 key) fp bal none

def hist3_51 (s0 : PhysicalAccountState) (key fp : solana_pubkey.Pubkey) (bal : U64) : PhysicalAccountState :=
  stateIn45 (hist2_51 s0 key fp bal) key (withStateT51 (hist2_51 s0 key fp bal key) 1#u8)

def hist4_51 (s0 : PhysicalAccountState) (key fp : solana_pubkey.Pubkey) (bal : U64) (x : U64) :
    PhysicalAccountState :=
  stateIn45 (hist3_51 s0 key fp bal) key (newImgT51 (hist3_51 s0 key fp bal key) x)

def depositRoot51 (pool token src imint key auth : solana_pubkey.Pubkey) (s : PhysicalAccountState) : Execution21 :=
  .call (plainIx6 pool) emptyInfos6 [] s s false
    (.call (transferOne2 token src imint key auth) emptyInfos6 [auth] s s false (.atom s s))

def failedDeposit51 (pool token src imint key auth fp : solana_pubkey.Pubkey) (bal : U64)
    (s : PhysicalAccountState) : ObservedTransaction13 :=
  (⟨[depositRoot51 pool token src imint key auth s], s, s, s, FeeRollback43 s fp bal none, false⟩, [])

theorem ord_stateIn51 (token pda key : solana_pubkey.Pubkey) (s : PhysicalAccountState)
    (img : account_write.AccountCopyV1) (hl : img.copied_data.deref.val.length = 165)
    (h : OrdinaryAuthority16 token pda s) : OrdinaryAuthority16 token pda (stateIn45 s key img) := by
  by_cases hk : pda = key
  · subst hk
    right
    simp [stateIn45, hl]
  · simpa [OrdinaryAuthority16, stateIn45, hk] using h

theorem ord_fee51 (token pda : solana_pubkey.Pubkey) (s : PhysicalAccountState) (fp : solana_pubkey.Pubkey) (bal : U64)
    (h : OrdinaryAuthority16 token pda s) : OrdinaryAuthority16 token pda (FeeRollback43 s fp bal none) := by
  simpa [OrdinaryAuthority16, FeeRollback43] using h

/-- A frozen vault refuses a transfer into it, under row F, for any execution relation. -/
theorem refused_while_frozen51 (token src imint key auth : solana_pubkey.Pubkey)
    (exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState)
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
    (before after : PhysicalAccountState) (fz : FrozenAccount48 token (before key)) :
    exec (transferOne2 token src imint key auth) before ≠ some after := by
  intro hex
  have := (rowF (transferOne2 token src imint key auth, []) before after src key 1 rfl hex).1
    (decode_in45 token src imint key auth [])
  exact this.2 fz

def histTxs51 (pool token src imint auth mint key fp : solana_pubkey.Pubkey) (bal x : U64)
    (s0 : PhysicalAccountState) : List ObservedTransaction13 :=
  [oneTx51 (toggleIx51 token 10#u8 key mint auth) s0 (hist1_51 s0 key),
   failedDeposit51 pool token src imint key auth fp bal (hist1_51 s0 key),
   oneTx51 (toggleIx51 token 11#u8 key mint auth) (hist2_51 s0 key fp bal) (hist3_51 s0 key fp bal),
   oneTx51 (transferOne2 token src imint key auth) (hist3_51 s0 key fp bal) (hist4_51 s0 key fp bal x)]

def histObs51 (token src imint auth mint key fp : solana_pubkey.Pubkey) (bal x : U64)
    (s0 : PhysicalAccountState) : Observations1 :=
  [[scopedReceipts16 token [] (oneRoot51 (toggleIx51 token 10#u8 key mint auth) s0 (hist1_51 s0 key))],
   [],
   [scopedReceipts16 token [] (oneRoot51 (toggleIx51 token 11#u8 key mint auth) (hist2_51 s0 key fp bal)
      (hist3_51 s0 key fp bal))],
   [scopedReceipts16 token [] (oneRoot51 (transferOne2 token src imint key auth) (hist3_51 s0 key fp bal)
      (hist4_51 s0 key fp bal x))]]

theorem toggle_prog51 (token : solana_pubkey.Pubkey) (tag : U8) (vault mint auth : solana_pubkey.Pubkey) :
    (toggleIx51 token tag vault mint auth).program_id = token := rfl

theorem transfer_prog51 (token src imint key auth : solana_pubkey.Pubkey) :
    (transferOne2 token src imint key auth).program_id = token := rfl

theorem contrib_freeze51 (pool token key vault mint auth : solana_pubkey.Pubkey) :
    contribution4 pool token key (toggleIx51 token 10#u8 vault mint auth, []) = (0, 0, 0) := by
  have h := decode_freeze51 token vault mint auth []
  simp [contribution4, decodedFlow4, h, toggle_prog51]

theorem contrib_thaw51 (pool token key vault mint auth : solana_pubkey.Pubkey) :
    contribution4 pool token key (toggleIx51 token 11#u8 vault mint auth, []) = (0, 0, 0) := by
  have h := decode_thaw51 token vault mint auth []
  simp [contribution4, decodedFlow4, h, toggle_prog51]

theorem contrib_transfer_in51 (pool token key src imint auth : solana_pubkey.Pubkey) (srcNe : src ≠ key) :
    contribution4 pool token key (transferOne2 token src imint key auth, []) = (0, 0, 1) := by
  have h := decode_in45 token src imint key auth []
  simp [contribution4, decodedFlow4, h, transfer_prog51, srcNe]

theorem history_freeze_thaw51
    (pool token system pda mint key src imint auth fp : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (s0 : PhysicalAccountState) (bal x : U64)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (systemDifferent : system ≠ token)
    (notPool : token ≠ pool) (canonical : Canonical11 pool pda) (init : Initial11 token mint pda initial)
    (atKey : s0 key = initial) (pdaOrdinary : OrdinaryAuthority16 token pda s0)
    (srcNe : src ≠ key) (srcNotNN : ¬ NonNative3 token (s0 src)) (srcNotFrozen : ¬ FrozenAccount48 token (s0 src))
    (hx : x.val = littleEndian1 ((initial.copied_data.deref.val.drop 64).take 8) + 1)
    (payerSystem : (s0 fp).copied_owner = system) (le : bal.val ≤ (s0 fp).copied_lamports.val) :
    Transactions13 (histTxs51 pool token src imint auth mint key fp bal x s0) s0 (hist4_51 s0 key fp bal x) ∧
    SolvencyConclusion4 pool token key (histObs51 token src imint auth mint key fp bal x s0) s0
      (hist4_51 s0 key fp bal x) ∧
    (vaultAmount1 (s0 key) = some (littleEndian1 ((initial.copied_data.deref.val.drop 64).take 8)) ∧
     vaultAmount1 (hist1_51 s0 key key) = some (littleEndian1 ((initial.copied_data.deref.val.drop 64).take 8)) ∧
     vaultAmount1 (hist2_51 s0 key fp bal key) = some (littleEndian1 ((initial.copied_data.deref.val.drop 64).take 8)) ∧
     vaultAmount1 (hist3_51 s0 key fp bal key) = some (littleEndian1 ((initial.copied_data.deref.val.drop 64).take 8)) ∧
     vaultAmount1 (hist4_51 s0 key fp bal x key) =
       some (littleEndian1 ((initial.copied_data.deref.val.drop 64).take 8) + 1)) ∧
    (stateByte11 (s0 key) = some 1#u8 ∧ stateByte11 (hist1_51 s0 key key) = some 2#u8 ∧
     stateByte11 (hist2_51 s0 key fp bal key) = some 2#u8 ∧ stateByte11 (hist3_51 s0 key fp bal key) = some 1#u8 ∧
     stateByte11 (hist4_51 s0 key fp bal x key) = some 1#u8) ∧
    sequenceSum17 (deposits16 pool token key) (histObs51 token src imint auth mint key fp bal x s0) = 0 ∧
    sequenceSum17 (debits16 pool token key) (histObs51 token src imint auth mint key fp bal x s0) = 0 := by
  have width := (initial_shape51 token mint pda initial init).1
  have nn0 : NonNative3 token (s0 key) := by rw [atKey]; exact initial_nonNative51 token mint pda initial init
  have hb0 := nn0.2.1
  have keyOwner : (s0 key).copied_owner = token := nn0.1
  have hkfp : key ≠ fp := by
    intro h; subst h; rw [keyOwner] at payerSystem; exact systemDifferent payerSystem.symm
  have h1key : hist1_51 s0 key key = withState51 (s0 key) 2#u8 hb0 := by
    simp [hist1_51, stateIn_key45, withStateT_eq51 _ _ hb0]
  have h1other : ∀ k, k ≠ key → hist1_51 s0 key k = s0 k := fun k hk => by
    simp [hist1_51, stateIn_other45 _ _ _ _ hk]
  have h2key : hist2_51 s0 key fp bal key = hist1_51 s0 key key := by
    simp [hist2_51, FeeRollback43, hkfp]
  have len1 : (hist1_51 s0 key key).copied_data.deref.val.length = 165 := by
    rw [h1key]; exact withState_len51 _ _ hb0
  have shape0 : NonNativeShape48 token (s0 key) := ((nonNative3_iff48 token _).1 nn0).1
  have fz1 : FrozenNonNative50 token (hist1_51 s0 key key) := by
    rw [h1key]; exact withState_frozen51 token _ hb0 shape0
  have fz2 : FrozenNonNative50 token (hist2_51 s0 key fp bal key) := by rw [h2key]; exact fz1
  have h3key : hist3_51 s0 key fp bal key = withState51 (hist2_51 s0 key fp bal key) 1#u8 fz2.2.1 := by
    simp [hist3_51, stateIn_key45, withStateT_eq51 _ _ fz2.2.1]
  have shape2 : NonNativeShape48 token (hist2_51 s0 key fp bal key) := ⟨fz2.1, fz2.2.1, fz2.2.2.2⟩
  have nn3 : NonNative3 token (hist3_51 s0 key fp bal key) := by
    rw [h3key, nonNative3_iff48]
    refine ⟨withState_shape51 token _ 1#u8 fz2.2.1 shape2, ?_⟩
    have := withState_stateByte51 (hist2_51 s0 key fp bal key) 1#u8 fz2.2.1
    simpa [stateByte11, List.head?_drop] using this
  have ord1 : OrdinaryAuthority16 token pda (hist1_51 s0 key) := by
    refine ord_stateIn51 token pda key s0 _ ?_ pdaOrdinary
    rw [withStateT_eq51 _ _ hb0]; exact withState_len51 _ _ hb0
  have ord2 : OrdinaryAuthority16 token pda (hist2_51 s0 key fp bal) := ord_fee51 token pda _ fp bal ord1
  have ord3 : OrdinaryAuthority16 token pda (hist3_51 s0 key fp bal) := by
    refine ord_stateIn51 token pda key _ _ ?_ ord2
    rw [withStateT_eq51 _ _ fz2.2.1]; exact withState_len51 _ _ fz2.2.1
  have fpk : fp ≠ key := hkfp.symm
  have srcOD : (hist3_51 s0 key fp bal src).copied_owner = (s0 src).copied_owner ∧
      (hist3_51 s0 key fp bal src).copied_data = (s0 src).copied_data := by
    have hs : hist1_51 s0 key src = s0 src := h1other src srcNe
    simp [hist3_51, hist2_51, stateIn45, srcNe, FeeRollback43, hs]
  have srcNotNN3 : ¬ NonNative3 token (hist3_51 s0 key fp bal src) := by
    intro h
    apply srcNotNN
    unfold NonNative3 at h ⊢
    rw [srcOD.1, srcOD.2] at h
    exact h
  have srcNotFrozen3 : ¬ FrozenAccount48 token (hist3_51 s0 key fp bal src) := by
    intro h
    apply srcNotFrozen
    unfold FrozenAccount48 at h ⊢
    rw [srcOD.1, srcOD.2] at h
    exact h
  have amt0 : vaultAmount1 (s0 key) = some (littleEndian1 ((initial.copied_data.deref.val.drop 64).take 8)) := by
    rw [atKey]; exact amount_of_len51 initial width
  have amt1 : vaultAmount1 (hist1_51 s0 key key) = vaultAmount1 (s0 key) := by
    rw [h1key]; exact withState_amount51 _ _ hb0
  have amt2 : vaultAmount1 (hist2_51 s0 key fp bal key) = vaultAmount1 (s0 key) := by
    rw [h2key, amt1]
  have amt3 : vaultAmount1 (hist3_51 s0 key fp bal key) = vaultAmount1 (s0 key) := by
    rw [h3key, withState_amount51, amt2]
  have hx3 : x.val = littleEndian1 (((hist3_51 s0 key fp bal key).copied_data.deref.val.drop 64).take 8) + 1 := by
    have e := amount_of_len51 (hist3_51 s0 key fp bal key) nn3.2.1
    rw [amt3, amt0] at e
    have e2 := Option.some.inj e
    rw [hx, e2]
  have h4key : hist4_51 s0 key fp bal x key = newImg45 (hist3_51 s0 key fp bal key) x nn3.2.1 := by
    simp [hist4_51, stateIn_key45, newImgT_eq51 _ _ nn3.2.1]
  have amt4 : vaultAmount1 (hist4_51 s0 key fp bal x key) =
      some (littleEndian1 ((initial.copied_data.deref.val.drop 64).take 8) + 1) := by
    rw [h4key]
    have : vaultAmount1 (newImg45 (hist3_51 s0 key fp bal key) x nn3.2.1) = some x.val := by
      unfold newImg45
      rw [replace_amount45]
      rw [AspisRefine.BorrowFix24.amount_wire24]
    rw [this, hx]
  have payer1 : ((hist1_51 s0 key) fp).copied_owner = system := by rw [h1other fp fpk]; exact payerSystem
  have le1 : bal.val ≤ ((hist1_51 s0 key) fp).copied_lamports.val := by rw [h1other fp fpk]; exact le
  have c1 : TxClass51 pool token key initial (oneTx51 (toggleIx51 token 10#u8 key mint auth) s0 (hist1_51 s0 key))
      [scopedReceipts16 token [] (oneRoot51 (toggleIx51 token 10#u8 key mint auth) s0 (hist1_51 s0 key))] := by
    have := freeze_class51 pool token system pda mint key auth initial s0 systemId systemDifferent notPool
      canonical init width pdaOrdinary nn0
    simpa only [hist1_51, withStateT_eq51 _ _ hb0] using this
  have c2 : TxClass51 pool token key initial
      (failedDeposit51 pool token src imint key auth fp bal (hist1_51 s0 key)) [] :=
    TxClass51.failed system rfl rfl
      (fee_rollback_row43 system [depositRoot51 pool token src imint key auth (hist1_51 s0 key)]
        (hist1_51 s0 key) (hist1_51 s0 key) (hist1_51 s0 key) fp bal none payer1 le1 (by intro nk d h; simp at h))
      ⟨systemId, fun k => ⟨rfl, Or.inl rfl⟩⟩ systemDifferent
  have c3 : TxClass51 pool token key initial
      (oneTx51 (toggleIx51 token 11#u8 key mint auth) (hist2_51 s0 key fp bal) (hist3_51 s0 key fp bal))
      [scopedReceipts16 token [] (oneRoot51 (toggleIx51 token 11#u8 key mint auth) (hist2_51 s0 key fp bal)
        (hist3_51 s0 key fp bal))] := by
    have := thaw_class51 pool token system pda mint key auth initial (hist2_51 s0 key fp bal) systemId
      systemDifferent notPool canonical init width ord2 fz2
    simpa only [hist3_51, withStateT_eq51 _ _ fz2.2.1] using this
  have c4 : TxClass51 pool token key initial
      (oneTx51 (transferOne2 token src imint key auth) (hist3_51 s0 key fp bal) (hist4_51 s0 key fp bal x))
      [scopedReceipts16 token [] (oneRoot51 (transferOne2 token src imint key auth) (hist3_51 s0 key fp bal)
        (hist4_51 s0 key fp bal x))] := by
    have := transfer_in_class51 pool token system pda mint key src imint auth initial (hist3_51 s0 key fp bal) x
      systemId systemDifferent notPool canonical init width ord3 nn3 srcNe srcNotNN3 srcNotFrozen3 hx3
    simpa only [hist4_51, newImgT_eq51 _ _ nn3.2.1] using this
  have thread : Transactions13 (histTxs51 pool token src imint auth mint key fp bal x s0) s0
      (hist4_51 s0 key fp bal x) := by
    simp [histTxs51, Transactions13, Transaction21.after, oneTx51, failedDeposit51, hist2_51]
  refine ⟨thread, ?_, ⟨amt0, ?_, ?_, ?_, amt4⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact sequence_solvency51 pool token key mint pda initial _ _ s0 _ init atKey thread
      (List.Forall₂.cons c1 (List.Forall₂.cons c2 (List.Forall₂.cons c3 (List.Forall₂.cons c4 List.Forall₂.nil))))
  · rw [amt1, amt0]
  · rw [amt2, amt0]
  · rw [amt3, amt0]
  · rw [atKey]
    have := initial_state_one51 token mint pda initial init
    simpa [stateByte11, List.head?_drop] using this
  · rw [h1key]; exact withState_stateByte51 _ _ hb0
  · rw [h2key, h1key]; exact withState_stateByte51 _ _ hb0
  · rw [h3key]; exact withState_stateByte51 _ _ fz2.2.1
  · rw [h4key]
    unfold newImg45
    rw [replace_state45, h3key]
    exact withState_stateByte51 _ _ fz2.2.1
  · simp [sequenceSum17, histObs51, scopedReceipts16, oneRoot51, deposits16, toggle_prog51, transfer_prog51,
      contrib_freeze51, contrib_thaw51, contrib_transfer_in51 pool token key src imint auth srcNe]
  · simp [sequenceSum17, histObs51, scopedReceipts16, oneRoot51, debits16, toggle_prog51, transfer_prog51,
      contrib_freeze51, contrib_thaw51, contrib_transfer_in51 pool token key src imint auth srcNe]

#print axioms ord_stateIn51
#print axioms ord_fee51
#print axioms refused_while_frozen51
#print axioms history_freeze_thaw51
end AspisRefine.BorrowFix51
end
