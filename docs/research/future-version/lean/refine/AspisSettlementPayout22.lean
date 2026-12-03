import AspisTransactionRealisation21
import AspisPoolWithdrawalDelta
import AspisPoolValueUnit
import contracts.SdkTypeModels_poolPubkeyBytes

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

/-- Immediate CPI occurrences, preserving order and multiplicity. A nested
call's children belong to that call, not to its parent instruction. -/
def directCalls22 : Execution21 → List Execution21
  | .atom _ _ => []
  | e@(.call _ _ _ _ _ _ _) => [e]
  | .seq a b => directCalls22 a ++ directCalls22 b

/-- Operational attribution at the emitted settlement call site. These are
source call equations, with no decoded withdrawal/amount/destination premise.
Instantiating this correspondence for a validator trace remains open. -/
def SourceSettlement22 (r : PaymentRun19)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (infos : Array solana_account_info.AccountInfo 5#usize)
    (seeds : Slice (Slice (Slice U8))) : Prop :=
  ∃ inputs layout marker feePlan created rt1 rt2 master tokens back v d,
    pair_forest.load_terminal_inputs_v1 r.program r.accounts r.data = .ok (.Ok inputs) ∧
    pair_forest.prepare_terminal_marker_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      r.program r.accounts inputs r.rent r.before =
        .ok (.Ok (layout,marker,some (.Spl p),feePlan,created),rt1) ∧
    Slice.index_usize r.accounts 0#usize = .ok master ∧
    pair_forest.settle_terminal_withdrawal_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      rt1 r.accounts master layout.token_start (some (.Spl p)) = .ok (.Ok (),rt2) ∧
    vault.exact_withdrawal_transfer_account_infos_v1 tokens = .ok (.Ok infos,back) ∧
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1
      rt1 p.instruction (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok (v,d),rt2)

/-- One committed settlement occurrence, indexed by root and immediate CPI.
The canonical-vault observation is supplied by the still-open custody instance.
Amount is the executed plan's transfer amount; destination is its key's bytes.
This is not a net transaction balance event. -/
def settlementPayout22
    (atom : PhysicalAccountState → PhysicalAccountState → Prop)
    (invoke : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      List solana_pubkey.Pubkey → PhysicalAccountState → PhysicalAccountState →
      Bool → Execution21 → Prop)
    (rollback : PhysicalAccountState → PhysicalAccountState → PhysicalAccountState →
      PhysicalAccountState → Prop)
    (run : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → PaymentRun19)
    (tx : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → Transaction21)
    (statementAt : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → AspisR1.LiteralTranscript.Public)
    (vaultAt : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → solana_pubkey.Pubkey)
    (rootIndex cpiIndex : Nat)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
    (x : AspisR1.LiteralTranscript.Public) (amount : Nat) (destination : Adapter.Address) : Prop :=
  TransactionRealisation21 atom invoke rollback (run H) (tx H) ∧
  (tx H).committed = true ∧ statementAt H = x ∧
  ∃ ix accounts signers b a body p infos seeds cpiSigners cb ca child,
    (tx H).instructions[rootIndex]? = some (.call ix accounts signers b a true body) ∧
    SourceCall21 (run H) (.call ix accounts signers b a true body) ∧
    (directCalls22 body)[cpiIndex]? =
      some (.call p.instruction (Array.to_slice infos) cpiSigners cb ca true child) ∧
    SourceSettlement22 (run H) p infos seeds ∧
    p.vault = vaultAt H ∧ p.amount.val = amount ∧
    solana_pubkey.Pubkey.to_bytes p.destination = .ok destination

 theorem settlement_payout_fields22
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (r : PaymentRun19) (p : vault.LegacyWithdrawalTransferPlanV1)
    (infos : Array solana_account_info.AccountInfo 5#usize)
    (seeds : Slice (Slice (Slice U8)))
    (attributed : SourceSettlement22 r p infos seeds)
    (amount : Nat) (destination : Adapter.Address)
    (ha : p.amount.val = amount)
    (hd : solana_pubkey.Pubkey.to_bytes p.destination = .ok destination) :
    ∃ inputs pub, ∃ vs ds : vault.LegacyTokenAccountV1,
      pair_forest.load_terminal_inputs_v1 r.program r.accounts r.data = .ok (.Ok inputs) ∧
      inputs.request.public = .Withdrawal pub ∧
      (∃ unit : U64, vault.value_unit_from_decimals p.decimals = .ok (.Ok unit) ∧
        pub.amount.val * unit.val = amount) ∧ pub.destination_token_account = destination ∧
      vs.amount.val + amount = p.vault_before.val ∧
      ds.amount.val = p.destination_before.val + amount ∧
      vs.mint = p.mint ∧ ds.mint = p.mint := by
  obtain ⟨inputs,layout,marker,feePlan,created,rt1,rt2,master,tokens,back,v,d,
    hl,hp,hm,hs,hi,hc⟩ := attributed
  obtain ⟨master',is_native,hm',_,hplan⟩ := prepare_terminal_plan _ r.program r.accounts inputs
    r.rent r.before rt1 layout marker (some (.Spl p)) feePlan created hp
  have he : master' = master := Result.ok_injective (hm'.symm.trans hm)
  subst master'
  have hnf := terminal_plan_not_native_of_spl _ _ _ _ _ _ _ _ _ _ hplan
  subst hnf
  obtain ⟨pub,unit,ht,hkey,hunit,hamount,hpos,hv,hdes⟩ := planned_payment_fields eqContract
    r.program r.accounts master inputs.master inputs.request layout.token_start inputs.hints r.rent p hplan
  -- Reuse the exact emitted settlement theorem, including its checked delta.
  obtain ⟨_,ts,is,bs,ss,vc,dc,hr,his,hcall,hdelta⟩ :=
    settle_withdrawal_calls _ rt1 rt2 r.accounts master layout.token_start p hs
  obtain ⟨vs,ds,hvs,hds,hvm,hdm,hva,hvb,hdb⟩ := exact_delta_values eqContract ts p _ _ hdelta
  obtain ⟨key,hnew,hbytes⟩ := keyBytes.2 pub.destination_token_account
  have hk : key = p.destination := Result.ok_injective (hnew.symm.trans hkey)
  subst key
  refine ⟨inputs,pub,vs,ds,hl,ht,⟨unit,hunit,by rw [← ha]; exact hamount.symm⟩,
    Result.ok_injective (hbytes.symm.trans hd),?_,?_,hvm,hdm⟩
  · rw [hvb, ← ha]; exact hv
  · rw [hdb, ← ha]; exact hdes


/-- Decoded fields for the indexed event itself; no payoutFields premise. -/
theorem settlement_event_payout_fields22
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (atom : PhysicalAccountState → PhysicalAccountState → Prop)
    (invoke : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      List solana_pubkey.Pubkey → PhysicalAccountState → PhysicalAccountState →
      Bool → Execution21 → Prop)
    (rollback : PhysicalAccountState → PhysicalAccountState → PhysicalAccountState →
      PhysicalAccountState → Prop)
    (run : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → PaymentRun19)
    (tx : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → Transaction21)
    (statementAt : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → AspisR1.LiteralTranscript.Public)
    (vaultAt : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → solana_pubkey.Pubkey)
    (rootIndex cpiIndex : Nat)
    (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State)
    (x : AspisR1.LiteralTranscript.Public) (amount : Nat) (destination : Adapter.Address)
    (hp : settlementPayout22 atom invoke rollback run tx statementAt vaultAt
      rootIndex cpiIndex H x amount destination) :
    ∃ inputs pub, ∃ p : vault.LegacyWithdrawalTransferPlanV1, ∃ unit : U64,
      pair_forest.load_terminal_inputs_v1 (run H).program (run H).accounts (run H).data = .ok (.Ok inputs) ∧
      inputs.request.public = .Withdrawal pub ∧
      vault.value_unit_from_decimals p.decimals = .ok (.Ok unit) ∧
      pub.amount.val * unit.val = amount ∧ pub.destination_token_account = destination := by
  obtain ⟨_,_,_,ix,accounts,signers,b,a,body,p,infos,seeds,cpiSigners,cb,ca,child,
    hroot,hsource,hchild,hattributed,hvault,ha,hd⟩ := hp
  obtain ⟨inputs,pub,vs,ds,hl,ht,⟨unit,hunit,hamount⟩,hdestination,_⟩ :=
    settlement_payout_fields22 eqContract keyBytes (run H) p infos seeds
      hattributed amount destination ha hd
  exact ⟨inputs,pub,p,unit,hl,ht,hunit,hamount,hdestination⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @settlement_payout_fields22
#print axioms settlement_payout_fields22
#check @settlement_event_payout_fields22
#print axioms settlement_event_payout_fields22
end AspisRefine.Payment
end
