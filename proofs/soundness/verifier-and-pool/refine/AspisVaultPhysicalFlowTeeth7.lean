import AspisVaultPhysicalTeeth7

noncomputable section
namespace AspisRefine.BorrowFix7Teeth
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix5
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix7 AspisRefine.BorrowFix7Proof
attribute [local instance] Classical.propDecidable

/-- Instruction-defined flow, not a balance residual. -/
theorem transfer_contribution7 (pool token key src mint dst authority : solana_pubkey.Pubkey)
    (anc : List solana_pubkey.Pubkey) :
    contribution4 pool token key (transferOne2 token src mint dst authority,anc) =
      if src = dst then (0,0,0) else if pool ∈ anc then
        (if dst = key then 1 else 0,if src = key then 1 else 0,0)
      else (0,0,if dst = key then 1 else 0) := by
  unfold contribution4 decodedFlow4
  have decode : instructionOp3 (transferOne2 token src mint dst authority,anc) =
      some (.transfer src dst 1) := transfer_one_decodes2 token src mint dst authority
  rw [decode]
  simp [transferOne2]

theorem single_premises7 (dropped : Clause7) (pool token key : solana_pubkey.Pubkey)
    (root : Execution21) (rs : List (List Receipt1))
    (width : (root.pre key).copied_data.deref.val.length = 165)
    (rules : rootExcept7 dropped pool token key root)
    (receipts : retain7 dropped .receipts (rs = [scopedReceipts16 token [] root]))
    (success : retain7 dropped .allSuccess (AllCallsSucceeded root)) :
    premisesExcept7 dropped pool token key (root.pre key) [committed6 root] [rs] root.pre root.post := by
  refine ⟨Or.inr width,Or.inr rfl,Or.inr ⟨rfl,rfl⟩,Or.inr (.cons ?_ .nil)⟩
  refine ⟨Or.inr rfl,?_,Or.inr (by simp [committed6]),?_⟩
  · refine ⟨Or.inr rfl,Or.inr (.cons _ _ _ _ rfl (.nil _)),?_,?_⟩
    · simpa only [committed6,List.map_cons,List.map_nil] using receipts
    · intro r hr; simp only [committed6,List.mem_singleton] at hr; subst r; exact rules
  · rcases success with same | hs
    · exact Or.inl same
    · right; intro _ e he; simp only [committed6,List.mem_singleton] at he; subst e; exact hs

theorem numeric_bad7 (pool token key : solana_pubkey.Pubkey) (obs : Observations1)
    (b a : PhysicalAccountState) (n m d w : Nat)
    (hb : vaultAmount1 (b key) = some n) (ha : vaultAmount1 (a key) = some m)
    (hd : sequenceSum17 (deposits16 pool token key) obs = d)
    (hw : sequenceSum17 (debits16 pool token key) obs = w)
    (bad : m + w < n + d) : ¬ SolvencyConclusion4 pool token key obs b a := by
  rintro ⟨x,y,hx,hy,ineq⟩
  have xx := Option.some.inj (hx.symm.trans hb)
  have yy := Option.some.inj (hy.symm.trans ha)
  omega

/-- Full withdrawal-root shape except its Token amount effect. -/
theorem withdrawal_except_effect7 (pool token key mint dst authority : solana_pubkey.Pubkey)
    (pt : pool ≠ token) (b a : PhysicalAccountState)
    (outer inner : Slice solana_account_info.AccountInfo) :
    rootExcept7 .effects pool token key
      (wrap7 outer pool b a (transfer7 inner token key mint dst authority b a)) := by
  have decoded (anc : List solana_pubkey.Pubkey) :
      instructionOp3 (transferOne2 token key mint dst authority,anc) = some (.transfer key dst 1) :=
    transfer_one_decodes2 token key mint dst authority
  refine ⟨Or.inr rfl,Or.inr ?_,Or.inr ?_,Or.inr ?_,Or.inl rfl,Or.inr ?_⟩
  · simp [Endpoints4,wrap7,call7,transfer7,plainIx6,transferOne2,pt,Execution21.pre,Execution21.post]
  · simp [Frames4,wrap7,call7,transfer7,plainIx6,transferOne2,pt]
  · simp [Nested4,wrap7,call7,transfer7,plainIx6,transferOne2,pt,Ne.symm pt]
  · simp only [Scope4,wrap7,call7,plainIx6,transfer7]
    refine ⟨fun h => False.elim (pt h),fun _ _ _ => ⟨?_,fun _ h _ => False.elim (h rfl)⟩⟩
    intro _ _ op dec
    have same := Option.some.inj ((decoded _).symm.trans dec)
    subst op
    exact ⟨fun _ => Or.inl ⟨key,dst,1,rfl⟩,fun h => False.elim (h (by simp))⟩

/-- A withdrawal debits TWO physical units while encoding/accounting for ONE.
Every expanded clause except TokenEffects4 holds. -/
theorem tooth_excess_withdrawal7 (pool token key mint dst authority : solana_pubkey.Pubkey)
    (pt : pool ≠ token) (kd : key ≠ dst)
    (outer inner : Slice solana_account_info.AccountInfo) : Tooth7 .effects pool token key := by
  have prog : (transferOne2 token key mint dst authority).program_id = token := rfl
  let b := state5 token 2#u8
  let a := state5 token 0#u8
  let root := wrap7 outer pool b a (transfer7 inner token key mint dst authority b a)
  let rs := [scopedReceipts16 token [] root]
  refine ⟨root.pre key,[committed6 root],[rs],root.pre,root.post,?_,?_⟩
  · exact single_premises7 .effects pool token key root rs (token_byte_amount3 _ _ _).1.2.1
      (withdrawal_except_effect7 pool token key mint dst authority pt b a outer inner) (Or.inr rfl)
      (Or.inr ⟨rfl,rfl,True.intro⟩)
  · apply numeric_bad7 pool token key [rs] root.pre root.post 2 0 0 1
    · exact amount5 token 2#u8
    · exact amount5 token 0#u8
    · simp [rs,root,wrap7,call7,transfer7,plainIx6,scopedReceipts16,pt,
        sequenceSum17,deposits16,transfer_contribution7,kd,Ne.symm kd,prog]
    · simp [rs,root,wrap7,call7,transfer7,plainIx6,scopedReceipts16,pt,
        sequenceSum17,debits16,transfer_contribution7,kd,Ne.symm kd,prog]
    · omega

/-- A foreign transaction's Token instruction debits the vault. Only Scope4
is absent: the raw Token effect still subtracts the exact encoded amount. -/
theorem tooth_foreign_debit7 (pool token foreign key mint dst authority : solana_pubkey.Pubkey)
    (pt : pool ≠ token) (fp : foreign ≠ pool) (ft : foreign ≠ token) (kd : key ≠ dst)
    (outer inner : Slice solana_account_info.AccountInfo) : Tooth7 .scope pool token key := by
  have prog : (transferOne2 token key mint dst authority).program_id = token := rfl
  let b := state5 token 1#u8
  let a := state5 token 0#u8
  let root := wrap7 outer foreign b a (transfer7 inner token key mint dst authority b a)
  let rs := [scopedReceipts16 token [] root]
  have effect : RawEffect3 (.transfer key dst 1) key (b key) (a key) := by
    apply byte_transfer6 _ _ _ _ kd
    · simp [movement3,kd,Ne.symm kd]
    · simp [movement3,kd,Ne.symm kd]
  have rules : rootExcept7 .scope pool token key root := by
    refine ⟨Or.inr rfl,Or.inr ?_,Or.inr ?_,Or.inr ?_,Or.inr ?_,Or.inl rfl⟩
    · simp [root,Endpoints4,wrap7,call7,transfer7,plainIx6,transferOne2,ft,fp,Execution21.pre,Execution21.post]
    · simp [root,Frames4,wrap7,call7,transfer7,plainIx6,transferOne2,ft,fp]
    · simp [root,Nested4,wrap7,call7,transfer7,plainIx6,transferOne2,ft,fp,pt,Ne.symm pt]
    · simp only [root,TokenEffects4,wrap7,call7,plainIx6,transfer7]
      refine ⟨fun h => False.elim (ft h),fun _ _ _ => ⟨?_,fun _ h _ => False.elim (h rfl)⟩⟩
      intro _ _
      exact ⟨(token_byte_amount3 _ _ _).1,(token_byte_amount3 _ _ _).1.2.1,
        _,transfer_one_decodes2 token key mint dst authority,effect⟩
  refine ⟨root.pre key,[committed6 root],[rs],root.pre,root.post,?_,?_⟩
  · exact single_premises7 .scope pool token key root rs (token_byte_amount3 _ _ _).1.2.1
      rules (Or.inr rfl) (Or.inr ⟨rfl,rfl,True.intro⟩)
  · apply numeric_bad7 pool token key [rs] root.pre root.post 1 0 0 0
    · exact amount5 token 1#u8
    · exact amount5 token 0#u8
    · simp [rs,root,wrap7,call7,transfer7,plainIx6,scopedReceipts16,ft,
        sequenceSum17,deposits16,transfer_contribution7,kd,Ne.symm kd,fp,Ne.symm fp,prog]
    · simp [rs,root,wrap7,call7,transfer7,plainIx6,scopedReceipts16,ft,
        sequenceSum17,debits16,transfer_contribution7,kd,Ne.symm kd,fp,Ne.symm fp,prog]
    · omega

#print axioms tooth_excess_withdrawal7
#print axioms tooth_foreign_debit7
end AspisRefine.BorrowFix7Teeth
end
