import AspisRolloverClauses30
import AspisDepositScope16

/-! Round 30. The structural physical clauses of the conclusion of
`Statement26 .rollover` for the System-created next page: RootSuccess,
Endpoints4, Nested4, TokenEffects4, Scope4. The System children are handled by
candidate row S (not adopted) and `system ≠ pool`, `system ≠ token`. The vault
key is unchanged across the System calls because the metas of those calls are
the payer and the new page (`SysMetas30`) and the vault is neither. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix30
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17
attribute [local instance] Classical.propDecidable

theorem foldr_post30 : ∀ (xs : List Execution21) (r : Execution21),
    (xs.foldr Execution21.seq r).post = r.post
  | [], r => rfl
  | p :: ps, r => by
    simp only [List.foldr_cons,Execution21.post]
    exact foldr_post30 ps r

/-- A key outside the instruction's metas has equal pre and post values across
a body of framed atoms. -/
theorem atoms_pre_post30 (ix : solana_instruction.Instruction) (key : solana_pubkey.Pubkey)
    (unpassed : ∀ m ∈ ix.accounts.val, m.pubkey ≠ key) :
    ∀ body : Execution21, AtomsFrame26 ix body → body.post key = body.pre key
  | .atom b a, h => h key unpassed
  | .seq x y, h => by
    have hx := atoms_pre_post30 ix key unpassed x h.1
    have hy := atoms_pre_post30 ix key unpassed y h.2.1
    simp only [Execution21.post,Execution21.pre]
    rw [hy,← h.2.2,hx]
  | .call .., h => h.elim

/-- The vault key keeps its entry value across the System calls. -/
theorem chain_frame30 (system : solana_pubkey.Pubkey) (key : solana_pubkey.Pubkey) :
    ∀ (sys : List Execution21) (s t : PhysicalAccountState),
      Chain26 s t sys →
      (∀ p ∈ sys, ∃ (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
        (infos : Slice solana_account_info.AccountInfo) (b c : PhysicalAccountState) (body : Execution21),
        p = Execution21.call ix infos signers b c true body ∧ body.pre = b ∧ body.post = c ∧ AtomsFrame26 ix body ∧
        ∀ m ∈ ix.accounts.val, m.pubkey ≠ key) →
      t key = s key
  | [], s, t, chain, _ => by rw [chain]
  | p :: ps, s, t, chain, info => by
    obtain ⟨hpre,hchain⟩ := chain
    obtain ⟨ix,signers,infos,b,c,body,rfl,bpre,bpost,frame,unpassed⟩ := info _ (List.mem_cons_self ..)
    have rest := chain_frame30 system key ps _ t hchain (fun q hq => info q (List.mem_cons_of_mem _ hq))
    have step := atoms_pre_post30 ix key unpassed body frame
    simp only [Execution21.pre,Execution21.post,if_true,ite_true] at hpre rest ⊢
    rw [rest,← bpost,step,bpre,hpre]

variable {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize}

/-- Everything the physical clauses use of the System children, packaged once. -/
theorem sys_package30
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (rowS : SystemBodies26 system root)
    (h : Antecedent30 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (next : U64) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Array U8 96#usize) (laneLen : Usize) (copy : account_write.AccountCopyV1)
      (b b' c w1 w2 : PhysicalAccountState) (sys : List Execution21) (tokenBody : Execution21)
      (signers : List solana_pubkey.Pubkey) (ix : solana_instruction.Instruction) (q : Execution21),
      SourceSites26 pool .rollover a data inputs .CreateOrAllocateSystemOwned bump plan (Array.to_slice prefixBytes) ∧
      pair_forest.account_data_len_v1 (a 1) = .ok (.Ok laneLen) ∧
      ((0#usize).val ≤ (768#usize).val ∧
        (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length ∧
        (768#usize).val ≤ laneLen.val) ∧
      ((0#usize).val ≤ (96#usize).val ∧
        (96#usize).val - (0#usize).val = (Array.to_slice prefixBytes).val.length ∧
        (96#usize).val ≤ (alloc.vec.Vec.len copy.copied_data).val) ∧
      account_write.write_account_data_v1 (a 1) 0#usize 768#usize
        (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 (a 3) 0#usize 96#usize
        (Array.to_slice prefixBytes) = .ok (.Ok ()) ∧
      ix.program_id = pool ∧ Chain26 b b' sys ∧
      root = .call ix (Entry26 (layout26 .rollover) a) [] b w2 true
        (Body26 sys (.call plan.instruction (Settle26 (layout26 .rollover) a) signers b' c true tokenBody)
          (.seq (.atom c w1) (.atom w1 w2))) ∧
      (let child := Execution21.call plan.instruction (Settle26 (layout26 .rollover) a) signers b' c true tokenBody
       let execute : Nat → SignedCopyTwoSemantics := fun _ ix infos _ first second =>
         account_write.invoke_copy_two_v1 ix infos first second
       AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt execute [child] 0
         plan.instruction (Settle26 (layout26 .rollover) a) EmptySeeds10 0#usize 2#usize child ∧
       AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0
         plan.instruction (Settle26 (layout26 .rollover) a) child) ∧
      WriteAt10 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) c w1 ∧
      WriteAt10 (a 3) 0#usize 96#usize (Array.to_slice prefixBytes) w1 w2 ∧
      q.post (a 3).key = copy ∧ b' = q.post ∧
      (∀ p ∈ sys, ∃ (ix' : solana_instruction.Instruction) (signers' : List solana_pubkey.Pubkey)
        (b0 c0 : PhysicalAccountState) (body0 : Execution21),
        p = Execution21.call ix' (SystemInfos26 (layout26 .rollover) a) signers' b0 c0 true body0 ∧
        ix'.program_id = system ∧ body0.pre = b0 ∧ body0.post = c0 ∧ AtomsFrame26 ix' body0 ∧
        ∀ m ∈ ix'.accounts.val, m.pubkey = (a 9).key ∨ m.pubkey = (a 3).key) := by
  obtain ⟨inputs,next,bump,plan,prefixBytes,laneLen,copy,b,b',c,w1,w2,sys,tokenBody,signers,ix,q,source,laneRead,
    laneFit,pageFit,laneWrite,pageWrite,ixProgram,shapeSys,chain,shape,rows,wl,wr,qlast,qpost,b'eq,metasBound⟩ :=
    shape30 h
  have rowBody : SysBodies26 system (Body26 sys (.call plan.instruction (Settle26 (layout26 .rollover) a) signers b'
      c true tokenBody) (.seq (.atom c w1) (.atom w1 w2))) := by
    have := rowS
    rw [shape] at this
    exact this
  obtain ⟨rowSys,-⟩ := sysBodies_foldr30 system sys _ rowBody
  have info := sys_info30 system (a 9) (a 3) _ sys shapeSys rowSys
  refine ⟨inputs,next,bump,plan,prefixBytes,laneLen,copy,b,b',c,w1,w2,sys,tokenBody,signers,ix,q,source,laneRead,
    laneFit,pageFit,laneWrite,pageWrite,ixProgram,chain,shape,rows,wl,wr,qpost,b'eq,?_⟩
  intro p member
  obtain ⟨ix',signers',b0,c0,body0,hp,program,bpre,bpost,frame⟩ := info p member
  exact ⟨ix',signers',b0,c0,body0,hp,program,bpre,bpost,frame,metasBound p member ix' _ _ _ _ _ _ hp⟩

end AspisRefine.BorrowFix30
end
