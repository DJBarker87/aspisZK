import AspisPrefundedHelper39
import AspisGenesisSysLink38

/-! Round 39, finding for the genesis deposit with a System-created page whose address
already holds lamports before the deposit (the transfer + allocate + assign branch and the
allocate + assign branch of `create_or_allocate_pda_copy_v1`).

`HelperLink38` quantifies over every decomposition `Body26 sys tok rest` of the entry body whose
prefix `sys` satisfies `PrefixShape26`. When the helper builds two or three System
instructions, the entry body has two or three leading System calls, and the proper prefix
consisting of the first call alone (with the second call in the place of `tok`) is also such a
decomposition. `HelperLink38` then forces one list to have both lengths.

* `helperLink_prefix_false38`: no root with two leading System calls satisfies `HelperLink38`
  while a helper list `is` exists.
* `genesis_prefunded_unsat38`: no execution satisfies `Antecedent38` together with the
  builder projection `systemMetas33` when the page holds a nonzero number of lamports at the
  entry state, whatever the physical states, the cells and the observation lists are. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix38
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17 AspisRefine.BorrowFix29
open AspisRefine.BorrowFix30 AspisRefine.BorrowFix31
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem helperLink_prefix_false38 (pool system : solana_pubkey.Pubkey)
    (a : Nat → solana_account_info.AccountInfo) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (b w2 : PhysicalAccountState)
    (s1 s2 : Execution21) (ss : List Execution21) (tok rest : Execution21)
    (hroot : root = .call entryIx (Entry26 (layout26 .genesis) a) [] b w2 true
      (Body26 (s1 :: s2 :: ss) tok rest))
    (hshape : PrefixShape26 system (a 8) (a 2) (SystemInfos26 (layout26 .genesis) a)
      .CreateOrAllocateSystemOwned (s1 :: s2 :: ss))
    (is : List solana_instruction.Instruction)
    (hi : HelperInstrs31 (a 8) (a 2) (a 9) 8256#usize pool is) :
    ¬ HelperLink38 pool system a root := by
  intro link
  have h1 := link entryIx b w2 (s1 :: s2 :: ss) tok rest hroot hshape is hi
  have hroot' : root = .call entryIx (Entry26 (layout26 .genesis) a) [] b w2 true
      (Body26 [s1] s2 (Body26 ss tok rest)) := by
    rw [hroot]; rfl
  have hshape' : PrefixShape26 system (a 8) (a 2) (SystemInfos26 (layout26 .genesis) a)
      .CreateOrAllocateSystemOwned [s1] := by
    refine ⟨Or.inl rfl,?_⟩
    intro p hp
    have hp' : p = s1 := by simpa using hp
    subst hp'
    exact hshape.2 p (by simp)
  have h2 := link entryIx b w2 [s1] s2 (Body26 ss tok rest) hroot' hshape' is hi
  have len := congrArg List.length (h1.trans h2.symm)
  simp at len

theorem genesis_prefunded_unsat38
    (row : AspisContracts.SdkInstructionBuilders.systemMetas33)
    {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
    {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
    {entryIx : solana_instruction.Instruction} {depth top : Usize}
    (h : Antecedent38 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top)
    (prefunded : (root.pre (a 2).key).copied_lamports ≠ 0#u64) : False := by
  have hB := antecedentB38_of38 row h
  obtain ⟨h26,different,pageOwned,link,copyRow⟩ := h
  rcases h26 with ⟨fixed,dataEq,programs,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨inputs,bump,plan,prefixBytes,laneLen,copy,s,runtime1,loaded,selected,planned,prefixOk,laneRead,
    laneFit,pageFit,hs,created,laneWrite,pageWrite⟩ := stages38 pool token system a data rent runtime runtimeOut
      cells lamports root entryIx depth top hB
  obtain ⟨is,rt,ixl,hinstrs,-,-⟩ := helper_shape31 solana clones runtime runtime1 (a 8) (a 2) (a 9) 8256#usize
    pool _ copy created
  have member := entry_index29 a 2 (by decide)
  have nonzero : ∀ (rentVal : solana_rent.Rent) (req accl : U64),
      processor.fresh_account_creation_amounts_v1 (a 8) (a 8).owner (a 2) (a 9) 8256#usize rentVal =
        .ok (.Ok (req,accl)) → accl ≠ 0#u64 := by
    intro rentVal req accl hamt e
    have hl := amounts_lamports39 hamt
    have e1 := (metadata _ _ member).2.2 accl hl
    have e2 := entryLamports _ _ member
    exact prefunded (by rw [← e2,← e1]; exact e)
  have len2 := helperInstrs_len39 hinstrs nonzero
  obtain ⟨inputs',bump',plan',prefixBytes',laneLen',copy',b,b',c,w1,w2,sys,tokenBody,signers,ix,q,source,-,-,-,-,-,
    ixProgram,shapeSys,chain,shape,-⟩ := shape38 hB
  have hmap := link ix b w2 sys _ _ shape shapeSys is hinstrs
  have lenEq := congrArg List.length hmap
  simp only [List.length_map] at lenEq
  rcases sys with _ | ⟨s1,_ | ⟨s2,ss⟩⟩
  · simp only [List.length_cons,List.length_nil] at lenEq; omega
  · simp only [List.length_cons,List.length_nil] at lenEq; omega
  · exact helperLink_prefix_false38 pool system a root ix b w2 s1 s2 ss _ _ shape shapeSys is hinstrs link

#print axioms helperLink_prefix_false38
#print axioms genesis_prefunded_unsat38
end AspisRefine.BorrowFix38
end
