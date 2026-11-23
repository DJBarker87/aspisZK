import AspisPrefundedHelper39
import AspisRolloverCopyRow33

/-! Round 39, finding for the rollover deposit with a System-created next page whose address
already holds lamports before the deposit. The statement is the rollover counterpart of
`AspisPrefundedGenesis39.lean`: `HelperLink31` quantifies over every decomposition of the entry
body whose System prefix satisfies `PrefixShape26`; with two or three leading System calls the
first call alone is such a decomposition.

* `helperLink_prefix_false31`: no root with two leading System calls satisfies `HelperLink31`
  while a helper list `is` exists.
* `rollover_prefunded_unsat33`: no execution satisfies `Antecedent33` together with the builder
  projection `systemMetas33` when the next page holds a nonzero number of lamports at the entry
  state. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix31
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17 AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem helperLink_prefix_false31 (pool system : solana_pubkey.Pubkey)
    (a : Nat → solana_account_info.AccountInfo) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (b w2 : PhysicalAccountState)
    (s1 s2 : Execution21) (ss : List Execution21) (tok rest : Execution21)
    (hroot : root = .call entryIx (Entry26 (layout26 .rollover) a) [] b w2 true
      (Body26 (s1 :: s2 :: ss) tok rest))
    (hshape : PrefixShape26 system (a 9) (a 3) (SystemInfos26 (layout26 .rollover) a)
      .CreateOrAllocateSystemOwned (s1 :: s2 :: ss))
    (is : List solana_instruction.Instruction)
    (hi : HelperInstrs31 (a 9) (a 3) (a 10) 8256#usize pool is) :
    ¬ HelperLink31 pool system a root := by
  intro link
  have h1 := link entryIx b w2 (s1 :: s2 :: ss) tok rest hroot hshape is hi
  have hroot' : root = .call entryIx (Entry26 (layout26 .rollover) a) [] b w2 true
      (Body26 [s1] s2 (Body26 ss tok rest)) := by
    rw [hroot]; rfl
  have hshape' : PrefixShape26 system (a 9) (a 3) (SystemInfos26 (layout26 .rollover) a)
      .CreateOrAllocateSystemOwned [s1] := by
    refine ⟨Or.inl rfl,?_⟩
    intro p hp
    have hp' : p = s1 := by simpa using hp
    subst hp'
    exact hshape.2 p (by simp)
  have h2 := link entryIx b w2 [s1] s2 (Body26 ss tok rest) hroot' hshape' is hi
  have len := congrArg List.length (h1.trans h2.symm)
  simp at len

theorem rollover_prefunded_unsat33
    (row : AspisContracts.SdkInstructionBuilders.systemMetas33)
    {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
    {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
    {entryIx : solana_instruction.Instruction} {depth top : Usize}
    (h : Antecedent33 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top)
    (prefunded : (root.pre (a 3).key).copied_lamports ≠ 0#u64) : False := by
  have h30 := antecedent30_of33' row h
  obtain ⟨h26,different,pageOwned,link,copyRow⟩ := h
  rcases h26 with ⟨fixed,dataEq,programs,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨inputs,next,bump,plan,prefixBytes,laneLen,copy,s,runtime1,loaded,selected,planned,prefixOk,laneRead,
    laneFit,pageFit,hs,created,laneWrite,pageWrite⟩ := stages30 pool token system a data rent runtime runtimeOut
      cells lamports root entryIx depth top h30
  obtain ⟨is,rt,ixl,hinstrs,-,-⟩ := helper_shape31 solana clones runtime runtime1 (a 9) (a 3) (a 10) 8256#usize
    pool _ copy created
  have member := entry_index30 a 3 (by decide)
  have nonzero : ∀ (rentVal : solana_rent.Rent) (req accl : U64),
      processor.fresh_account_creation_amounts_v1 (a 9) (a 9).owner (a 3) (a 10) 8256#usize rentVal =
        .ok (.Ok (req,accl)) → accl ≠ 0#u64 := by
    intro rentVal req accl hamt e
    have hl := amounts_lamports39 hamt
    have e1 := (metadata _ _ member).2.2 accl hl
    have e2 := entryLamports _ _ member
    exact prefunded (by rw [← e2,← e1]; exact e)
  have len2 := helperInstrs_len39 hinstrs nonzero
  obtain ⟨inputs',next',bump',plan',prefixBytes',laneLen',copy',b,b',c,w1,w2,sys,tokenBody,signers,ix,q,source,-,-,-,-,-,
    ixProgram,shapeSys,chain,shape,-⟩ := shape30 h30
  have hmap := link ix b w2 sys _ _ shape shapeSys is hinstrs
  have lenEq := congrArg List.length hmap
  simp only [List.length_map] at lenEq
  rcases sys with _ | ⟨s1,_ | ⟨s2,ss⟩⟩
  · simp only [List.length_cons,List.length_nil] at lenEq; omega
  · simp only [List.length_cons,List.length_nil] at lenEq; omega
  · exact helperLink_prefix_false31 pool system a root ix b w2 s1 s2 ss _ _ shape shapeSys is hinstrs link

#print axioms helperLink_prefix_false31
#print axioms rollover_prefunded_unsat33
end AspisRefine.BorrowFix31
end
