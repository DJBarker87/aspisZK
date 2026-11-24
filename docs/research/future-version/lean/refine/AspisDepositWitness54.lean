import AspisDepositRelativeWitness23
import AspisDepositWhole54
import AspisDepositPost54

/-! Round 54, part 1e. The ExistingSamePage deposit witness with its lane, page and root images as definite values, the page's first retained
root a parameter `z`, and its post-state computed from its pre-state.

`relative_whole_and_consistent54` is `relative_whole_and_consistent23` (AspisDepositRelativeWitness23.lean:25) with
* two new parameters `z` and `zc : CanonicalWords11 z`: the first retained root of the page the deposit appends to (round 23: `ZeroDigest11`);
  with `z = ZeroDigest11` the page is round 23's;
* the existentially returned images identified: `pageImage = PageImage13 (bytes 1) (digestEncoderBytes z) (digestEncoderBytes
  inputs.lane.tree.root)`, `rootBytes = digestEncoderBytes inputs.append.root`, and, by `LoadFacts54`, `laneImage = laneBytes3 .. inputs.lane.tree` (the
  validated tree of index 1), `inputs.next_lane_image = laneBytes3 .. next` for the appended tree `next` of index 2, `inputs.append.root = next.root`,
  the lane's id as the emitted lane of the note commitment (`pool_v1_note_commitment ZeroDigest11 1 1 ZeroDigest11`);
* the background world `rest` bound after the images (`∃ images, .. ∧ ∀ rest, ..`): the images do not depend on it;
* one more conjunct under the existing observation hypotheses, `PostImages54`: the world after the deposit (`FinalAfter10`, the post state of `root`) at
  the eight entry keys and at every other key, with the lane's data the written image `inputs.next_lane_image` and the page's data
  `PageImage52 (bytes 1) (digestEncoderBytes z) (digestEncoderBytes inputs.lane.tree.root) rootBytes` (three retained roots `z`, the lane's previous root, the new
  root; `filled = 3`), by `page_splices54`.
Everything else is round 23's statement and proof (the round 14 consistency check, round 17m's antecedent and frame), unchanged. It identifies the
deposit's images; it does not identify them with the withdrawal's pre-state. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix54
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.BorrowFix14 AspisRefine.BorrowFix15 AspisRefine.BorrowFix18m AspisRefine.BorrowFix23
open AspisRefine.PoolHash52

theorem relative_whole_and_consistent54 (z : Digest12) (zc : CanonicalWords11 z)
    (pool token loader vaultAuthority : solana_pubkey.Pubkey) (raw : Fin 8 → solana_account_info.AccountInfo)
    (deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (g : Fin 8 → Guard14) (r : Fin 8 → Release14)
    (back : Fin 8 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (adoptedBytes : PubkeyBytesTotality14)
    (programsDifferent : pool ≠ token) (unique : Function.Injective (fun i => (raw i).key))
    (tokenKey : (raw 7).key = token) (nonzeroKeys : NonzeroKeyDomain14 token raw)
    (separation : AspisContracts.EntryAccountSeparation.poolAccountsAt23
      (Accounts13 pool token loader raw) g)
    (nonzeroBindings : ∀ bytes ∈ [deployment,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12) :
    let a := Accounts13 pool token loader raw
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize)
      (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.DepositInputsV1) (rootBytes : Array U8 32#usize) (pageImage : Array U8 8256#usize),
    inputs.master = MasterValue12 (bytes 0) (bytes 3) (bytes 2) deployment registry authority binding (1#u32) masterBump ∧
    inputs.lane.master = bytes 0 ∧ inputs.lane.bump = laneBump ∧ LoadFacts54 masterImage laneImage inputs ∧
    pageImage = PageImage13 (bytes 1) (digestEncoderBytes z) (digestEncoderBytes inputs.lane.tree.root) ∧
    rootBytes = digestEncoderBytes inputs.append.root ∧
    ∀ (rest : PhysicalAccountState),
    let images := EntryImages14 token base bytes masterImage laneImage pageImage
    let cells := Cells14 a images
    let root := WitnessRoot10 pool token a cells lamports base rest (Head14 (bytes 3) (bytes 4))
      (Head14 (bytes 3) (bytes 5)) inputs.next_lane_image rootBytes
    ObsConsistent13 pool token loader vaultAuthority zero a bytes images g r lamports back inputs rootBytes
      (SourceCopy10 token a cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token a cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump vaultBump authorityBump ∧
    (∀ i, cells (a i).data = images i) ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token vaultAuthority zero a i) = .ok (bytes i)) ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
     AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
     Obs14 pool token loader vaultAuthority a (bytes 0) (bytes 1) (bytes 3) (bytes 2) (bytes 4) (bytes 5)
       pageBump vaultBump authorityBump masterImage laneImage pageImage rootBytes inputs cells lamports base g r back →
     HandlerSuccess10 pool a rent runtime runtime ∧ HypothesesExceptHandler10 pool token a cells lamports root ∧
     Antecedent16 pool token a OneData10 rent runtime runtime cells lamports root
       (EntryInstruction10 pool a) 1#usize 1#usize 1 ∧ TokenFrame17m root ∧
     WritePhysicalAdmission16 pool a OneData10 root ∧
     PostImages54 pool token a cells lamports base rest (Head14 (bytes 3) (bytes 4)) (Head14 (bytes 3) (bytes 5))
       inputs.next_lane_image
       (PageImage52 (bytes 1) (digestEncoderBytes z) (digestEncoderBytes inputs.lane.tree.root) rootBytes) rootBytes) := by
  have keys : Function.Injective (fun i => (Accounts13 pool token loader raw i).key) := unique
  have refGuardsDistinct := refGuardsDistinct14 (Accounts13 pool token loader raw) g separation keys
  have handlesA' := dataHandlesDistinct14 (Accounts13 pool token loader raw) g separation keys
  dsimp only
  let a := Accounts13 pool token loader raw
  have uniqueA : Function.Injective (fun i => (a i).key) := unique
  have handlesA : Function.Injective (fun i => (a i).data) := handlesA'
  obtain ⟨zero,bytes,zeroCtor,zeroBytes,returned,checked⟩ :=
    obs_consistent13 pool token loader vaultAuthority a fixed adoptedBytes
  have nzkey := nonzeroKeys zero zeroCtor
  have nz : ∀ i : Fin 7, KeyRoles14 token vaultAuthority zero a i ≠ zero →
      (bytes i).val ≠ List.replicate 32 (0#u8) := by
    intro i different equal
    have arrayEqual : bytes i = Array.repeat 32#usize (0#u8) := by
      apply Aeneas.Std.Array.ext
      simpa [Array.repeat] using equal
    have ctor := fixed.2.1.1 _ _ (returned i)
    rw [arrayEqual] at ctor
    exact different (Result.ok_injective (ctor.symm.trans zeroCtor))
  have nzM := nz 0 (by simpa [KeyRoles14,a,Accounts13] using nzkey.1)
  have nzT := nz 2 (by simpa [KeyRoles14] using nzkey.2.2)
  have nzMint := nz 3 (by simpa [KeyRoles14,a,Accounts13] using nzkey.2.1)
  have nonzero : ∀ b ∈ [bytes 0,bytes 3,bytes 2,deployment,registry,authority,binding],
      b.val ≠ List.replicate 32 (0#u8) := by
    intro b member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | h | h | h | h
    · exact nzM
    · exact nzMint
    · exact nzT
    all_goals subst b; exact nonzeroBindings _ (by simp)
  obtain ⟨masterImage,laneImage,inputs,rootBytes,pageImage,masterValue,laneMaster,laneBumpEq,facts,pageEq,rootEq,whole⟩ :=
    whole_relative54 z zc pool token loader vaultAuthority raw (bytes 0) (bytes 1) (bytes 3) (bytes 2)
      deployment registry authority binding (bytes 4) (bytes 5) masterBump laneBump pageBump vaultBump authorityBump
      base rent runtime fixed programsDifferent unique tokenKey nonzero chunks
      AspisRefine.BorrowFix15.closed_targets15
  let images := EntryImages14 token base bytes masterImage laneImage pageImage
  let cells := Cells14 a images
  have atCells := cells_at14 a images handlesA
  refine ⟨zero,bytes,masterImage,laneImage,inputs,rootBytes,pageImage,masterValue,laneMaster,laneBumpEq,facts,pageEq,rootEq,?_⟩
  intro rest
  refine ⟨checked images g r lamports back inputs rootBytes _ _ pageBump vaultBump authorityBump uniqueA refGuardsDistinct handlesA,
    atCells,returned,?_⟩
  intro carried cloneRow obs
  have result := whole rest cells lamports g r back carried cloneRow obs
  obtain ⟨handler,hyp,chosenAll⟩ := result.2.2.2.2.2
  have antecedent := witness_antecedent16 pool token _ _ _ _ rent runtime runtime handler hyp
  obtain ⟨i,hdr,p,app,source,built⟩ := transferChecked16 antecedent
  have chosen := chosen_sites10 pool token a inputs.next_lane_image rootBytes i hdr p app source
  have built' := built
  have chosenIx := congrArg Prod.fst chosen
  dsimp only [Prod.fst] at chosenIx
  rw [← chosenIx] at built'
  have frame := witness_token_frame17m pool token a cells lamports base rest (Head14 (bytes 3) (bytes 4))
    (Head14 (bytes 3) (bytes 5)) inputs.next_lane_image rootBytes p.amount p.decimals built'
  have laneCells : cells (a 1).data = Array.to_slice laneImage := by
    have := atCells 1
    simpa [images,EntryImages14] using this
  have pageCells : cells (a 2).data = Array.to_slice pageImage := by
    have := atCells 2
    simpa [images,EntryImages14] using this
  have post := post_images54 pool token a uniqueA cells lamports base rest (Head14 (bytes 3) (bytes 4))
    (Head14 (bytes 3) (bytes 5)) laneImage inputs.next_lane_image pageImage
    (PageImage52 (bytes 1) (digestEncoderBytes z) (digestEncoderBytes inputs.lane.tree.root) rootBytes) rootBytes
    laneCells pageCells (by rw [chosenAll]) (by
      rw [pageEq]
      exact (page_splices54 (bytes 1) (digestEncoderBytes z) (digestEncoderBytes inputs.lane.tree.root) rootBytes).symm)
  exact ⟨handler,hyp,antecedent,frame,write_physical_admission17m antecedent frame,post⟩

#print axioms relative_whole_and_consistent54
end AspisRefine.BorrowFix54
end
