# Round 23 exact statements

Every new declaration and full statement, including its proof and source location, is reproduced below. The separation theorems are local contract consequences. The final theorem is a relative joint execution witness for the existing proved Statement17m; it preserves its predecessor’s conclusion exactly.

## EntryAccountSeparation_poolAccountsAt23.lean

Source: `docs/research/future-version/lean/refine/contracts/EntryAccountSeparation_poolAccountsAt23.lean`. SHA256 `773cd9e17f67dbb32d588a8c5ff0710deffd902bca08bd84b0fa0d36634e3cc6`. Receipt `BFIX23-contract-01`, exit 0.

- `docs/research/future-version/lean/refine/contracts/EntryAccountSeparation_poolAccountsAt23.lean:12`: `def _root_.AspisContracts.EntryAccountSeparation.poolAccountsAt23`

```lean
import AspisX2.Funs

/-! Owner decision 19 November item 13: distinct addresses handed to one
program invocation have separate data and borrow state. The supplied guard
family designates that invocation's per-account guards, before observations
are assumed. This predicate is instantiated once, on its eight entry infos;
it asserts nothing about repeated entries with the same address. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.EntryAccountSeparation.poolAccountsAt23
    (accounts : Fin 8 → solana_account_info.AccountInfo)
    (guards : Fin 8 → core.cell.Ref (Slice U8)) : Prop :=
  ∀ i j, (accounts i).key ≠ (accounts j).key →
    (accounts i).data ≠ (accounts j).data ∧ guards i ≠ guards j

end AspisX2
```

## AspisDepositRelativeWitness23.lean

Source: `docs/research/future-version/lean/refine/AspisDepositRelativeWitness23.lean`. SHA256 `1db69237da0c7ba7cee5470e8d9e30846ebe67e0736e08f7769e204fc281f003`. Receipt `BFIX23-relative-witness-01`, exit 0.

- `docs/research/future-version/lean/refine/AspisDepositRelativeWitness23.lean:24`: `theorem relative_whole_and_consistent23`

```lean
import AspisDepositRelativeWitness18
import AspisDepositAccountSeparation23

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix23
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.BorrowFix14 AspisRefine.BorrowFix15 AspisRefine.BorrowFix18m

/-- Consumer: Layer 2 through deposit_layer2_plug11 and its proved METAS
correction deposit_layer2_plug17m. Same Statement17m joint witness, with the
former no-alias domains derived from adopted item 13 for this invocation.
PubkeyBytesTotality14 is cited unchanged as adopted item 12. All computation
premises and write admission are discharged; the independent observation
check still precedes the conditional carried/clone/Obs14 boundary. -/
theorem relative_whole_and_consistent23
    (pool token loader vaultAuthority : solana_pubkey.Pubkey) (raw : Fin 8 → solana_account_info.AccountInfo)
    (deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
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
     WritePhysicalAdmission16 pool a OneData10 root) := by
  have keys : Function.Injective (fun i => (Accounts13 pool token loader raw i).key) := unique
  have dataDistinct := dataHandlesDistinct14 (Accounts13 pool token loader raw) g separation keys
  have guardsDistinct := refGuardsDistinct14 (Accounts13 pool token loader raw) g separation keys
  exact relative_whole_and_consistent17m pool token loader vaultAuthority raw
    deployment registry authority binding masterBump laneBump pageBump vaultBump authorityBump
    base rest rent runtime lamports g r back fixed adoptedBytes programsDifferent unique
    tokenKey nonzeroKeys dataDistinct guardsDistinct nonzeroBindings chunks

#print axioms relative_whole_and_consistent23
end AspisRefine.BorrowFix23
end
```

## AspisDepositAccountSeparation23.lean

Source: `docs/research/future-version/lean/refine/AspisDepositAccountSeparation23.lean`. SHA256 `91c11cd61b3f276fae390da10907fe32da6b52ca0283f7581ab08376b901f287`. Receipt `BFIX23-separation-01`, exit 0.

- `docs/research/future-version/lean/refine/AspisDepositAccountSeparation23.lean:10`: `theorem dataHandlesDistinct14`
- `docs/research/future-version/lean/refine/AspisDepositAccountSeparation23.lean:21`: `theorem refGuardsDistinct14`

```lean
import contracts.EntryAccountSeparation_poolAccountsAt23
import AspisDepositConsistency14

set_option autoImplicit false
namespace AspisRefine.BorrowFix23
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14

/-- The adopted occurrence row and eight distinct keys supply the old
carried-data no-alias domain. No successful SDK observation is used. -/
theorem dataHandlesDistinct14
    (accounts : Fin 8 → solana_account_info.AccountInfo) (guards : Fin 8 → Guard14)
    (separation : AspisContracts.EntryAccountSeparation.poolAccountsAt23 accounts guards)
    (keys : Function.Injective (fun i => (accounts i).key)) :
    Function.Injective (fun i => (accounts i).data) := by
  intro i j equal
  by_contra different
  exact (separation i j (fun h => different (keys h))).1 equal

/-- The same occurrence row supplies guard separation before Obs14 and
its independent finite check; repeated reads retain the same guard. -/
theorem refGuardsDistinct14
    (accounts : Fin 8 → solana_account_info.AccountInfo) (guards : Fin 8 → Guard14)
    (separation : AspisContracts.EntryAccountSeparation.poolAccountsAt23 accounts guards)
    (keys : Function.Injective (fun i => (accounts i).key)) :
    Function.Injective guards := by
  intro i j equal
  by_contra different
  exact (separation i j (fun h => different (keys h))).2 equal

#print axioms dataHandlesDistinct14
#print axioms refGuardsDistinct14
end AspisRefine.BorrowFix23
```
