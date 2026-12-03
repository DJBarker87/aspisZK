import AspisRRTableInvCore
import AspisRRFixERoot

/-! Table-provider `ProviderCallInventoryDKT` (`tbl5`, Fact B):
for any abstract table provider `T` equipped with `RowDispatch prm T`,
`ProviderCallInventoryDKT T Env () law C n m 1408 (tableCallS prm T rd Env C) (tableInvOf1408 prm T rd n)`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TableRoot

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.Root
open AspisRR.Table AspisRR.TableB4

section TableInv

variable {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {m : Nat} (prm : Fin m → RowParams pivot F E)
variable {TSeed Sample TSim : Type}
variable (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
  Unit WalletStore WalletStore TSeed Sample TSim)
variable (rd : RowDispatch prm T)

attribute [local irreducible] callDraw execute treeTasks ManySpend.Rpl.Root.rplRootCall
  tableCall tableCallS tableInvOf1408

/-- Fact (B): `ProviderCallInventoryDKT` at `K = 1408` for any abstract table provider `T`
with `RowDispatch prm T`, `call := tableCallS`, and `invOf := tableInvOf1408`. -/
theorem table_providerCallInventoryDKT_1408
    (Env : EnvT F TSeed) (law : HonestCall.Law (DrawT TSeed))
    (C : CampT F) (n : Nat) :
    AspisRR.FixE.ProviderCallInventoryDKT T Env () law C n m 1408
      (tableCallS prm T rd Env C)
      (tableInvOf1408 prm T rd n) :=
  fun d _ owner k =>
    ⟨fun row => tableInvOf1408_card_le prm T rd n d owner row k,
     fun H addr hshown hinst hroot =>
       table_opened_subset_inv1408 prm T rd Env C n d H owner k addr hshown hinst hroot⟩

end TableInv

#check @table_providerCallInventoryDKT_1408
#print axioms table_providerCallInventoryDKT_1408

end AspisRR.TableRoot
