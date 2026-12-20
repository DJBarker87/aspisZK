import E2EHarvestBilling
import E2EHarvestReplay
import E2EPortHM2Src
import E2EPortHM2TermTree
import E2EPortH3Bound
set_option autoImplicit false
noncomputable section

namespace AspisE2E.F16BoundCorollary.PortS
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Payment.Codecs
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisSequenceInvariants.NativeBounds32
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix6Corrected
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33 AspisRefine.State.RawMarker8
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert AspisRefine.PoolHash4
open AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.PoolDispatch32 AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.LeafProvenance
attribute [local instance] Classical.propDecidable
local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.G3 AspisE2E.PortH.M1 AspisE2E.PortH.M2
open AspisE2E.CheckpointRoots.PortS AspisE2E.LeafProvenance AspisE2E.LeafProvenance.PortS
open AspisRefine.Pool.Combined30.PortS AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS AspisE2E.LeafTreeCore.PortS AspisE2E.LeafProvenance.PortS
variable {sp : TerminalSpec}

theorem live_excludes_clean {p m mb keys leaves es ss st}
    (inv : PoolTreeStateInv p m mb keys leaves es ss st) :
    ¬ PreInitClean p mb st := by
  intro clean
  obtain ⟨lane, dec, _⟩ := inv.lanesValid 0
  apply clean.2 (keys 0) dec.1
  rw [dec.2.2.2.2.1]
  exact hasMasterLaneHeader_of_laneBytes3 _ _ _ _

theorem before_member {ts : List ObservedTransaction13} {a b : PhysicalAccountState}
    (seq : Transactions13 ts a b) {t} (ht : t ∈ ts) :
    ∃ pref, pref <+: ts ∧ Transactions13 pref a t.1.before := by
  induction ts generalizing a with
  | nil => simp at ht
  | cons x xs ih =>
    rw [Transactions13] at seq
    rcases List.mem_cons.mp ht with rfl | h
    · exact ⟨[], List.nil_prefix, by simpa [Transactions13] using seq.1.symm⟩
    obtain ⟨pref, ⟨tail, he⟩, hseq⟩ := ih seq.2 h
    exact ⟨x :: pref, ⟨tail, by rw [List.cons_append, he]⟩,
      by rw [Transactions13]; exact ⟨seq.1, hseq⟩⟩

#print axioms before_member
#print axioms live_excludes_clean

theorem unique_start {α : Type} (clean : α → Prop) {ts xs ys : List α} {x y : α}
    (sx : x :: xs <:+ ts) (sy : y :: ys <:+ ts)
    (hx : clean x) (hy : clean y) (nx : ∀ t ∈ xs, ¬ clean t) (ny : ∀ t ∈ ys, ¬ clean t) :
    x :: xs = y :: ys := by
  have aux {a b : α} {axs bs : List α} (s : a :: axs <:+ b :: bs)
      (ha : clean a) (nb : ∀ t ∈ bs, ¬ clean t) : a :: axs = b :: bs := by
    obtain ⟨pref, he⟩ := s
    cases pref with
    | nil => exact he
    | cons c cs =>
      rw [List.cons_append, List.cons.injEq] at he
      exact False.elim (nb a (by rw [← he.2]; simp) ha)
  rcases List.suffix_or_suffix_of_suffix sx sy with s | s
  · exact aux s hx ny
  · exact (aux s hy nx).symm

#print axioms unique_start
end AspisE2E.F16BoundCorollary.PortS
