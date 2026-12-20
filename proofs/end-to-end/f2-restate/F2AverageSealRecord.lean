import F2AverageSealDiscrepancy

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Average.Checked
open Aeneas Aeneas.Std ProverAspis PTOP.R2L
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisRefine AspisRefine.G37 AspisRefine.PublicWitnessW14
open AspisR1 SpendRelation
open F2Night F2Morning Live Provider
open ManySpend.Multi (CompiledPayment)
open AspisV8R15.ExactTowerBase (M31Exact)
open F2CountExt
open WitnessHardnessN1 (Key)
open R0P (poseidonPermutation nullifierHash)
attribute [local irreducible] R0P.poseidonPermutation buildTypedDelivery finishForestSnapshot
open Classical
open F2Fac (Words)

variable (avail : Nat → Fin 16 → Bool) {n : Nat}

def log (x : Sample n) := outputs snapshot avail x

def schedule (x : Sample n) := rows (log avail x)

theorem length_le (x : Sample n) : (schedule avail x).length ≤ n := by
  rw [schedule,rows,List.length_map]
  exact bound snapshot avail x

variable (x : Sample n) (j : Fin (schedule avail x).length)
local notation "item" => ((schedule avail x)[j]'j.isLt)
local notation "rr" => tag (log avail x) j

theorem found : ∃ call : Invocation (item).payment (item).compiled, original snapshot avail x item rr call :=
  (origin snapshot avail x item rr (paired _ j)).2.2.2.2

def bank : Provider.Record item :=
  ⟨Provider.replay x.H (some rr),fun _ => Classical.choose (found avail x j)⟩

theorem from_job (h : I3.CompileReturn32 (item).payment (item).compiled) :
    original snapshot avail x item rr ((bank avail x j).select h) :=
  Classical.choose_spec (found avail x j)

theorem compiled : I3.CompileReturn32 (item).payment (item).compiled :=
  (origin snapshot avail x item rr (paired _ j)).2.2.1

theorem config : ∃ q, (item).effects = Source.effects avail q := by
  obtain ⟨_,e,_,_,_,he,_⟩ := found avail x j
  exact ⟨e.job.q,he⟩

theorem no_fault : ¬ fault item (bank avail x j) := by
  have hm := paired (log avail x) j
  obtain ⟨hw,hf,_,ha,_⟩ := origin snapshot avail x item rr hm
  obtain ⟨_,hs,r,ct,body,heq,hout,hb⟩ := ha (safe avail x item rr hm)
  cases heq
  rintro (h|⟨h,hbad⟩)
  · exact h hw
  · exact hbad (replay_receipt x.H _ hw hs _ hf ct body hout hb)

#print axioms length_le
#print axioms found
#print axioms from_job
#print axioms compiled
#print axioms config
#print axioms no_fault
end AspisE2E.F2Average.Checked
