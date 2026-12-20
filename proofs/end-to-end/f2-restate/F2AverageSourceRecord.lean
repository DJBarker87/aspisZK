import F2AverageSourceExecute

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Average.Source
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
variable (avail : Nat → Fin 16 → Bool) {n : Nat} (i : Ready avail n)
local notation "cs" => (entries avail i)
local notation "v" => (log avail i.val)

def original (j : Fin (cs).length) (call : Invocation cs[j].payment cs[j].compiled) :=
  ∃ q, atTime avail i.val j.val q cs[j] (tag v j) ∧ sameCall q call

theorem found (j : Fin (cs).length) :
    ∃ call : Invocation cs[j].payment cs[j].compiled, original avail i j call := by
  obtain ⟨_,_,q,ht,_,_,call,hc⟩ := recorded avail i.val j
  exact ⟨call,q,ht,hc⟩

def bank (j : Fin (cs).length) : Provider.Record cs[j] :=
  ⟨Provider.replay i.val.setup.H (some (tag v j)),fun _ => Classical.choose (found avail i j)⟩

theorem bank_original (j : Fin (cs).length) (h : I3.CompileReturn32 cs[j].payment cs[j].compiled) :
    original avail i j ((bank avail i j).select h) :=
  Classical.choose_spec (found avail i j)

theorem bank_receipt (j : Fin (cs).length) (call : Invocation cs[j].payment cs[j].compiled) :
    receipt (bank avail i j).a call ↔ ¬ high cs[j] := by
  constructor
  · exact fun hr hi => full_reject _ _ hi call hr
  · intro hi
    have hf := (recorded avail i.val j).1
    obtain ⟨_,_,p,_,_,he⟩ := provenance i.val.setup.H _ cs[j] (tag v j) (paired v j)
    obtain ⟨hw,hs,r,ct,body,heq,hout,hb⟩ :=
      attached_of_emit _ _ _ _ he (Nat.lt_of_not_ge hi)
    cases heq
    exact replay_receipt _ call hw hs _ hf ct body hout hb

theorem bank_fault (j : Fin (cs).length) : fault cs[j] (bank avail i j) ↔ high cs[j] := by
  constructor
  · rintro (h|⟨h,hbad⟩)
    · exact (h (recorded avail i.val j).2.1).elim
    · exact byContradiction (fun hi => hbad ((bank_receipt avail i j _).mpr hi))
  · intro hi
    exact .inr ⟨success avail i j,full_reject _ _ hi _⟩

#print axioms found
#print axioms bank_original
#print axioms bank_receipt
#print axioms bank_fault
end AspisE2E.F2Average.Source
