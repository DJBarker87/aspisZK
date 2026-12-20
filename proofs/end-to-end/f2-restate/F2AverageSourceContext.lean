import F2AverageSourceCharge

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
open Native (Receipt controller)
open AspisR1.PublicByteCodec (Bytes)

def noContext (q : Input) :=
  ∀ (pool domain : Bytes) (present : Bool) (ch : Key) (rc : Option Key),
    runSealOutputs (fun _ => some ()) (fun _ => some ()) pool domain
      q.snapshot.next_pair_index.val present ch rc = ([],none)

theorem noContext_iff (q : Input) :
    noContext q ↔ 524288 ≤ q.snapshot.next_pair_index.val := by
  constructor
  · intro h
    by_contra hi
    let pool : Bytes := 1 :: List.replicate 31 0
    have hp : pool ≠ List.replicate 32 0 := by
      intro he
      exact one_ne_zero (List.cons.inj he).1
    let ch : Key := fun _ => 1
    have hc : ch 7 ≠ 0 := one_ne_zero
    have ha := seal_withdrawal (fun _ => some ()) (fun _ => some ()) pool pool _
      ch hp hp (Nat.lt_of_not_ge hi) hc
    rw [h pool pool false ch none] at ha
    cases ha
  · intro hi pool domain present ch rc
    exact seal_upper_half _ _ _ _ _ hi _ _ _

variable (avail : Nat → Fin 16 → Bool) {n : Nat}

def impossibleRead (x : Sample n) :=
  let s := x.setup
  ∃ t : Fin n,
    let prior := runEntropyCampaign 2 (controller s.ctrl) t.val s.hist (List.ofFn x.raw)
    let h := prior.1.reverse ++ s.hist
    ∃ q a, s.next h = some q ∧ noContext q ∧ s.ctrl h = some a ∧
      Native.success (runEntropyCursor 2 a.program prior.2).1

theorem overflow_read (x : Sample n) (ho : overflow avail x) : impossibleRead x := by
  obtain ⟨j,hi⟩ := ho
  obtain ⟨_,_,q,ht,_,hs,_⟩ := recorded avail x j
  obtain ⟨pre,e,_,_,_,hlt,_,ha,hq,hr,p,_,he⟩ := ht
  refine ⟨⟨pre.length,hlt⟩,q,e.action,hq,(noContext_iff q).mpr ?_,ha,?_⟩
  · unfold high at hi
    rw [hs] at hi
    exact hi
  · dsimp only
    rw [← hr]
    unfold emit at he
    cases hz : (tag (log avail x) j).1 with
    | none => rw [hz] at he; contradiction
    | some y =>
      cases y with
      | error e => rw [hz] at he; contradiction
      | ok out => exact ⟨out,hz⟩

theorem raw_bound (raw : HonestCall.Law (Sample n)) :
    raw.mass (overflow avail) ≤ raw.mass impossibleRead :=
  AspisRR.RealDelivered.mass_mono_support raw _ _ fun x _ => overflow_read avail x

#print axioms noContext_iff
#print axioms overflow_read
#print axioms raw_bound
end AspisE2E.F2Average.Source
