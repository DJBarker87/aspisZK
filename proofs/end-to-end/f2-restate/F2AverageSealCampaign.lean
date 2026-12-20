import F2AverageSealCursor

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

abbrev Policy := List Receipt → Option Job
abbrev Index := Job → U64

def snapshot : Index := fun j => j.q.snapshot.next_pair_index

structure Sample (n : Nat) where
  H : List U8 → DeliveryDigest
  select : Policy
  hist : List Receipt
  raw : Native.Tape n

structure Event where
  job : Job
  result : Receipt

variable (index : Index) (choose : Policy)

def controller : EntropyController RawFillCell Outcome :=
  fun hist => (choose hist).map fun j => program j (index j)

def walk : Nat → List Receipt → List RawFillCell → List Event × List RawFillCell
  | 0,_,raw => ([],raw)
  | n+1,hist,raw =>
    match choose hist with
    | none => ([],raw)
    | some j =>
      let now := cursor j (index j) raw
      let next := walk n (now.1 :: hist) now.2
      (⟨j,now.1⟩ :: next.1,next.2)

theorem projection (n : Nat) (hist : List Receipt) (raw : List RawFillCell) :
    let z := walk index choose n hist raw
    (z.1.map Event.result,z.2) = runEntropyCampaign 2 (controller index choose) n hist raw := by
  induction n generalizing hist raw with
  | zero => rfl
  | succ n ih =>
    cases hs : choose hist with
    | none => simp only [walk,runEntropyCampaign,controller,hs,Option.map_none,List.map_nil]
    | some j =>
      let a := cursor j (index j) raw
      simp only [walk,runEntropyCampaign,controller,hs,Option.map_some,List.map_cons]
      exact congrArg (fun t => (a.1 :: t.1,t.2)) (ih (a.1 :: hist) a.2)

theorem reached (n : Nat) (hist : List Receipt) (raw : List RawFillCell) :
    let z := walk index choose n hist raw
    z.1.length ≤ n ∧ ∀ e ∈ z.1, ∃ t : Fin n,
      let prior := runEntropyCampaign 2 (controller index choose) t.val hist raw
      choose (prior.1.reverse ++ hist) = some e.job ∧
        e.result = (cursor e.job (index e.job) prior.2).1 := by
  induction n generalizing hist raw with
  | zero => simp [walk]
  | succ n ih =>
    cases hs : choose hist with
    | none => simp [walk,hs]
    | some j =>
      let a := cursor j (index j) raw
      obtain ⟨hl,he⟩ := ih (a.1 :: hist) a.2
      simp only [walk,hs,List.length_cons,List.mem_cons]
      refine ⟨Nat.succ_le_succ hl,?_⟩
      rintro e (rfl|hm)
      · exact ⟨⟨0,Nat.zero_lt_succ _⟩,hs,rfl⟩
      · obtain ⟨t,ht⟩ := he e hm
        refine ⟨t.succ,?_⟩
        simp only [Fin.val_succ,runEntropyCampaign,controller,hs,Option.map_some,
          List.reverse_cons,List.append_assoc,List.singleton_append]
        exact ht

variable {n : Nat}

def events (x : Sample n) := (walk index x.select n x.hist (List.ofFn x.raw)).1

def issue (avail : Nat → Fin 16 → Bool) (H : List U8 → DeliveryDigest) (e : Event) :
    Option Issued := do
  let p ← Source.compile avail e.job.q
  let r := payload e.result
  let c ← emit H p r
  return (c,r)

def outputs (avail : Nat → Fin 16 → Bool) (x : Sample n) :=
  (events index x).filterMap (issue avail x.H)

theorem bound (avail : Nat → Fin 16 → Bool) (x : Sample n) :
    (outputs index avail x).length ≤ n :=
  (List.length_filterMap_le _ _).trans (reached index x.select n x.hist (List.ofFn x.raw)).1

#print axioms projection
#print axioms reached
#print axioms bound
end AspisE2E.F2Average.Checked
