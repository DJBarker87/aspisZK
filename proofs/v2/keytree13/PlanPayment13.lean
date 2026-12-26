import Journal13
import Order13
import PlanRefine13
import Adaptive13

noncomputable section
namespace V2.Coupling.Fifteen
open Aeneas Aeneas.Std
open ZK3.Honest ZK3.Campaign.Deferred
open PMF Sound Sound.IOP Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open MultiRho3 Twelve Fourteen.Adaptive R3 AspisV2Prover f5w24_prover
open Wire.Joint Helper3 ClientProof
open V2.Coupling.Fifteen.Ordered
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option linter.concreteInstances false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

local notation "e₀" => V2.Cost2.v2EquivF_comp

attribute [local irreducible] Construction.made Construction.published Payment.Pin3.relation
  Construction.RemainingLanes Construction.Copies ClientProof.actual
  V2.Cost2.v2EquivF_comp

private def stmtOf13 (p : Wire.PublicPayment) := (Wire.statement p).statement

open V2.KeysProof.R13
open V2.KeysProof.R13.Split
open V2.KeysProof (B32)

section Client13
variable {R Dg I V : Type} {r : ℕ}
    [Fintype R] (keys : PMF (B32 × R)) (D : Geometry M F G)
    (pay : (B32 × R) → I → Wire.PublicPayment)
    (args : (B32 × R) → I → Args)
    (honest : ClientProof.HonestInputPrecondition10 pay args r)

local notation "tr" => (fun x j => Construction.made (args x j) (honest.valid x j))
local notation "st" => (fun x j => Construction.published (args x j) (honest.valid x j))
local notation "families" => (fun x j => ClientProof.Round.madeBlockEquations
  (args x j) (honest.valid x j) (pay x j) (honest.fields_match x j) (honest.correct_tree x j) D)
local notation "links" => (fun x j => ClientProof.Round.madeBlockLinks
  (args x j) (honest.valid x j) (pay x j) (honest.fields_match x j) (honest.correct_tree x j))

local notation "lanes" => (fun x j => Construction.allFamilies _ (honest.valid x j) _
  (honest.fields_match x j) D (Construction.Auxiliary.families _ (honest.valid x j) _
  (honest.fields_match x j) D (families x j)))
local notation "pairs" => (fun x j => Construction.includeBalance (stmtOf13 (pay x j)) _
  (honest.valid x j) (Construction.Auxiliary.links _ _ (honest.valid x j) (links x j)))
local notation "relation" => (fun x j => Construction.validTrace (stmtOf13 (pay x j))
  D (args x j) (honest.valid x j) (lanes x j) (pairs x j))
abbrev Commitment13 := Aeneas.Std.Array U32 10#usize

def selected13 (format : Commitment13 → String) : Args → Note × Nat × Nat
  | .send p input recipient _ _ _ _ =>
    let leaf := input.pair_leaf
    (⟨format (if input.selected_second then leaf.second_commitment else leaf.first_commitment),
      input.value.val⟩, recipient.value.val, p.fee_amount.val)
  | .withdraw p input _ _ _ _ =>
    let leaf := input.pair_leaf
    (⟨format (if input.selected_second then leaf.second_commitment else leaf.first_commitment),
      input.value.val⟩, p.amount.val, p.fee_amount.val)

/- Each selected request has the pinned payment relation, including requests
in the settled prefix of an interrupted plan. -/
omit [Fintype R] in
theorem splitRelation (x : B32 × R) (index : Part → I)
    [Lib13] {T : Type} (draw : Pick T)
    (swap : Swap) (sort : SortParts draw) (notes : Notes)
    (amount cost : U32) (before after : T) (v : Parts)
    (distinct : ∀ i j, Available notes cost (indexed notes) i → Available notes cost (indexed notes) j →
      ((indexed notes) i).cm = ((indexed notes) j).cm → i = j)
    (run : AspisPlan13.plan_split draw notes amount cost before = .ok (.Ok (some v),after))
    (es : List Split.Event) (trace : Pass (v.val.map part) es)
    (format : Commitment13 → String)
    (assigned : ∀ p ∈ v.val.map part, selected13 format (args x (index p)) =
      (p.input,p.amount,cost.val)) :
    let ps := v.val.map part
    (ps.map Part.amount).sum = amount.val ∧ saved es <+: Split.published es ∧
    Split.published es <+: submitted es ∧ submitted es <+: ps ∧
    (submitted es).length ≤ (Split.published es).length + 1 ∧
    ((submitted es).map (fun p => (selected13 format (args x (index p))).1.cm)).Nodup ∧
    ∀ p ∈ submitted es, covered cost.val p ∧
      IOP.Valid (Payment.Pin3.relation (stmtOf13 (pay x (index p))) D)
        (R3.Witness.logical (ClientProof.actual (tr x (index p)))) := by
  let ps := v.val.map part
  obtain ⟨_,ok,usable,_,unique,sorted⟩ :=
    planner draw swap sort notes (indexed notes) amount cost before after v (indexed_read notes) distinct run
  change (ps.map Part.amount).sum = amount.val ∧ _
  obtain ⟨os,_,vis,_,_⟩ := Split.pass trace
  obtain ⟨a,b,pre,c,_⟩ := Split.publication trace
  obtain ⟨sum,_,each,_⟩ := Split.sound ok usable unique sorted os
  have agreed : (submitted es).map (fun p => (selected13 format (args x (index p))).1.cm) =
      ((submitted es).map Part.input).map Note.cm := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p hp
    rw [assigned p (pre.subset hp)]
    rfl
  rw [agreed]
  have src := sorted.map Part.input
  rw [sources] at src
  refine ⟨sum,a,b,pre,c,((pre.sublist.map Part.input).map Note.cm).nodup
    ((src.map Note.cm).nodup_iff.mpr unique),fun p hp => ⟨?_,relation x (index p)⟩⟩
  rw [vis] at hp
  exact (each p hp).2

#print axioms splitRelation
end Client13
end V2.Coupling.Fifteen
