import f10.Occupancy

set_option autoImplicit false
namespace V2.Compose
open Aeneas Aeneas.Std AspisV2Pool
open AspisV2Pool.pair_forest_w24 AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10

/-- The inventory includes notes held before the first event. Include any
opening reserve in the unspent balance. Adapted from funds10/Occupancy. -/
structure Inventory (openingCash : Nat) (es : List Event) (seen : List Pair) (created : List Digest) where
  input : Query → Digest
  value : Digest → Nat
  serial : Digest → PK × NF
  history : ∀ q ∈ logOf es, ∃ o, Historical seen created o ∧ o.pair.child o.slot = input q
  binding : ∀ q ∈ logOf es, serial (input q) = ident q
  change : Query → Nat
  split : ∀ q ∈ logOf es,
    value (input q) = paid q.withdrawal + paid q.fee + change q
  issued : (created.map value).sum + (es.map reserve).sum =
    openingCash + (es.map incoming).sum + ((logOf es).map change).sum

def inputs {openingCash es seen created} (x : Inventory openingCash es seen created) :=
  (logOf es).map x.input

theorem note_balance {p sys cb rb cl v s t es seen created}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl) (run : HistoryW24 p sys v cb cl s t es)
    (cr : PairLeafCR seen) (nz : PairLeafZeroPreimage seen) (x : Inventory (cash v s) es seen created) :
    ∃ remaining : Multiset Digest,
      (created : Multiset Digest) = (inputs x : Multiset Digest) + remaining ∧
      cash v t = (es.map reserve).sum + (remaining.map x.value).sum := by
  classical
  have f := funds_pin5_w24 sdk run
  have distinct : (inputs x).Nodup := by
    apply List.Nodup.of_map x.serial
    unfold inputs
    simp only [List.map_map, Function.comp_def]
    rw [List.map_congr_left x.binding]
    exact f.unique
  have sub : (inputs x : Multiset Digest) ≤ (created : Multiset Digest) := by
    refine (Multiset.le_iff_subset (Multiset.coe_nodup.mpr distinct)).mpr ?_
    intro d h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (show d ∈ inputs x from h)
    obtain ⟨o,past,eq⟩ := x.history q hq
    rw [← eq]
    exact selected_created cr nz past
  obtain ⟨r,hr⟩ := exists_add_of_le sub
  refine ⟨r,hr,?_⟩
  have equation := congrArg (fun m : Multiset Digest => (m.map x.value).sum) hr
  simp only [Multiset.map_add,Multiset.sum_add,Multiset.map_coe,Multiset.sum_coe] at equation
  have out : ((logOf es).map fun q => paid q.withdrawal + paid q.fee).sum =
      (es.map outgoing).sum := by
    clear equation hr sub distinct f x run
    induction es with
    | nil => rfl
    | cons e es ih => cases e <;> simp [logOf,queries,outgoing] at ih ⊢ <;> omega
  have used : ((inputs x).map x.value).sum =
      (es.map outgoing).sum + ((logOf es).map x.change).sum := by
    unfold inputs
    rw [List.map_map,← out,← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left x.split)
  have bal := f.balance
  have := x.issued
  omega

#print axioms note_balance
end V2.Compose
