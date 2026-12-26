import Sequence

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace V2.Funds9
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open AspisV2Pool.pair_forest_w24 AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P

abbrev zero : Digest := Array.repeat 10#usize aspis_core.field.M31.ZERO

structure Pair where
  first : Digest
  second : Digest
  occupied : Bool

def Pair.hash (x : Pair) := pair_leaf_compress_24_pool x.first x.second x.occupied

def Pair.child (x : Pair) (slot : Bool) := if slot then x.second else x.first

def Opens (cm : Digest) : Prop :=
  ∃ owner amount asset salt, note_commitment_24_pool owner amount asset salt = .ok cm

def Witnessed (x : Pair) := ∃ slot, Opens (x.child slot)

-- Only compare evaluations in the supplied history.
def PairLeafCR (seen : List Pair) : Prop :=
  ∀ x ∈ seen, ∀ y ∈ seen, Witnessed x → Witnessed y →
    ∀ d, x.hash = .ok d → y.hash = .ok d → x = y

def PairLeafZeroPreimage (seen : List Pair) : Prop :=
  ∀ x ∈ seen, Witnessed x → x.hash ≠ .ok zero

-- Recover the occupancy argument and the actual note preimage, even for
-- commitments whose last limb vanishes.
theorem deposit_pair {a : Slice AI} {p ix inp}
    (h : load_deposit_inputs_24 p a ix = .ok (.Ok inp)) :
    ∃ d cm salt leaf tree,
      decode_pair_forest_deposit_w24_instruction ix = .ok (.Ok d) ∧
      inp.lane.tree.next_leaf_index = d.expected_leaf_index ∧
      derive_deposit_salt_24_pool d.lane_id d.expected_leaf_index = .ok salt ∧
      note_commitment_24_pool d.owner_key d.amount inp.master.identity.asset_id salt = .ok cm ∧
      Witnessed ⟨cm,zero,false⟩ ∧ Pair.hash ⟨cm,zero,false⟩ = .ok leaf ∧
      append_one_24_pool inp.lane.tree leaf = .ok (.Ok tree) ∧
      tree.root = inp.next_root ∧ tree.next_leaf_index = inp.next_seq := by
  obtain ⟨d,m,_,_,hd,_,_,_,amt,_,seq,call⟩ := load_calls h
  unfold compute_deposit_append_w24 at call
  takeCall call salt hs
  takeCall call cm hc
  takeCall call b hb
  cases b with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at call
    rejectValue call
  | true =>
    simp only [↓reduceIte] at call
    takeCall call leaf hl
    tryValue call tree ht
    takeCall call key hk
    takeCall call enc he
    have eq := core.result.Result.Ok.inj (Result.ok_injective call)
    rw [seq] at hs
    rw [amt] at hc
    exact ⟨d,cm,salt,leaf,tree,hd,seq,hs,hc,⟨false,_,_,_,_,hc⟩,hl,ht,
      (Prod.mk.inj (Prod.mk.inj eq).2).1,(Prod.mk.inj eq).1⟩

-- The abstract history supplies authenticated leaves, including empty positions.
-- The second slot belongs to a two-output event exactly when occupied is true.
structure Opening where
  pair : Pair
  slot : Bool
  digest : Digest
  hashed : pair.hash = .ok digest
  child : Opens (pair.child slot)
  allowed : slot = true → pair.occupied = true

def Historical (seen : List Pair) (created : List Digest) (o : Opening) : Prop :=
  o.pair ∈ seen ∧ (o.digest = zero ∨
    ∃ x ∈ seen, Witnessed x ∧ x.hash = .ok o.digest ∧ x.first ∈ created ∧
      (x.occupied = true → x.second ∈ created))

theorem selected_created {seen created o}
    (cr : PairLeafCR seen) (nz : PairLeafZeroPreimage seen)
    (past : Historical seen created o) : o.pair.child o.slot ∈ created := by
  have wit : Witnessed o.pair := ⟨o.slot,o.child⟩
  obtain ⟨mem,empty | ⟨x,m,wx,hx,first,second⟩⟩ := past
  · exact False.elim (nz _ mem wit (empty ▸ o.hashed))
  · have eq := cr _ mem _ m wit wx _ o.hashed hx
    cases h : o.slot with
    | false => simpa [Pair.child,eq] using (show o.pair.first ∈ created from eq.symm ▸ first)
    | true =>
      have occ := o.allowed h
      rw [eq] at occ
      exact eq.symm ▸ second occ

-- Values are in the base units of the chosen vault. The partial history
-- supplied for each query must consist of commitments already issued.
def reserve : Event → Nat
  | .init n => n
  | _ => 0

structure Extraction (es : List Event) (seen : List Pair) (created : List Digest) where
  input : Query → Digest
  value : Digest → Nat
  serial : Digest → PK × NF
  history : ∀ q ∈ logOf es, ∃ o, Historical seen created o ∧ o.pair.child o.slot = input q
  binding : ∀ q ∈ logOf es, serial (input q) = ident q
  change : Query → Nat
  split : ∀ q ∈ logOf es,
    value (input q) = paid q.withdrawal + paid q.fee + change q
  issued : (created.map value).sum + (es.map reserve).sum =
    (es.map incoming).sum + ((logOf es).map change).sum

def inputs {es seen created} (x : Extraction es seen created) :=
  (logOf es).map x.input

theorem note_conservation {p sys cb rb cl v s t es seen created}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl) (run : History p sys v cb cl s t es)
    (cr : PairLeafCR seen) (nz : PairLeafZeroPreimage seen) (x : Extraction es seen created) :
    ∃ remaining : Multiset Digest,
      (created : Multiset Digest) = (inputs x : Multiset Digest) + remaining ∧
      cash v t = cash v s + (es.map reserve).sum + (remaining.map x.value).sum := by
  classical
  have f := funds_pin5 sdk run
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

#print axioms deposit_pair
#print axioms selected_created
#print axioms note_conservation
end V2.Funds9
