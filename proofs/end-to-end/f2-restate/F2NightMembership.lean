import F2CountExtSponge
import E2EPoseidonCompressBridge

/-! Ordered width-16 queries for the depth-20 Pool payment membership fold.
The guarded loop mirrors the Rust membership helper and uses the extracted
Pool parent operation for each step. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open Aeneas Aeneas.Std
open AspisRefine AspisRefine.Semantic AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.PoolHash3 AspisE2E.ForestBase AspisE2E.PoseidonBridge
open AspisE2E.IdealKeyRecovery AspisE2E.ExtractorCost AspisE2E.F2CountExt
open AspisE2E.F2WitnessIdeal (run_bind run_map qs_bind qs_map)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisV8R15.ExactTowerBase (M31Exact)
open R0P (poseidonPermutation nodeCompress)

def membershipStep (index : U32) (level : Fin 20) (current sibling : Key) :
    PermQ M31Exact Key :=
  if ((index.val >>> level.val) &&& 1) = 0 then nodeCompressQ current sibling
  else nodeCompressQ sibling current

def membershipPrefix (index : U32) (siblings : Fin 20 → Key) (leaf : Key) :
    Nat → PermQ M31Exact Key
  | 0 => .ret leaf
  | n + 1 =>
    if h : n < 20 then
      (membershipPrefix index siblings leaf n).bind fun current =>
        membershipStep index ⟨n, h⟩ current (siblings ⟨n, h⟩)
    else membershipPrefix index siblings leaf n

def membershipQuery (index : U32) (siblings : Fin 20 → Key) (leaf : Key) :
    PermQ M31Exact (Option Key) :=
  if index.val < 2 ^ 20 then (membershipPrefix index siblings leaf 20).map some
  else .ret none

private theorem membershipStep_count (F : Perm M31Exact) (index : U32) (level : Fin 20)
    (current sibling : Key) : (evalCount F (membershipStep index level current sibling)).2 = 1 := by
  unfold membershipStep
  split <;> rw [eval_nodeCompress, nodeCompressP_snd]

theorem membershipPrefix_count (F : Perm M31Exact) (index : U32)
    (siblings : Fin 20 → Key) (leaf : Key) (n : Nat) :
    (qs F (membershipPrefix index siblings leaf n)).length = min n 20 := by
  change (evalCount F (membershipPrefix index siblings leaf n)).2 = _
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < 20
    · simp only [membershipPrefix, dite_eq_left h, F2CountExt.eval_bind, ih, membershipStep_count]
      omega
    · simp only [membershipPrefix, dite_eq_right h, ih]
      omega

theorem membershipQuery_count (F : Perm M31Exact) (index : U32)
    (siblings : Fin 20 → Key) (leaf : Key) :
    (qs F (membershipQuery index siblings leaf)).length =
      if index.val < 2 ^ 20 then 20 else 0 := by
  unfold membershipQuery
  split
  · rw [qs_map, membershipPrefix_count, Nat.min_self]
  · rfl

/-- Each event carries the full source permutation input, in call order. -/
def parentEvent (left right : Digest12) : Result (Digest12 × State16) := do
  let parent ← AspisX2.aspis_statement.pool_v1.format.pool_v1_tree_parent left right
  pure (parent, compressionInput3 left right)

def membershipLoop (index : U32) (siblings : Fin 20 → Digest12) (leaf : Digest12) :
    Nat → Result (Digest12 × List State16)
  | 0 => .ok (leaf, [])
  | n + 1 =>
    if h : n < 20 then do
      let (current, trace) ← membershipLoop index siblings leaf n
      let sibling := siblings ⟨n, h⟩
      let (parent, input) ← if ((index.val >>> n) &&& 1) = 0 then parentEvent current sibling
        else parentEvent sibling current
      pure (parent, trace ++ [input])
    else membershipLoop index siblings leaf n

inductive MembershipOutcome where
  | root (digest : Digest12) (trace : List State16)
  | pathIndexOutOfRange

/-- Guard and ascending prefix recurrence from
`pool_v1_membership_root_v1`, with an observation at each parent call. -/
def membershipSource (index : U32) (siblings : Fin 20 → Digest12) (leaf : Digest12) :
    Result MembershipOutcome :=
  if index.val < 2 ^ 20 then do
    let (digest, trace) ← membershipLoop index siblings leaf 20
    pure (.root digest trace)
  else .ok .pathIndexOutOfRange

private theorem abs_modWord (n : Nat) : absM31 (modWord3 n) = (n : M31Exact) := by
  change ((n % 2147483647 : Nat) : ZMod 2147483647) = (n : ZMod 2147483647)
  exact ZMod.natCast_mod n 2147483647

private theorem tweak_abs :
    absM31 AspisX2.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK =
      -(1051521018 : M31Exact) := by
  unfold AspisX2.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK absM31
  change ((0x4153_1005 : Nat) : M31Exact) = -(1051521018 : M31Exact)
  apply eq_neg_of_add_eq_zero_left
  change ((0x4153_1005 : Nat) : M31Exact) + ((1051521018 : Nat) : M31Exact) = 0
  rw [← Nat.cast_add, show (0x4153_1005 : Nat) + 1051521018 = 2147483647 from rfl]
  exact ZMod.natCast_self _

theorem node_query_is_source_input (left right : Digest12) (F : Perm M31Exact) :
    qs F (nodeCompressQ (absDigest left) (absDigest right)) =
      [absState16 (compressionInput3 left right)] := by
  change [(fun l : Fin 16 =>
    if h : l.val < 8 then absDigest left ⟨l.val, h⟩
    else if l.val = 15 then absDigest right 7 - (1051521018 : M31Exact)
    else absDigest right ⟨l.val - 8, by omega⟩)] = _
  congr 1
  funext l
  have hlen : left.val.length = 8 := left.property
  fin_cases l <;>
    simp [absState16, at16, absDigest, arrayAt, compressionInput3, index3,
      Array.set_val_eq, hlen]
  rw [abs_modWord, Nat.cast_add]
  change absM31 (at8 right 7) - (1051521018 : M31Exact) =
    absM31 (at8 right 7) + absM31 AspisX2.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
  rw [tweak_abs, sub_eq_add_neg]

private theorem parent_event_spec (left right : Digest12)
    (hl : CanonicalWords11 left) (hr : CanonicalWords11 right) :
    let parent := poolCompress left right
    parentEvent left right = .ok (parent, compressionInput3 left right) ∧
    CanonicalWords11 parent ∧
    run poseidonPermutation (nodeCompressQ (absDigest left) (absDigest right)) =
      absDigest parent := by
  obtain ⟨he, hc⟩ := poolCompress_spec left right hl hr
  refine ⟨?_, hc, ?_⟩
  · simp only [parentEvent, he, bind_ok]
    rfl
  · exact (congrArg Prod.fst (eval_nodeCompress poseidonPermutation _ _)).trans
      ((nodeCompressP_fst _ _).trans
        (absDigest_poolCompress_eq_nodeCompress left right hl hr).symm)

theorem membershipLoop_refines (index : U32) (siblings : Fin 20 → Digest12)
    (leaf : Digest12) (hl : CanonicalWords11 leaf) (hs : ∀ i, CanonicalWords11 (siblings i))
    (n : Nat) :
    ∃ root trace, membershipLoop index siblings leaf n = .ok (root, trace) ∧
      CanonicalWords11 root ∧
      run poseidonPermutation (membershipPrefix index (absDigest ∘ siblings) (absDigest leaf) n) =
        absDigest root ∧
      qs poseidonPermutation (membershipPrefix index (absDigest ∘ siblings) (absDigest leaf) n) =
        trace.map absState16 := by
  induction n with
  | zero => exact ⟨leaf, [], rfl, hl, rfl, rfl⟩
  | succ n ih =>
    by_cases h : n < 20
    · obtain ⟨cur, trace, hsrc, hcanon, hroot, htrace⟩ := ih
      let sibling := siblings ⟨n, h⟩
      have hc := hs ⟨n, h⟩
      by_cases hb : ((index.val >>> n) &&& 1) = 0
      · obtain ⟨he, hp, ha⟩ := parent_event_spec cur sibling hcanon hc
        refine ⟨poolCompress cur sibling, trace ++ [compressionInput3 cur sibling], ?_, hp, ?_, ?_⟩
        · simp only [membershipLoop, dite_eq_left h, hsrc, bind_ok, ite_eq_left hb]
          change Std.bind (parentEvent cur sibling) (fun event =>
            .ok (event.1, trace ++ [event.2])) = _
          rw [he, bind_ok]
        · simpa only [membershipPrefix, dite_eq_left h, run_bind, hroot, membershipStep,
            ite_eq_left hb, Function.comp_apply] using ha
        · rw [membershipPrefix, dite_eq_left h, qs_bind, hroot, htrace]
          simp only [membershipStep, ite_eq_left hb, Function.comp_apply,
            node_query_is_source_input, List.map_append, List.map_cons, List.map_nil]
          rfl
      · obtain ⟨he, hp, ha⟩ := parent_event_spec sibling cur hc hcanon
        refine ⟨poolCompress sibling cur, trace ++ [compressionInput3 sibling cur], ?_, hp, ?_, ?_⟩
        · simp only [membershipLoop, dite_eq_left h, hsrc, bind_ok, ite_eq_right hb]
          change Std.bind (parentEvent sibling cur) (fun event =>
            .ok (event.1, trace ++ [event.2])) = _
          rw [he, bind_ok]
        · simpa only [membershipPrefix, dite_eq_left h, run_bind, hroot, membershipStep,
            ite_eq_right hb, Function.comp_apply] using ha
        · rw [membershipPrefix, dite_eq_left h, qs_bind, hroot, htrace]
          simp only [membershipStep, ite_eq_right hb, Function.comp_apply,
            node_query_is_source_input, List.map_append, List.map_cons, List.map_nil]
          rfl
    · simpa only [membershipLoop, membershipPrefix, dite_eq_right h] using ih

theorem membership_in_range (index : U32) (siblings : Fin 20 → Digest12) (leaf : Digest12)
    (hi : index.val < 2 ^ 20) (hl : CanonicalWords11 leaf)
    (hs : ∀ i, CanonicalWords11 (siblings i)) :
    ∃ root trace, membershipSource index siblings leaf = .ok (.root root trace) ∧
      CanonicalWords11 root ∧ trace.length = 20 ∧
      run poseidonPermutation (membershipQuery index (absDigest ∘ siblings) (absDigest leaf)) =
        some (absDigest root) ∧
      qs poseidonPermutation (membershipQuery index (absDigest ∘ siblings) (absDigest leaf)) =
        trace.map absState16 := by
  obtain ⟨root, trace, hsrc, hc, hroot, htrace⟩ := membershipLoop_refines index siblings leaf hl hs 20
  have hlen := congrArg List.length htrace
  rw [membershipPrefix_count, Nat.min_self, List.length_map] at hlen
  refine ⟨root, trace, ?_, hc, hlen.symm, ?_, ?_⟩
  · simp only [membershipSource, ite_eq_left hi, hsrc, bind_ok]
    rfl
  · simp only [membershipQuery, ite_eq_left hi, run_map, hroot]
  · simp only [membershipQuery, ite_eq_left hi, qs_map, htrace]

theorem membership_out_of_range (F : Perm M31Exact) (index : U32)
    (siblings : Fin 20 → Digest12) (leaf : Digest12) (hi : 2 ^ 20 ≤ index.val) :
    membershipSource index siblings leaf = .ok .pathIndexOutOfRange ∧
      run F (membershipQuery index (absDigest ∘ siblings) (absDigest leaf)) = none ∧
      qs F (membershipQuery index (absDigest ∘ siblings) (absDigest leaf)) = [] := by
  simp only [membershipSource, membershipQuery, ite_eq_right (Nat.not_lt.mpr hi)]
  exact ⟨True.intro, rfl, rfl⟩

theorem membership_zero_index_returns :
    ∃ root trace, membershipSource 0#u32 (fun _ => AspisRefine.PoolHash2.zeroDigest)
      AspisRefine.PoolHash2.zeroDigest = .ok (.root root trace) ∧ trace.length = 20 := by
  obtain ⟨root, trace, hroot, _, hlen, _⟩ :=
    membership_in_range 0#u32 (fun _ => AspisRefine.PoolHash2.zeroDigest)
      AspisRefine.PoolHash2.zeroDigest (by decide) AspisRefine.PoolHash2.zero_canonical
      (fun _ => AspisRefine.PoolHash2.zero_canonical)
  exact ⟨root, trace, hroot, hlen⟩

#print axioms membershipPrefix_count
#print axioms membershipQuery_count
#print axioms node_query_is_source_input
#print axioms membershipLoop_refines
#print axioms membership_in_range
#print axioms membership_out_of_range
#print axioms membership_zero_index_returns

end AspisE2E.F2Night
