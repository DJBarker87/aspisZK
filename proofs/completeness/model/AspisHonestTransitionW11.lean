import AspisHonestWalletW11
import AspisHonestPublicW10
import AspisHonestComposeW9
import AspisSemBCarry
import AspisSemBEmptyRoot
import AspisM31InverseRefine

/-! W11 source-to-model transition bridge.
Connects the corrected wallet domain `WalletW11.WalletHonest` (`WalletHonest64 ∧ NonCarry`)
and explicit source snapshot provenance (`SourceTransitionProvenance`) directly to the
emitted `pair_forest_semantic_terminal.validate_transition` returning `ok (Ok ())`.
Source: `pair_forest_semantic_terminal.rs:201-230` and `incremental_merkle.rs:139-170`
at `ca8ecf2f3c4`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.TransitionW11
open Aeneas Aeneas.Std Result AspisX1 AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisRefine.Semantic AspisR1

/-- Source snapshot/afterstate metadata checked at the head of `validate_transition`
(lines 204-213 of `pair_forest_semantic_terminal.rs`). These fields are erased by
`semanticPublic` (F-W10-1) and therefore belong to wallet-constructor provenance. -/
structure SourceTransitionProvenance (p : SemanticPublic) : Prop where
  pool_eq : p.transition.live_snapshot.pool = p.pool
  domain_eq : p.transition.live_snapshot.deployment_domain = p.deployment_domain
  seq_eq : p.transition.live_snapshot.sequence = p.transition.live_snapshot.next_pair_index
  idx_lt : p.transition.live_snapshot.next_pair_index.val < 2 ^ 20
  next_idx_eq : p.transition.candidate_afterstate.next_pair_index.val =
    p.transition.live_snapshot.next_pair_index.val + 1

private theorem result_of_wp {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ a, m = .ok a ∧ p a := by
  cases hm : m with
  | ret a => exact ⟨a, rfl, by simpa [hm] using h⟩
  | vis e k => simp [hm] at h
  | div => simp [hm] at h

private theorem ne_self_u8 {n : Usize} (a : Array U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a a = .ok false := by
  obtain ⟨b, heq, hb⟩ := result_of_wp (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
    (Array.to_slice a) (Array.to_slice a) (by intro x y; simp))
  have hb' : b = true := by simpa using hb
  subst hb'
  have ha : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a = .ok true := by
    simpa [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.to_slice] using heq
  change (do let eq ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a; ok (!eq)) = ok false
  rw [ha]; simp

private theorem ne_self_m31 {n : Usize} (a : Array aspis_core.field.M31 n) :
    core.array.equality.PartialEqArray.ne aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a a = .ok false := by
  obtain ⟨b, heq, hb⟩ := result_of_wp (core.slice.cmp.PartialEqSlice.eq_homo_spec
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31
    (Array.to_slice a) (Array.to_slice a)
    (by
      intro x y
      dsimp only [core.cmp.PartialEq.ne.default, aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
        core.cmp.impls.PartialEqU32.eq]
      simp))
  have hb' : b = true := by simpa using hb
  subst hb'
  have ha : core.array.equality.PartialEqArray.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a a = .ok true := by
    simpa [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.to_slice] using heq
  change (do let eq ← core.array.equality.PartialEqArray.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a a; ok (!eq)) = ok false
  rw [ha]; simp

private theorem array_eq_of_arrayAt {α : Type} [Inhabited α] {n : Usize} (a b : Array α n)
    (h : ∀ j : Fin n.val, arrayAt a j = arrayAt b j) : a = b := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · rw [a.property, b.property]
  · intro i hi1 hi2
    have hi : i < n.val := by rw [← a.property]; exact hi1
    have hj := h ⟨i, hi⟩
    simpa [arrayAt, getElem!_pos a.val i hi1, getElem!_pos b.val i hi2] using hj

private theorem canon_m31_eq_of_embed (a b : aspis_core.field.M31)
    (ha : CanonM31 a) (hb : CanonM31 b)
    (heq : maskEmbed (semanticBase a) = maskEmbed (semanticBase b)) : a = b := by
  have h1 : absM31 a = absM31 b := by
    have hq : semanticBase a = semanticBase b := maskEmbed.injective heq
    exact congrArg (fun z : QM31Exact => z.1.1) hq
  have hval : a.val = b.val := by
    unfold absM31 at h1
    have hmod := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
    exact hmod
  exact UScalar.val_eq_imp a b hval

private theorem emptyRoot_embed
    (level : Fin 20) (out : Array aspis_core.field.M31 8#usize)
    (hout : ∀ j : Fin 8, (arrayAt out ⟨j.val, by have := j.isLt; scalar_tac⟩).val =
      R0P.emptyRootsNat ⟨level.val, by omega⟩ j) (j : Fin 8) :
    maskEmbed (semanticDigest out j) =
      AspisRefine.WideW1X.embed (AppendNode.frozenEmpty level.castSucc j) := by
  have hj : j.val < 8 := j.isLt
  have hval := hout j
  have hnat : (arrayAt out ⟨j.val, by scalar_tac⟩).val = R0P.emptyRootsNat ⟨level.val, by omega⟩ j := hval
  change maskEmbed (semanticBase (arrayAt out ⟨j.val, by scalar_tac⟩)) = _
  simp only [semanticBase, absM31, hnat, AppendNode.frozenEmpty]
  rfl

private theorem u64_shr_bit0 (index : U64) (level : Usize) (hl : level.val < 20) :
    ((U64.wrapping_shr index (UScalar.cast .U32 level) &&& 1#u64) = 0#u64) ↔
      (index.val / 2 ^ level.val) % 2 = 0 := by
  have hcast : (UScalar.cast .U32 level).val = level.val := by
    rw [UScalar.cast_val_eq]
    have h32 : UScalarTy.U32.numBits = 32 := rfl
    exact Nat.mod_eq_of_lt (by rw [h32]; omega)
  have hshr : (U64.wrapping_shr index (UScalar.cast .U32 level)).val = index.val / 2 ^ level.val := by
    change (index.bv >>> ((UScalar.cast .U32 level).val % 64)).toNat = _
    rw [BitVec.toNat_ushiftRight, hcast, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    rfl
  have hand : (U64.wrapping_shr index (UScalar.cast .U32 level) &&& 1#u64).val =
      (index.val / 2 ^ level.val) % 2 := by
    have hbv := BitVec.toNat_and (U64.wrapping_shr index (UScalar.cast .U32 level)).bv (1#u64 : U64).bv
    refine hbv.trans ?_
    rw [show (1#u64 : U64).bv.toNat = 1 by rfl,
      show (U64.wrapping_shr index (UScalar.cast .U32 level)).bv.toNat =
        (U64.wrapping_shr index (UScalar.cast .U32 level)).val from rfl, hshr, Nat.and_one_is_mod]
  constructor
  · intro h; rw [← hand, h]; simp
  · intro h; apply UScalar.val_eq_imp; rw [hand, h]; simp

private theorem validate_transition_loop_ok
    (a : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (after : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (index : U64) (carry : Usize) (hc : carry.val = R0P.digestCarry index.val) (hcle : carry.val ≤ 20)
    (hcanonA : ∀ k j, CanonM31 (arrayAt (arrayAt a k) j))
    (hcanonA1 : ∀ k j, CanonM31 (arrayAt (arrayAt after.next_frontier k) j))
    (hnc : ∀ level : Fin 20, level.val ≠ R0P.digestCarry index.val → ∀ j : Fin 8,
      maskEmbed (semanticDigest (arrayAt after.next_frontier ⟨level.val, by have := level.isLt; scalar_tac⟩) j) =
        if level.val < R0P.digestCarry index.val ∨ (index.val / 2 ^ level.val) % 2 = 0 then
          AspisRefine.WideW1X.embed (AppendNode.frozenEmpty level.castSucc j)
        else maskEmbed (semanticDigest (arrayAt a ⟨level.val, by have := level.isLt; scalar_tac⟩) j)) :
    ∀ (n : Nat) (s : Usize), s.val + n = 20 →
      validate_transition_loop { start := s, «end» := 20#usize } a after index carry = .ok (.Ok ())
  | 0, s, hs => by
      rw [validate_transition_loop, loop]
      simp [validate_transition_loop.body, usize_range_next_ge s 20#usize (by scalar_tac)]
  | n + 1, s, hs => by
      have hslt : s.val < (20#usize).val := by scalar_tac
      have hs20 : s.val < 20 := by omega
      obtain ⟨t, ht, hnext⟩ := usize_range_next_lt s 20#usize hslt
      have hrest := validate_transition_loop_ok a after index carry hc hcle hcanonA hcanonA1 hnc n t (by omega)
      rw [validate_transition_loop, loop]
      have hbody : validate_transition_loop.body a after index carry { start := s, «end» := 20#usize } =
          .ok (ControlFlow.cont { start := t, «end» := 20#usize }) := by
        unfold validate_transition_loop.body
        rw [hnext]; simp only [bind_ok]
        by_cases heq : s = carry
        · have hsc : s.val = carry.val := congrArg UScalar.val heq
          have hlt20 : carry < 20#usize := by rw [UScalar.lt_equiv]; scalar_tac
          simp [heq, hlt20]
        · have hsne : s.val ≠ R0P.digestCarry index.val := by
            intro h; exact heq (UScalar.val_eq_imp s carry (by omega))
          have ha1_idx : Array.index_usize after.next_frontier s = .ok (arrayAt after.next_frontier ⟨s.val, by scalar_tac⟩) := by
            simpa [arrayAt] using array_index_at after.next_frontier s (by scalar_tac)
          have ha_idx : Array.index_usize a s = .ok (arrayAt a ⟨s.val, by scalar_tac⟩) := by
            simpa [arrayAt] using array_index_at a s (by scalar_tac)
          have hnc_s := hnc ⟨s.val, hs20⟩ hsne
          have hempty := SemBFact_empty_root s
          rw [dif_pos (by omega : s.val < 21)] at hempty
          obtain ⟨er, her, hcan_er, hval_er⟩ := hempty
          have hstep : (do
              let (iter2, expected) ←
                if s < carry then do
                  let expected1 ← empty_root s
                  ok (({ start := t, «end» := 20#usize } : core.ops.range.Range Usize), expected1)
                else do
                  let i ← lift (UScalar.cast .U32 s)
                  let i1 ← lift (U64.wrapping_shr index i)
                  let i2 ← lift (i1 &&& 1#u64)
                  let a2 ← if i2 = 0#u64 then empty_root s else Array.index_usize a s
                  ok (({ start := t, «end» := 20#usize } : core.ops.range.Range Usize), a2)
              let a2 ← Array.index_usize after.next_frontier s
              let b ← core.array.equality.PartialEqArray.ne aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a2 expected
              if b then ok (ControlFlow.done (core.result.Result.Err PoolV1PairForestSemanticTerminalErrorV1.InvalidAppendTransition))
              else ok (ControlFlow.cont iter2)) =
              (.ok (ControlFlow.cont ({ start := t, «end» := 20#usize } : core.ops.range.Range Usize)) :
                Result (ControlFlow (core.ops.range.Range Usize)
                  (core.result.Result Unit PoolV1PairForestSemanticTerminalErrorV1))) := by
            by_cases hltc : s < carry
            · have hltc' : s.val < R0P.digestCarry index.val := by rw [UScalar.lt_equiv] at hltc; omega
              have hdig : arrayAt after.next_frontier ⟨s.val, by scalar_tac⟩ = er := by
                apply array_eq_of_arrayAt
                intro j
                have hj8 : j.val < 8 := by have := j.isLt; scalar_tac
                apply canon_m31_eq_of_embed _ _ (hcanonA1 _ j) (hcan_er j)
                have h1 := hnc_s ⟨j.val, hj8⟩
                rw [if_pos (Or.inl hltc')] at h1
                have h2 := emptyRoot_embed ⟨s.val, hs20⟩ er hval_er ⟨j.val, hj8⟩
                simpa [semanticDigest] using h1.trans h2.symm
              simp [hltc, her, ha1_idx, hdig, ne_self_m31]
            · have hltc' : ¬ s.val < R0P.digestCarry index.val := by rw [UScalar.lt_equiv] at hltc; omega
              by_cases hbit : (U64.wrapping_shr index (UScalar.cast .U32 s) &&& 1#u64) = 0#u64
              · have hbit' : (index.val / 2 ^ s.val) % 2 = 0 := (u64_shr_bit0 index s hs20).mp hbit
                have hdig : arrayAt after.next_frontier ⟨s.val, by scalar_tac⟩ = er := by
                  apply array_eq_of_arrayAt
                  intro j
                  have hj8 : j.val < 8 := by have := j.isLt; scalar_tac
                  apply canon_m31_eq_of_embed _ _ (hcanonA1 _ j) (hcan_er j)
                  have h1 := hnc_s ⟨j.val, hj8⟩
                  rw [if_pos (Or.inr hbit')] at h1
                  have h2 := emptyRoot_embed ⟨s.val, hs20⟩ er hval_er ⟨j.val, hj8⟩
                  simpa [semanticDigest] using h1.trans h2.symm
                simp [hltc, lift, hbit, her, ha1_idx, hdig, ne_self_m31]
              · have hbit' : ¬ (index.val / 2 ^ s.val) % 2 = 0 := fun h => hbit ((u64_shr_bit0 index s hs20).mpr h)
                have hdig : arrayAt after.next_frontier ⟨s.val, by scalar_tac⟩ = arrayAt a ⟨s.val, by scalar_tac⟩ := by
                  apply array_eq_of_arrayAt
                  intro j
                  have hj8 : j.val < 8 := by have := j.isLt; scalar_tac
                  apply canon_m31_eq_of_embed _ _ (hcanonA1 _ j) (hcanonA _ j)
                  have h1 := hnc_s ⟨j.val, hj8⟩
                  rw [if_neg (by tauto)] at h1
                  simpa [semanticDigest] using h1
                simp [hltc, lift, hbit, ha_idx, ha1_idx, hdig, ne_self_m31]
          simpa [heq] using hstep
      simp only [hbody, bind_ok]
      exact hrest

/-- Main W11 source transition theorem: the corrected wallet non-carry constraint
plus source snapshot provenance and frontier canonicity imply `validate_transition p = ok (Ok ())`. -/
theorem validate_transition_ok_of_nonCarry
    (p : SemanticPublic) (x : R0P.Public AspisR1.SemanticPublicWire.M31)
    (hpub : AspisR1.SpendDataMap.mapPublic Semantic.maskEmbed (Semantic.semanticPublic p) =
      AspisRefine.WideW1X.pubE x)
    (pc : TerminalW7.PubCanon p)
    (hprov : SourceTransitionProvenance p)
    (hnc : WalletW11.NonCarry x) :
    validate_transition p = .ok (.Ok ()) := by
  unfold validate_transition
  rw [hprov.pool_eq, ne_self_u8]; simp only [bind_ok, Bool.false_eq_true, ite_false]
  rw [hprov.domain_eq, ne_self_u8]; simp only [bind_ok, Bool.false_eq_true, ite_false]
  rw [hprov.seq_eq]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
  have hcap : aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY = .ok 1048576#u64 := by
    unfold aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY
    simp only [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH]
    rfl
  rw [hcap]; simp only [bind_ok]
  have hge : ¬ (p.transition.live_snapshot.next_pair_index ≥ 1048576#u64) := by
    have := hprov.idx_lt
    intro h
    have h1 : (1048576#u64 : U64).val ≤ p.transition.live_snapshot.next_pair_index.val := by
      simpa [UScalar.le_equiv] using h
    scalar_tac
  rw [if_neg hge]
  have hchk : U64.checked_add p.transition.live_snapshot.next_pair_index 1#u64 =
      some p.transition.candidate_afterstate.next_pair_index := by
    obtain ⟨v, hv, hvv⟩ := result_of_wp (U64.add_spec (x := p.transition.live_snapshot.next_pair_index) (y := 1#u64) (by have := hprov.idx_lt; scalar_tac))
    change Option.ofResult (p.transition.live_snapshot.next_pair_index + 1#u64) = _
    rw [hv]
    have hof : Option.ofResult (ok v) = some v := rfl
    rw [hof]
    congr 1
    apply UScalar.val_eq_imp
    rw [hvv, hprov.next_idx_eq]; simp
  rw [hchk]; simp only [lift, bind_ok, bne_self_eq_false, Bool.false_eq_true, ite_false]
  obtain ⟨carry, hcarry, hcle, hceq⟩ := SemBFact_bounded_append_carry p.transition.live_snapshot.next_pair_index
  rw [hcarry]; simp only [bind_ok]
  have hidx_eq : x.nextPairIndex = p.transition.live_snapshot.next_pair_index.val := by
    have := congrArg R0P.Public.nextPairIndex hpub
    exact this.symm
  refine validate_transition_loop_ok
    p.transition.live_snapshot.frontier p.transition.candidate_afterstate
    p.transition.live_snapshot.next_pair_index carry hceq hcle
    pc.2.2.2.2.1 pc.2.2.2.2.2.2.1 ?_ 20 0#usize (by scalar_tac)
  intro level hl j
  have hnf := congrFun (congrFun (congrArg R0P.Public.nextFrontier hpub) level) j
  have hsf := congrFun (congrFun (congrArg R0P.Public.snapshotFrontier hpub) level) j
  have hnc_l := congrFun (hnc level (by rwa [hidx_eq])) j
  have hbit_iff : R0P.digestBitZero x level ↔ (p.transition.live_snapshot.next_pair_index.val / 2 ^ level.val) % 2 = 0 := by
    simp [R0P.digestBitZero, hidx_eq, Nat.shiftRight_eq_div_pow]
  have h1 : maskEmbed (semanticDigest (arrayAt p.transition.candidate_afterstate.next_frontier ⟨level.val, by have := level.isLt; scalar_tac⟩) j) =
      AspisRefine.WideW1X.embed (x.nextFrontier level j) := hnf
  have h2 : maskEmbed (semanticDigest (arrayAt p.transition.live_snapshot.frontier ⟨level.val, by have := level.isLt; scalar_tac⟩) j) =
      AspisRefine.WideW1X.embed (x.snapshotFrontier level j) := hsf
  rw [h1, hnc_l]
  by_cases hcond : level.val < R0P.digestCarry p.transition.live_snapshot.next_pair_index.val ∨
      (p.transition.live_snapshot.next_pair_index.val / 2 ^ level.val) % 2 = 0
  · have hcond' : level.val < R0P.digestCarry x.nextPairIndex ∨ R0P.digestBitZero x level := by
      rw [hidx_eq, hbit_iff]; exact hcond
    rw [if_pos hcond', if_pos hcond]
  · have hcond' : ¬ (level.val < R0P.digestCarry x.nextPairIndex ∨ R0P.digestBitZero x level) := by
      rw [hidx_eq, hbit_iff]; exact hcond
    rw [if_neg hcond', if_neg hcond, h2]

#print axioms validate_transition_ok_of_nonCarry
end AspisRefine.TransitionW11
