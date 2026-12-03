import AspisBlitzRustConvW13Terminal

/-! STEP 1 (W14): `validate_transition_of_publicPre_and_consistent` — discharge
the pool, deployment, and `next_pair_index + 1` checks of
`validate_transition sp` from `PublicPre pub`, leaving `TransitionConsistent sp`
(`sequence = next_pair_index`, `next_pair_index < 1048576`, and the 20-level
`validate_transition_loop` frontier check). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustConvW14
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Join AspisRefine.Relation AspisRefine.Semantic
open AspisRefine.Semantic.BindValidation
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_forest_terminal
open aspis_statement.pool_v1.pair_tree_profile
open AspisBlitzRustConvW13

private theorem pair_capacity_eq : POOL_V1_PAIR_CAPACITY = .ok 1048576#u64 := by
  unfold POOL_V1_PAIR_CAPACITY POOL_V1_PAIR_TREE_DEPTH
  simp [HShiftLeft.hShiftLeft, ShiftLeft.shiftLeft, UScalar.shiftLeft, BitVec.shiftLeft]
  rfl

attribute [local instance] Classical.propDecidable

def TransitionFrontierConsistent (sp : SemanticPublic) : Prop :=
  ∀ carry : Usize,
    bounded_append_carry sp.transition.live_snapshot.next_pair_index = .ok carry →
    validate_transition_loop { start := 0#usize, «end» := 20#usize }
      sp.transition.live_snapshot.frontier
      sp.transition.candidate_afterstate.next_frontier
      sp.transition.live_snapshot.next_pair_index carry = .ok (.Ok ())

def TransitionConsistent (sp : SemanticPublic) : Prop :=
  sp.transition.live_snapshot.sequence = sp.transition.live_snapshot.next_pair_index ∧
  sp.transition.live_snapshot.next_pair_index.val < 1048576 ∧
  TransitionFrontierConsistent sp

private theorem byte_array_eq_of_ne_false {n : Usize} (a b : Array U8 n)
    (h : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = .ok false) : a = b := by
  change (do let eq ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b
             Result.ok (!eq)) = .ok false at h
  obtain ⟨eq, he, h⟩ := bind_ok_inv _ _ _ h
  have ht : eq = true := by cases eq <;> simp_all
  subst eq
  have he' : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8
      (Array.to_slice a) (Array.to_slice b) = .ok true := by
    simpa [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.to_slice] using he
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
    (Array.to_slice a) (Array.to_slice b) (by intro x y; simp)
  rw [he'] at hs
  have hab : Array.to_slice a = Array.to_slice b := by simpa using hs
  apply Aeneas.Std.Array.ext
  simpa [Array.to_slice, Slice.from_val] using congrArg Slice.val hab

private theorem byte_array_eq_of_ne_not_true {n : Usize} (a b : Array U8 n) (x : Bool)
    (h : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = .ok x)
    (hx : ¬ x = true) : a = b := by
  have he : x = false := by cases x <;> simp_all
  subst x
  exact byte_array_eq_of_ne_false a b h

private theorem list_allM_zip_refl_eq (l : List U8) :
    List.allM (fun x : U8 × U8 => Result.ok (decide (x.1.val = x.2.val))) (l.zip l) = .ok true := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.zip_cons_cons, List.allM, ih]

private theorem byte_array_ne_refl {n : Usize} (a : Array U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a a = .ok false := by
  have heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a = .ok true := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq,
      liftFun2, core.cmp.impls.PartialEqU8.ne, list_allM_zip_refl_eq]
  change (do let eq ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a
             Result.ok (!eq)) = .ok false
  rw [heq]
  simp

private theorem validate_transition_of_late
    (sp : SemanticPublic) (master : Array U8 32#usize)
    (hpool1 : sp.pool = master)
    (hpool2 : sp.transition.live_snapshot.pool = master)
    (hdep : sp.deployment_domain = sp.transition.live_snapshot.deployment_domain)
    (input output : Slice U8)
    (hlate : encode_pool_v1_pair_late_public_statement_v1 sp.transition input = .ok (.Ok (), output))
    (hcons : TransitionConsistent sp) :
    validate_transition sp = .ok (.Ok ()) := by
  have hparts :
      ∃ (o : Option U64) (b2 : Bool),
        lift (sp.transition.live_snapshot.next_pair_index.checked_add 1#u64) = .ok o ∧
        core.cmp.PartialEq.ne.trait_default
          (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64)
          o (some sp.transition.candidate_afterstate.next_pair_index) = .ok b2 ∧
        ¬ b2 = true := by
    unfold encode_pool_v1_pair_late_public_statement_v1 at hlate
    trace_success hlate
    all_goals exact ⟨_, _, by assumption, by assumption, by assumption⟩
  obtain ⟨o, b2, ho, hb2, hnb2⟩ := hparts
  have hlt := hcons.2.1
  have hge : ¬ (sp.transition.live_snapshot.next_pair_index ≥ 1048576#u64) := by scalar_tac
  obtain ⟨carry, hcarry, _⟩ := SemBFact_bounded_append_carry sp.transition.live_snapshot.next_pair_index
  unfold validate_transition
  rw [hpool1, hpool2, hdep, byte_array_ne_refl, byte_array_ne_refl, hcons.1]
  simp only [bind_ok, bne_self_eq_false, Bool.false_eq_true, ite_false, pair_capacity_eq, hge,
    ho, hb2, hnb2, hcarry]
  exact hcons.2.2 carry hcarry

theorem validate_transition_of_publicPre_and_consistent
    (pub : Join.Public) (hpre : PublicPre pub)
    (sp : SemanticPublic) (hsp : r0.Public.semantic pub = .ok sp)
    (hcons : TransitionConsistent sp) :
    validate_transition sp = .ok (.Ok ()) := by
  obtain ⟨s, hvalid, hsem⟩ := hpre
  cases s with
  | PrivateTransfer c p =>
    simp only [PoolV1PairForestTerminalStatementV1.semantic_public] at hsem
    have epub : pub = .Transfer p c.lane_transition := Result.ok_injective hsem.symm
    subst pub
    simp only [r0.Public.semantic, private_public] at hsp
    cases Result.ok_injective hsp
    unfold validate_pool_v1_pair_forest_terminal_statement_v1 at hvalid
    simp only [PoolV1PairForestTerminalStatementV1.common, statement_public_common, bind_ok] at hvalid
    have ⟨hpool1, hdep1, hpool2, input, output, hlate⟩ :
        p.pool = c.master_account ∧
        p.deployment_domain = c.lane_transition.live_snapshot.deployment_domain ∧
        c.lane_transition.live_snapshot.pool = c.master_account ∧
        ∃ input output, encode_pool_v1_pair_late_public_statement_v1 c.lane_transition input = .ok (.Ok (), output) := by
      trace_success hvalid
      all_goals
        exact ⟨byte_array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption),
               byte_array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption),
               byte_array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption),
               _, _, by assumption⟩
    exact validate_transition_of_late _ c.master_account hpool1 hpool2 hdep1 input output hlate hcons
  | Withdrawal c p =>
    simp only [PoolV1PairForestTerminalStatementV1.semantic_public] at hsem
    have epub : pub = .Withdrawal p c.lane_transition := Result.ok_injective hsem.symm
    subst pub
    simp only [r0.Public.semantic, withdrawal_public] at hsp
    cases Result.ok_injective hsp
    unfold validate_pool_v1_pair_forest_terminal_statement_v1 at hvalid
    simp only [PoolV1PairForestTerminalStatementV1.common, statement_public_common, bind_ok] at hvalid
    have ⟨hpool1, hdep1, hpool2, input, output, hlate⟩ :
        p.pool = c.master_account ∧
        p.deployment_domain = c.lane_transition.live_snapshot.deployment_domain ∧
        c.lane_transition.live_snapshot.pool = c.master_account ∧
        ∃ input output, encode_pool_v1_pair_late_public_statement_v1 c.lane_transition input = .ok (.Ok (), output) := by
      trace_success hvalid
      all_goals
        exact ⟨byte_array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption),
               byte_array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption),
               byte_array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption),
               _, _, by assumption⟩
    exact validate_transition_of_late _ c.master_account hpool1 hpool2 hdep1 input output hlate hcons

#check @validate_transition_of_publicPre_and_consistent
#print axioms validate_transition_of_publicPre_and_consistent
end AspisBlitzRustConvW14
end
