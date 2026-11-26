import AspisPrivacyCertificate63_68b

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Pure nonce core: only the eight reached attempt coordinates matter. -/
theorem distinct_input_nonce68 {C D : Type} (s0 : CallInputs21 C D) (u : J57 → State)
    (distinct_added : NonceDistinct65 (jointCoins62 u)) (i j : Nat)
    (range_i_added : i < 8) (range_j_added : j < 8)
    (nonce_equal_added : ((withCoins50 s0 (jointCoins62 u)).data i).coins.1 =
      ((withCoins50 s0 (jointCoins62 u)).data j).coins.1) : i = j := by
  have ni := withCoins_coins_nat50 s0 (jointCoins62 u) i range_i_added
  have nj := withCoins_coins_nat50 s0 (jointCoins62 u) j range_j_added
  rw [ni,nj] at nonce_equal_added
  have indices : (⟨i,range_i_added⟩ : Fin 8) = ⟨j,range_j_added⟩ := by
    by_contra different_added
    exact distinct_added _ _ different_added nonce_equal_added
  exact congrArg Fin.val indices

/-- Whole Kind35 census core, through the existing native history separation.
Every equal-address pair on G_distinct has one semantic (attempt,site), or
both sites are shared statements. This does NOT yet assert the universal
same-site address-term identity needed to call a pair structural. -/
theorem distinct_history_sites68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (a b : (Occurrence33 × Bytes) × State)
    (left_read_added : a ∈ (eval (nativeLabelHash36s
      (sourceHash35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).1)
    (right_read_added : b ∈ (eval (nativeLabelHash36s
      (sourceHash35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).1)
    (address_equal_added : a.1.2 = b.1.2) :
    callSite36s a.1.1 = callSite36s b.1.1 ∨
      (callSite36s a.1.1).2 = .statement ∧ (callSite36s b.1.1).2 = .statement := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := sourceHash35 s store (cut38 store) (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))
  have intended_added := source_whole_history_hit36s s store (cut38 store)
    (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added
    (good_source_safe65 s0 store publish0 Dc67 x u good_added)
    a b left_read_added right_read_added address_equal_added
  rcases intended_added with same_added | shared_added | precommit_added
  · exact Or.inl same_added
  · exact Or.inr shared_added
  · have range_a_added := (eval_all33 _ (guarded33 s store) (nativeLabelHash36s H)
        (guarded_range33 s store).1 a left_read_added).2
    have range_b_added := (eval_all33 _ (guarded33 s store) (nativeLabelHash36s H)
        (guarded_range33 s store).1 b right_read_added).2
    have attempt_equal_added := distinct_input_nonce68 s0 u good_added.2 _ _
      range_a_added range_b_added precommit_added.2.2
    exact Or.inl (Prod.ext attempt_equal_added (precommit_added.1.trans precommit_added.2.1.symm))

/-- The known binding reread has identical symbolic operands for EVERY
point of an arbitrary parameter space, with no good-set hypothesis. -/
theorem salts_binding_structural68 {Z : Type} (H : Z → Hash) (ctx : Z → Context)
    (seed : Z → State) (tag : Z → Fin 256) (i j : Nat) (rest : List Nat) :
    ∀ z, ((eval (H z) (saltsCode (ctx z) (seed z) (tag z) (i :: j :: rest))).1[0]?).map Prod.fst =
      ((eval (H z) (saltsCode (ctx z) (seed z) (tag z) (i :: j :: rest))).1[2]?).map Prod.fst := by
  intro z
  rw [(salt_binding_repeat67 (H z) (ctx z) (seed z) (tag z) i j rest).1,
    (salt_binding_repeat67 (H z) (ctx z) (seed z) (tag z) i j rest).2]

#print axioms distinct_input_nonce68
#print axioms distinct_history_sites68
#print axioms salts_binding_structural68
end PTOP.AspisPrivacyCertificate62
