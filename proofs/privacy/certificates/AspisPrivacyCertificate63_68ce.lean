import AspisPrivacyCertificate63_68cd

noncomputable section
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
attribute [local irreducible] sourceHash35 guarded33 sim62

/-- Matched native labels determine exactly the same within-run address
equality relation on Good/distinct endpoints. No cross-run byte-address or
answer equality is assumed. -/
theorem native_alias_transport68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128)
    (good_left_added : Good65 s0 store publish0 Dc67 x u)
    (good_right_added : Good65 s0 store publish0 Dc67 x v)
    (a b c d : (Occurrence33 × Bytes) × State)
    (a_read_added : a ∈ nativeHistory68 s0 store x u)
    (b_read_added : b ∈ nativeHistory68 s0 store x v)
    (c_read_added : c ∈ nativeHistory68 s0 store x u)
    (d_read_added : d ∈ nativeHistory68 s0 store x v)
    (ab_label_added : a.1.1 = b.1.1) (cd_label_added : c.1.1 = d.1.1) :
    a.1.2 = c.1.2 ↔ b.1.2 = d.1.2 := by
  by_cases same_added : a.1.1 = c.1.1
  · have ac_added := native_occurrence_unique68 (withCoins50 s0 (jointCoins62 u)) store
      (nativeHash68 s0 store x u) a c a_read_added c_read_added same_added
    have bd_added := native_occurrence_unique68 (withCoins50 s0 (jointCoins62 v)) store
      (nativeHash68 s0 store x v) b d b_read_added d_read_added
      (ab_label_added.symm.trans (same_added.trans cd_label_added))
    simp only [ac_added,bd_added,iff_self]
  · have different_right_added : b.1.1 ≠ d.1.1 := fun h =>
      same_added (ab_label_added.trans (h.trans cd_label_added.symm))
    rw [native_repeat_iff68 s0 store publish0 x u guard_added precheck_added c2width_added
      good_left_added a c a_read_added c_read_added same_added,
      native_repeat_iff68 s0 store publish0 x v guard_added precheck_added c2width_added
      good_right_added b d b_read_added d_read_added different_right_added,
      ab_label_added,cd_label_added]

/-- The address relation induced by native labels has exactly the two
properties consumed by the generic cache/producer transport. -/
theorem native_label_relation68 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s0).encodeC2 r hs i).length = 128)
    (good_left_added : Good65 s0 store publish0 Dc67 x u)
    (good_right_added : Good65 s0 store publish0 Dc67 x v) :
    let R := labelAddressRel68 (nativeHistory68 s0 store x u) (nativeHistory68 s0 store x v)
    (∀ a a' b b', R a a' → R b b' → (a = b ↔ a' = b')) ∧
      (∀ a a', R a a' → (a = s0.publicInput.pubBytes ↔ a' = s0.publicInput.pubBytes)) := by
  dsimp only
  constructor
  · intro a b c d ab_added cd_added
    obtain ⟨aa,ha,bb,hb,labels_ab_added,rfl,rfl⟩ := ab_added
    obtain ⟨cc,hc,dd,hd,labels_cd_added,rfl,rfl⟩ := cd_added
    exact native_alias_transport68 s0 store publish0 x u v guard_added precheck_added
      c2width_added good_left_added good_right_added aa bb cc dd ha hb hc hd labels_ab_added labels_cd_added
  · intro a b ab_added
    obtain ⟨aa,ha,bb,hb,labels_added,rfl,rfl⟩ := ab_added
    have left_shared_added : aa.1.2 = s0.publicInput.pubBytes ↔ (callSite36s aa.1.1).2 = .statement :=
      native_shared_iff68 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added aa ha
    have right_shared_added : bb.1.2 = s0.publicInput.pubBytes ↔ (callSite36s bb.1.1).2 = .statement :=
      native_shared_iff68 (withCoins50 s0 (jointCoins62 v)) store (cut38 store)
        (fun t => v (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added bb hb
    rw [left_shared_added,right_shared_added,labels_added]

#print axioms native_alias_transport68
#print axioms native_label_relation68
end PTOP.AspisPrivacyCertificate62
