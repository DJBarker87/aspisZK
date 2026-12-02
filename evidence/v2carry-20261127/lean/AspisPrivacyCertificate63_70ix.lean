import AspisPrivacyCertificate63_70iw

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option linter.deprecated false
attribute [local irreducible] sim62 guarded33

/-- Exact full payload construction for the single chain induction; OPEN. -/
def PublishingPayloadStep70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Prop :=
  ∀ (x : ↥(AD57 s0 store) → State) (u v : J57 → State),
    Good65 s0 store publish0 Dc67 x u → Good65 s0 store publish0 Dc67 x v →
    classMap62 s0 store x u = classMap62 s0 store x v →
    (∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) →
    ∀ (k : Fin 8) (pubU pubV : Publication),
    (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pubU →
    (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pubV →
    let readerU := nativeReader62 (nativeHistory68 s0 store x u) k.val
    let readerV := nativeReader62 (nativeHistory68 s0 store x v) k.val
    let gameU : GamePublication := ⟨pubU,transcriptAnswersX readerU⟩
    let gameV : GamePublication := ⟨pubV,transcriptAnswersX readerV⟩
    let invariant := fun (t : Fin 115) =>
      ∃ (i : Fin 28423216) (a b : (Occurrence33 × Bytes) × State),
        (nativeHistory68 s0 store x u)[i.val]? = some a ∧
        (nativeHistory68 s0 store x v)[i.val]? = some b ∧
        a.1.1 = (k.val,transcriptCoordinateX t.val) ∧
        b.1.1 = (k.val,transcriptCoordinateX t.val) ∧
        a.1.2 = b.1.2 ∧
        Sum.inl i ∉ commonInventory69 s0 store publish0 x u ∧
        Sum.inl i ∉ commonInventory69 s0 store publish0 x v ∧ a.2 = b.2 ∧
        (a.1.2,a.2) ∈ transcriptReads10 s0.publicInput gameU ∧
        (b.1.2,b.2) ∈ transcriptReads10 s0.publicInput gameV
    ∀ (t : Fin 115), (∀ r, transcriptChainOrder70 r t → invariant r) →
      (if t.val = 0 then pubU.roots.1 = pubV.roots.1
       else if t.val ≤ 81 ∧ (t.val-1)%3 = 0 then
         semanticPayload10 gameU ((t.val-1)/3) = semanticPayload10 gameV ((t.val-1)/3)
       else if 83 ≤ t.val ∧ t.val ≤ 92 ∧ (t.val-83)%3 = 0 then
         gameU.payload10 ((t.val-83)/3+27) = gameV.payload10 ((t.val-83)/3+27)
       else if t.val = 95 then gameU.payload10 31 = gameV.payload10 31
       else True)


/-- Exact current nonroot record construction for the same induction; OPEN. -/
def PublishingRecordPayloadStep70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Prop :=
  ∀ (x : ↥(AD57 s0 store) → State) (u v : J57 → State),
    Good65 s0 store publish0 Dc67 x u → Good65 s0 store publish0 Dc67 x v →
    classMap62 s0 store x u = classMap62 s0 store x v →
    (∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) →
    ∀ (k : Fin 8) (pubU pubV : Publication),
    (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pubU →
    (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pubV →
    let readerU := nativeReader62 (nativeHistory68 s0 store x u) k.val
    let readerV := nativeReader62 (nativeHistory68 s0 store x v) k.val
    let gameU : GamePublication := ⟨pubU,transcriptAnswersX readerU⟩
    let gameV : GamePublication := ⟨pubV,transcriptAnswersX readerV⟩
    let invariant := fun (t : Fin 115) =>
      ∃ (i : Fin 28423216) (a b : (Occurrence33 × Bytes) × State),
        (nativeHistory68 s0 store x u)[i.val]? = some a ∧
        (nativeHistory68 s0 store x v)[i.val]? = some b ∧
        a.1.1 = (k.val,transcriptCoordinateX t.val) ∧
        b.1.1 = (k.val,transcriptCoordinateX t.val) ∧
        a.1.2 = b.1.2 ∧
        Sum.inl i ∉ commonInventory69 s0 store publish0 x u ∧
        Sum.inl i ∉ commonInventory69 s0 store publish0 x v ∧ a.2 = b.2 ∧
        (a.1.2,a.2) ∈ transcriptReads10 s0.publicInput gameU ∧
        (b.1.2,b.2) ∈ transcriptReads10 s0.publicInput gameV
    ∀ (t : Fin 115), (∀ r, transcriptChainOrder70 r t → invariant r) →
      (if t.val ≤ 81 ∧ (t.val-1)%3 = 0 ∧
          ((t.val-1)/3 = 14 ∨ (15 ≤ (t.val-1)/3 ∧ (t.val-1)/3 ≤ 26)) then
        gameU.payload10 ((t.val-1)/3) = gameV.payload10 ((t.val-1)/3)
       else if 83 ≤ t.val ∧ t.val ≤ 92 ∧ (t.val-83)%3 = 0 then
         gameU.payload10 ((t.val-83)/3+27) = gameV.payload10 ((t.val-83)/3+27)
       else if t.val = 95 then gameU.payload10 31 = gameV.payload10 31 else True)

/-- The remaining record step and the complete payload step have the SAME
native endpoints and SAME single-induction prefix. Both root payloads are
supplied internally; this equivalence adopts neither open proposition. -/
theorem publishing_payload_step_iff_records70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128) :
    PublishingPayloadStep70 s0 store publish0 ↔ PublishingRecordPayloadStep70 s0 store publish0 := by
  constructor
  · intro all_added x u v gu gv cl overlap k pu pv hu hv
    dsimp only
    intro t previous
    have payload := all_added x u v gu gv cl overlap k pu pv hu hv t previous
    by_cases rich : t.val ≤ 81 ∧ (t.val-1)%3 = 0 ∧
        ((t.val-1)/3 = 14 ∨ (15 ≤ (t.val-1)/3 ∧ (t.val-1)/3 ≤ 26))
    · rw [if_pos rich]
      have z : t.val ≠ 0 := by rcases rich.2.2 with h | h <;> omega
      rw [if_neg z,if_pos ⟨rich.1,rich.2.1⟩] at payload
      have r2 : (t.val-1)/3 ≠ 2 := by rcases rich.2.2 with h | h <;> omega
      simp only [semanticPayload10,if_neg r2] at payload
      split_ifs at payload <;> first | exact congrArg Prod.snd payload | (exfalso; rcases rich.2.2 with h | h <;> omega)
    · rw [if_neg rich]
      by_cases op : 83 ≤ t.val ∧ t.val ≤ 92 ∧ (t.val-83)%3 = 0
      · rw [if_pos op]
        simpa only [if_neg (show t.val ≠ 0 by omega),if_neg (show ¬(t.val ≤ 81 ∧ (t.val-1)%3 = 0) by omega),if_pos op] using payload
      · rw [if_neg op]
        by_cases scan : t.val = 95
        · rw [if_pos scan]
          simpa only [if_neg (show t.val ≠ 0 by omega),if_neg (show ¬(t.val ≤ 81 ∧ (t.val-1)%3 = 0) by omega),if_neg op,if_pos scan] using payload
        · exact if_neg scan ▸ True.intro
  · intro records_added x u v gu gv cl overlap k pu pv hu hv
    dsimp only
    intro t previous
    exact native_publishing_payload_step_of_records70 s0 store publish0 x u v
      guard_added c2width_added gu gv cl k pu pv hu hv overlap t
      (records_added x u v gu gv cl overlap k pu pv hu hv t previous)

#print axioms publishing_payload_step_iff_records70
end PTOP.AspisPrivacyCertificate62
