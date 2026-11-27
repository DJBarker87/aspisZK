import AspisPrivacyCertificate63_70jc
import AspisPrivacyCertificate63_70ix

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeChallenge40P PTOP.ComposeArithmetic27P PTOP.ComposeObligations26P PTOP.ComposeArithmetic23P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option linter.deprecated false
attribute [local irreducible] sim62 guarded33

/-- OPEN residual for the same single chain invariant: no row14 premise. -/
def PublishingLaterRecordPayloadStep70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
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
      ∃ (i : Fin 28427056) (a b : (Occurrence33 × Bytes) × State),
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
          (15 ≤ (t.val-1)/3 ∧ (t.val-1)/3 ≤ 26) then
        gameU.payload10 ((t.val-1)/3) = gameV.payload10 ((t.val-1)/3)
       else if 83 ≤ t.val ∧ t.val ≤ 92 ∧ (t.val-83)%3 = 0 then
         gameU.payload10 ((t.val-83)/3+27) = gameV.payload10 ((t.val-83)/3+27)
       else if t.val = 95 then gameU.payload10 31 = gameV.payload10 31 else True)

/-- ONE payload step over ALL positions. Both roots/defaults and row14 are
supplied internally. The explicit later_records_added remains OPEN for rows
15 through 31; no stability or future answer equality is assumed. -/
theorem publishing_payload_step_of_late_records70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (later_records_added : PublishingLaterRecordPayloadStep70 s0 store publish0) :
    PublishingPayloadStep70 s0 store publish0 := by
  apply (publishing_payload_step_iff_records70 s0 store publish0 guard_added c2width_added).mpr
  intro x u v gu gv cl overlap k pu pv hu hv
  dsimp only
  intro t previous
  by_cases rich : t.val ≤ 81 ∧ (t.val-1)%3 = 0 ∧
      ((t.val-1)/3 = 14 ∨ (15 ≤ (t.val-1)/3 ∧ (t.val-1)/3 ≤ 26))
  · rw [if_pos rich]
    by_cases first : (t.val-1)/3 = 14
    · have current : t.val = 43 := by omega
      let HU := nativeHash68 s0 store x u
      let HV := nativeHash68 s0 store x v
      let sU := withCoins50 s0 (jointCoins62 u)
      let sV := withCoins50 s0 (jointCoins62 v)
      obtain ⟨precheck,targetU,reachedU,⟨qU⟩⟩ := native_published_stage63 sU store HU k.val pu hu
      obtain ⟨_,targetV,reachedV,⟨qV⟩⟩ := native_published_stage63 sV store HV k.val pv hv
      have ready := native_publishing_callback_inputs70 s0 store publish0 x u v guard_added c2width_added
        gu gv cl k pu pv hu hv overlap targetU targetV reachedU reachedV qU qV
      have past (r : Fin 115) (hr : r.val < t.val) :
          nativeReader62 (nativeHistory68 s0 store x u) k.val (transcriptCoordinateX r.val).1 (transcriptCoordinateX r.val).2 =
          nativeReader62 (nativeHistory68 s0 store x v) k.val (transcriptCoordinateX r.val).1 (transcriptCoordinateX r.val).2 := by
        obtain ⟨i,a,b,ia,ib,la,lb,_,_,_,eq,_,_⟩ := previous r hr
        have va := nativeReader_index70 s0 store x u i.val a ia
        have vb := nativeReader_index70 s0 store x v i.val b ib
        have labsA := congrArg (fun z : Occurrence33 => (z.1,z.2.1,z.2.2)) la
        have labsB := congrArg (fun z : Occurrence33 => (z.1,z.2.1,z.2.2)) lb
        simp only [Prod.mk.injEq] at labsA labsB
        rw [labsA.1,labsA.2.1,labsA.2.2] at va
        rw [labsB.1,labsB.2.1,labsB.2.2] at vb
        exact va.trans (eq.trans vb.symm)
      have slotPair (r : Fin 115) (hr : r.val < t.val) (b : Block33) (j : Nat)
          (coord : transcriptCoordinateX r.val = (b,j))
          (block : b = .prefixTranscript ∨ b = .arithmetic ∨ b = .opening)
          (eU eV : Bytes × State)
          (slotU : (nativeAfterBlock36s HU sU k.val targetU b)[j]? = some eU)
          (slotV : (nativeAfterBlock36s HV sV k.val targetV b)[j]? = some eV) : eU.2 = eV.2 := by
        have vu := native_slot_value63 HU sU store precheck k.val targetU reachedU b block j eU slotU
        have vv := native_slot_value63 HV sV store precheck k.val targetV reachedV b block j eV slotV
        have p := past r hr
        rw [coord] at p
        exact vu.symm.trans (p.trans vv)
      obtain ⟨⟨a0,b0,read0,l0,_⟩,⟨a1,b1,read1,c0,_⟩,laterU,lenU⟩ := prefix_slots40 HU sU k.val targetU pu qU
      obtain ⟨⟨a2,b2,read2,l1,_⟩,⟨a3,b3,read3,c1,_⟩,laterV,lenV⟩ := prefix_slots40 HV sV k.val targetV pv qV
      have lam : qU.sem.lambda = qV.sem.lambda := by
        rw [l0,l1]
        apply congrArg Semantic.sample
        exact slotPair ⟨2,by omega⟩ (by change 2 < t.val; omega) .prefixTranscript (A40+1)
          (by simp [transcriptCoordinateX,posPrefix40,A40_eq]) (Or.inl rfl) (a0,b0) (a2,b2) read0 read2
      have chi : qU.sem.chi = qV.sem.chi := by
        rw [c0,c1]
        apply congrArg Semantic.sample
        exact slotPair ⟨5,by omega⟩ (by change 5 < t.val; omega) .prefixTranscript (A40+4)
          (by simp [transcriptCoordinateX,posPrefix40,A40_eq]) (Or.inl rfl) (a1,b1) (a3,b3) read1 read3
      have helper (H : Hash) (s : CallInputs21 C D) (st : Store) (p : Publication)
          (q : Stage27 H (attemptInput27 H s k.val st) (attemptData7 (backbone21 s).data k.val st) p) :
          ∃ raw, s.helper q.sem.lambda q.sem.chi = .ok raw ∧
            Semantic.applyPadding (s.padding (restrictReady21 q.ready)) raw = .ok q.sem.helper := by
        have semantic := q.semantic
        change (eval H (semanticCode _ _ _ _ _ _ _ _ _ _ _)).2.outcome = .success q.sem at semantic
        obtain ⟨raw,hraw,hpad⟩ := semantic_helper_data27 _ _ _ _ _ _ _ _ _ _ _ _ _ semantic
        rw [attempt_padding27 H s k.val st q.ready q.accepted] at hpad
        exact ⟨raw,hraw,hpad⟩
      obtain ⟨rawU,hrawU,hpadU⟩ := helper HU sU targetU pu qU
      obtain ⟨rawV,hrawV,hpadV⟩ := helper HV sV targetV pv qV
      have raw : rawU = rawV := by
        change s0.helper qU.sem.lambda qU.sem.chi = .ok rawU at hrawU
        change s0.helper qV.sem.lambda qV.sem.chi = .ok rawV at hrawV
        rw [lam,chi,hrawV] at hrawU
        exact Except.ok.inj hrawU.symm
      have padded : qU.sem.helper = qV.sem.helper := by
        change Semantic.applyPadding (s0.padding (restrictReady21 qU.ready)) rawU = .ok qU.sem.helper at hpadU
        change Semantic.applyPadding (s0.padding (restrictReady21 qV.ready)) rawV = .ok qV.sem.helper at hpadV
        rw [ready,raw,hpadV] at hpadU
        exact Except.ok.inj hpadU.symm
      have payload (H : Hash) (s : CallInputs21 C D) (st : Store) (p : Publication)
          (q : Stage27 H (attemptInput27 H s k.val st) (attemptData7 (backbone21 s).data k.val st) p) :
          recordPayload23 p 14 = Semantic.wide (s.maskSum (restrictReady21 q.ready) q.sem.helper) := by
        exact (congrArg (fun p => recordPayload23 p 14) q.publication).trans
          (assembled_row14_26 _ _ _ _ (six_row14_bytes26 H _ _ q.ready q.sem q.accepted q.semantic))
      have payU := payload HU sU targetU pu qU
      have payV := payload HV sV targetV pv qV
      rw [first]
      change recordPayload23 pu 14 = recordPayload23 pv 14
      rw [payU,payV]
      change Semantic.wide (s0.maskSum (restrictReady21 qU.ready) qU.sem.helper) =
        Semantic.wide (s0.maskSum (restrictReady21 qV.ready) qV.sem.helper)
      rw [ready,padded]
    · have late : 15 ≤ (t.val-1)/3 ∧ (t.val-1)/3 ≤ 26 := rich.2.2.resolve_left first
      have h := later_records_added x u v gu gv cl overlap k pu pv hu hv t previous
      have lateCase : t.val ≤ 81 ∧ (t.val-1)%3 = 0 ∧ (15 ≤ (t.val-1)/3 ∧ (t.val-1)/3 ≤ 26) := ⟨rich.1,rich.2.1,late⟩
      simpa only [if_pos lateCase] using h
  · rw [if_neg rich]
    have noLate : ¬(t.val ≤ 81 ∧ (t.val-1)%3 = 0 ∧ (15 ≤ (t.val-1)/3 ∧ (t.val-1)/3 ≤ 26)) :=
      fun h => rich ⟨h.1,h.2.1,Or.inr h.2.2⟩
    have h := later_records_added x u v gu gv cl overlap k pu pv hu hv t previous
    simpa only [if_neg noLate] using h

#print axioms publishing_payload_step_of_late_records70
end PTOP.AspisPrivacyCertificate62
