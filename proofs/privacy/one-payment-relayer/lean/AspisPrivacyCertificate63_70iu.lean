import AspisPrivacyCertificate63_70ir
import AspisPrivacyCertificate63_70is
import AspisPrivacyCertificate63_70hq
import AspisPrivacyCertificate63_69be
import AspisPrivacyCertificate63_70hw

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] attempt33 guarded33

/-- Paired rejected-attempt step. Only the induction's PRIOR prefix equality
is used; sampler lengths, material entries and segment attachments are supplied. -/
theorem native_rejected_length_step70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat), ((backbone21 s0).encodeC2 r hs j).length = 128)
    (goodU_added : Good65 s0 store publish0 Dc67 x u) (goodV_added : Good65 s0 store publish0 Dc67 x v)
    (k : Nat) (targetU targetV : Store) (why : Refusal21)
    (reachU_added : Reached35 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 8 0 store k targetU)
    (reachV_added : Reached35 (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) 8 0 store k targetV)
    (refusedU_added : (eval (nativeHash68 s0 store x u) (attemptCode21 (withCoins50 s0 (jointCoins62 u)) k targetU)).2.outcome = .refused why)
    (refusedV_added : (eval (nativeHash68 s0 store x v) (attemptCode21 (withCoins50 s0 (jointCoins62 v)) k targetV)).2.outcome = .refused why)
    (prior_added : retryPrefixLength70 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 0 store k =
      retryPrefixLength70 (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) 0 store k)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u → j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    (eval (nativeLabelHash36s (nativeHash68 s0 store x u)) (attempt33 (withCoins50 s0 (jointCoins62 u)) k targetU)).1.length =
      (eval (nativeLabelHash36s (nativeHash68 s0 store x v)) (attempt33 (withCoins50 s0 (jointCoins62 v)) k targetV)).1.length := by
  let HU := nativeHash68 s0 store x u
  let HV := nativeHash68 s0 store x v
  let sU := withCoins50 s0 (jointCoins62 u)
  let sV := withCoins50 s0 (jointCoins62 v)
  obtain ⟨entryU⟩ := (attempt_material_iff69 HU sU k targetU).mpr (by rw [refusedU_added]; exact ⟨(by intro h; cases h),(by intro h; cases h),(by intro h; cases h)⟩)
  obtain ⟨entryV⟩ := (attempt_material_iff69 HV sV k targetV).mpr (by rw [refusedV_added]; exact ⟨(by intro h; cases h),(by intro h; cases h),(by intro h; cases h)⟩)
  obtain ⟨beforeU,afterU,countU,segmentU⟩ := native_reached_retry_prefix70 s0 store x u k targetU precheck_added reachU_added
  obtain ⟨beforeV,afterV,countV,segmentV⟩ := native_reached_retry_prefix70 s0 store x v k targetV precheck_added reachV_added
  rw [labelled_attempt_reads36s] at segmentU segmentV
  have preU : nativeHistory68 s0 store x u = beforeU ++
      (eval (nativeLabelHash36s HU) (labelledPrelude36s sU k targetU)).1 ++
      ((eval (nativeLabelHash36s HU) (labelledAfter36s HU sU k targetU)).1 ++ afterU) := by
    simpa only [List.append_assoc] using segmentU
  have preV : nativeHistory68 s0 store x v = beforeV ++
      (eval (nativeLabelHash36s HV) (labelledPrelude36s sV k targetV)).1 ++
      ((eval (nativeLabelHash36s HV) (labelledAfter36s HV sV k targetV)).1 ++ afterV) := by
    simpa only [List.append_assoc] using segmentV
  have samePre := native_entered_prelude_length70 s0 store publish0 x u v guard_added precheck_added c2width_added
    goodU_added goodV_added k k targetU targetV entryU entryV beforeU _ beforeV _ preU preV
    (countU.trans (prior_added.trans countV.symm)) overlap_added
  rw [native_refused_length70 HU sU k targetU why refusedU_added,
    native_refused_length70 HV sV k targetV why refusedV_added,samePre]

/-- Paired retry-prefix induction on two ORIGINAL Good runs. No class-only
attempt-length function or offset/length supplier is a premise. -/
theorem native_retry_prefix_length70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat), ((backbone21 s0).encodeC2 r hs j).length = 128)
    (goodU_added : Good65 s0 store publish0 Dc67 x u) (goodV_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (k : Fin 8) (targetU targetV : Store)
    (reachU_added : Reached35 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 8 0 store k.val targetU)
    (reachV_added : Reached35 (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) 8 0 store k.val targetV)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u → j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    retryPrefixLength70 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 0 store k.val =
      retryPrefixLength70 (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) 0 store k.val := by
  let HU := nativeHash68 s0 store x u
  let HV := nativeHash68 s0 store x v
  let sU := withCoins50 s0 (jointCoins62 u)
  let sV := withCoins50 s0 (jointCoins62 v)
  obtain ⟨m,hm,priorU⟩ := reached_refusedPrefix70 HU sU 8 0 store k.val targetU reachU_added
  obtain ⟨n,hn,priorV⟩ := reached_refusedPrefix70 HV sV 8 0 store k.val targetV reachV_added
  have mk : m = k.val := by omega
  have nk : n = k.val := by omega
  subst m
  subst n
  have induction_result : ∀ j, j ≤ k.val → retryPrefixLength70 HU sU 0 store j = retryPrefixLength70 HV sV 0 store j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro bound
      have less : j < k.val := by omega
      have prefixU : refusedPrefix21 HU sU 0 store j := fun i hi => priorU i (by omega)
      have prefixV : refusedPrefix21 HV sV 0 store j := fun i hi => priorV i (by omega)
      have ru := prefix_reached70 HU sU 8 0 store j (by omega) prefixU
      have rv := prefix_reached70 HV sV 8 0 store j (by omega) prefixV
      simp only [Nat.zero_add] at ru rv
      obtain ⟨why,refU⟩ := priorU j less
      have refUactual : (eval HU (attemptCode21 sU j (threadedStore21 HU sU 0 store j))).2.outcome = .refused why := by
        simpa only [candidate21,attemptAnswers21,Nat.zero_add] using refU
      have tag := native_reached_tag_same70 s0 store x u v precheck_added class_added j _ _ ru rv
      have refV : (eval HV (attemptCode21 sV j (threadedStore21 HV sV 0 store j))).2.outcome = .refused why := by
        change pathClass21 (eval HU (attemptCode21 sU j (threadedStore21 HU sU 0 store j))).2.outcome =
          pathClass21 (eval HV (attemptCode21 sV j (threadedStore21 HV sV 0 store j))).2.outcome at tag
        rw [refUactual] at tag
        cases ho : (eval HV (attemptCode21 sV j (threadedStore21 HV sV 0 store j))).2.outcome <;>
          simp only [pathClass21,ho,Sum.inl.injEq,reduceCtorEq] at tag
        exact congrArg AttemptOutcome21.refused tag.symm
      have previous := ih (by omega)
      have same := native_rejected_length_step70 s0 store publish0 x u v guard_added precheck_added c2width_added
        goodU_added goodV_added j _ _ why ru rv refUactual refV previous overlap_added
      rw [retryPrefix_succ70,retryPrefix_succ70]
      simpa only [Nat.zero_add,previous] using congrArg (fun n => retryPrefixLength70 HV sV 0 store j + n) same
  exact induction_result k.val (by omega)

/-- The question of this pass: two Good same-class overlapping endpoints
cannot have different physical lengths at a reached rejected attempt. -/
theorem no_good_cell_rejected_length_difference70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat), ((backbone21 s0).encodeC2 r hs j).length = 128)
    (goodU_added : Good65 s0 store publish0 Dc67 x u) (goodV_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (k : Fin 8) (targetU targetV : Store) (why : Refusal21)
    (reachU_added : Reached35 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 8 0 store k.val targetU)
    (reachV_added : Reached35 (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) 8 0 store k.val targetV)
    (refusedU_added : (eval (nativeHash68 s0 store x u) (attemptCode21 (withCoins50 s0 (jointCoins62 u)) k.val targetU)).2.outcome = .refused why)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u → j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    (eval (nativeLabelHash36s (nativeHash68 s0 store x u)) (attempt33 (withCoins50 s0 (jointCoins62 u)) k.val targetU)).1.length =
      (eval (nativeLabelHash36s (nativeHash68 s0 store x v)) (attempt33 (withCoins50 s0 (jointCoins62 v)) k.val targetV)).1.length := by
  have tag := native_reached_tag_same70 s0 store x u v precheck_added class_added k.val targetU targetV reachU_added reachV_added
  have refV : (eval (nativeHash68 s0 store x v) (attemptCode21 (withCoins50 s0 (jointCoins62 v)) k.val targetV)).2.outcome = .refused why := by
    rw [refusedU_added] at tag
    cases ho : (eval (nativeHash68 s0 store x v) (attemptCode21 (withCoins50 s0 (jointCoins62 v)) k.val targetV)).2.outcome <;>
      simp only [pathClass21,ho,Sum.inl.injEq,reduceCtorEq] at tag
    exact congrArg AttemptOutcome21.refused tag.symm
  exact native_rejected_length_step70 s0 store publish0 x u v guard_added precheck_added c2width_added goodU_added goodV_added
    k.val targetU targetV why reachU_added reachV_added refusedU_added refV
    (native_retry_prefix_length70 s0 store publish0 x u v guard_added precheck_added c2width_added goodU_added goodV_added
      class_added k targetU targetV reachU_added reachV_added overlap_added) overlap_added

/-- Exact publishing-prefix specialization: reachability and public precheck
are derived from the two actual publishing outcomes. -/
theorem native_publishing_retry_prefix70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (goodU_added : Good65 s0 store publish0 Dc67 x u)
    (goodV_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (k : Fin 8) (pubU pubV : Publication)
    (publishedU_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pubU)
    (publishedV_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pubV)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    : retryPrefixLength70 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 0 store k.val =
      retryPrefixLength70 (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) 0 store k.val := by
  obtain ⟨precheck,targetU,reachU,stageU⟩ := native_published_stage63
    (withCoins50 s0 (jointCoins62 u)) store (nativeHash68 s0 store x u) k.val pubU publishedU_added
  obtain ⟨_,targetV,reachV,stageV⟩ := native_published_stage63
    (withCoins50 s0 (jointCoins62 v)) store (nativeHash68 s0 store x v) k.val pubV publishedV_added
  exact native_retry_prefix_length70 s0 store publish0 x u v guard_added precheck c2width_added
    goodU_added goodV_added class_added k targetU targetV reachU reachV overlap_added

/-- All 115 published chain sites align physically, with no added retry or
entry-offset premise. Byte-address and output equality remain separate. -/
theorem native_publishing_chain_alignment70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (goodU_added : Good65 s0 store publish0 Dc67 x u)
    (goodV_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (k : Fin 8) (pubU pubV : Publication)
    (publishedU_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pubU)
    (publishedV_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pubV)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    : ∀ t : Fin 115, ∃ (i : Fin 28423216) (a b : (Occurrence33 × Bytes) × State),
      (nativeHistory68 s0 store x u)[i.val]? = some a ∧
      (nativeHistory68 s0 store x v)[i.val]? = some b ∧
      a.1.1 = (k.val,PTOP.ComposeReplayX.transcriptCoordinateX t.val) ∧ b.1.1 = (k.val,PTOP.ComposeReplayX.transcriptCoordinateX t.val) :=
  native_retry_length_chain_alignment70 s0 store publish0 x u v guard_added c2width_added
    goodU_added goodV_added k pubU pubV publishedU_added publishedV_added overlap_added
    (native_publishing_retry_prefix70 s0 store publish0 x u v guard_added c2width_added
      goodU_added goodV_added class_added k pubU pubV publishedU_added publishedV_added overlap_added)

#print axioms native_rejected_length_step70
#print axioms native_retry_prefix_length70
#print axioms no_good_cell_rejected_length_difference70
#print axioms native_publishing_retry_prefix70
#print axioms native_publishing_chain_alignment70
end PTOP.AspisPrivacyCertificate62
