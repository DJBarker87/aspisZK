import AspisRRBlitzAll4Seg

/-! Fourth integration: third-wave transcript routing for an arbitrary publication type.
The campaign's journal carries full publications; the verifier sees `toIn pub`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzAll4
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame AspisRR.RealDelivered
open AspisRR.RealAssemble AspisRR.RealAssembleFinal AspisRR.RealKSBridge AspisRR.RealReuse AspisRR.RealReuseKS
open AspisRR.BlitzB2aW2 AspisRR.BlitzB2aW3 AspisRR.BlitzB2a
open AspisRR.BlitzBoundary (mapProg extPub)
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisR1.OraclePortStoredExperimentC4
open AspisR1.BinCombinedMerkleCollision
open AspisRR.RealCaseR (Req ValidReq kernelC)
attribute [local instance] Classical.propDecidable

section Third
variable {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
variable (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (toIn : Publication → Input)
variable (C : Campaign Pub Witness Request Publication Bytes State Ctx) (cls : Classification Bytes)

/-- The bounded exposed grammar, indexed by the verifier input of the exposing publication. -/
def ExposedFrames40Pub : Prop :=
  ∀ pub q, q ∈ RP.exposed pub → cls .transcript q → TranscriptFrame40 (toIn pub).statement q

/-- Same text as the Input-level `FixedShownTargetCover`, for a rich publication type. -/
def FixedShownTargetCoverP
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx) (cls : Classification Bytes)
    (tgt : Draw Secrets Bytes State Seed → List State) : Prop :=
  ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
    ParsedTargetCover (fun q => ∃ k, ShownBy RP (simJournal RP E ctx C {d with oracle := H}) k q ∧
      cls .transcript q) (tgt d)

theorem new_initial_not_shown_pub
    (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40Pub RP toIn cls)
    (J : List (Entry Pub Request Publication Bytes State Ctx ⊕ Aux Bytes State))
    (c : Coins) (pos j : Nat) (pub : Publication)
    (failure : FailAtC RP V RelS (extPub toIn D c) J pos j pub) (root : State) :
    ¬ ∃ k, ShownBy RP J k (AspisRR.Fixed.semanticStartAddress (toIn pub).statement root) ∧
      cls .transcript (AspisRR.Fixed.semanticStartAddress (toIn pub).statement root) := by
  rintro ⟨k,⟨shown,delivered,exposed⟩,kind⟩
  have eq := initial_contact_binds (toIn pub).statement (toIn shown).statement root
    (frame40_frame _ _ (frames shown _ exposed kind))
  obtain ⟨_,s,hs,fresh,_⟩ := failure
  apply fresh
  rw [deliveredBook_visible]
  apply List.mem_filterMap.mpr
  refine ⟨RP.base.publicationStatement shown,?_,?_⟩
  · exact List.mem_filterMap.mpr ⟨.event (.replyReturned k (some shown) true),delivered,rfl⟩
  · rw [hstmt pub] at hs
    rw [hstmt shown]
    rw [← parser (toIn pub).statement (toIn shown).statement eq]
    exact hs

theorem new_frontier_uncovered_pub
    (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40Pub RP toIn cls)
    (J : List (Entry Pub Request Publication Bytes State Ctx ⊕ Aux Bytes State))
    (c : Coins) (pos j : Nat) (pub : Publication) (H : Bytes → State)
    (ps : List (Bytes × State × Nat)) (q : Bytes)
    (failure : FailAtC RP V RelS (extPub toIn D c) J pos j pub)
    (point : ∃ k, ShownBy RP J k q ∧ cls .transcript q)
    (frontier : Frontier D H ps (toIn pub) (fun a => ∃ k, ShownBy RP J k a ∧ cls .transcript a) q) :
    q ∉ (rowsLog D (effective ps H) (toIn pub)).map Prod.fst ∨
      UncoveredRow D H ps (toIn pub) (fun a => ∃ k, ShownBy RP J k a ∧ cls .transcript a) := by
  rcases frontier with terminal | ⟨root,eq⟩ | ⟨a,u,ha,hp,⟨root,eq⟩ | hn⟩
  · exact Or.inl terminal
  · exact (new_initial_not_shown_pub RP V D toIn cls hstmt parser frames J c pos j pub failure root (eq ▸ point)).elim
  · refine Or.inr ⟨a,u,ha,hp,?_⟩
    intro h
    exact new_initial_not_shown_pub RP V D toIn cls hstmt parser frames J c pos j pub failure root (eq ▸ h)
  · exact Or.inr ⟨a,u,ha,hp,hn⟩

theorem third_wave_transcript_split_pub
    (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40Pub RP toIn cls)
    (classified : ProviderClassified cls RP)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (pad : Input) (k : Nat)
    (budget : subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k)
    (T : List State)
    (cover : ParsedTargetCover
      (fun q => ∃ owner, ShownBy RP (simJournal RP E ctx C {d with oracle := H}) owner q ∧ cls .transcript q) T)
    (c : Coins)
    (failure : ShownKindFailureC RP V RelS (extPub toIn D c) cls .transcript
      (simJournal RP E ctx C {d with oracle := H})) :
    TargetHit T (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] [])) ∨
    HiddenPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C {d with oracle := H}) ∨
    ShownKindFailureC RP V RelS (extPub toIn D c) cls .head (simJournal RP E ctx C {d with oracle := H}) ∨
    ShownKindFailureC RP V RelS (extPub toIn D c) cls .root (simJournal RP E ctx C {d with oracle := H}) := by
  let J := simJournal RP E ctx C {d with oracle := H}
  change ShownKindFailureC RP V RelS (extPub toIn D c) cls .transcript J at failure
  obtain ⟨pos,j,pub,hf,q,owner,hp,hs,ht⟩ := failure
  obtain ⟨ps,segment⟩ := simJournal_segment_pub D toIn RP E ctx hver C {d with oracle := H} pos j pub hf.1
  have raw := rawJournalEmbedding_ks_pub RP E ctx D toIn hver C d H pad k pos j pub hf.1 budget
  obtain ⟨accepted,read,embed⟩ := segment_model_receipt_pub RP.base D toIn H J pos j pub ps q owner _ segment hf.1 hp raw
  rcases shown_contact_frontier D H ps (toIn pub) _ accepted embed _ T cover q ⟨owner,hs,ht⟩ with front | hit
  · rcases new_frontier_uncovered_pub RP V D toIn cls hstmt parser frames
      J c pos j pub H ps q hf ⟨owner,hs,ht⟩ front with terminal | uncovered
    · obtain ⟨shown,_,exposed⟩ := hs
      exact (terminal (frame40_read_is_row D (effective ps H) (toIn pub) q read (toIn shown).statement
        (frames shown q exposed ht))).elim
    · obtain ⟨a,u,ha,hpatched,huncovered⟩ := uncovered
      have har : a ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst := by
        obtain ⟨tail,he⟩ := verifier_rows_split D (effective ps H) (toIn pub)
        rw [he]
        exact List.mem_map.mpr ⟨(a,u),List.mem_append_left _ ha,rfl⟩
      cases hfind : findPatch ps a with
      | none => exact (hpatched hfind).elim
      | some pair =>
        obtain ⟨answer,owner'⟩ := pair
        have marker := segment_patch_marker_pub RP.base D toIn H J pos j pub ps segment a answer owner' har hfind
        rcases uncovered_marker_split RP J j a owner' (cls .transcript) marker huncovered with hidden | ⟨shown,notTr⟩
        · exact Or.inr (Or.inl ⟨pos,j,pub,hf,hidden⟩)
        · obtain ⟨kind,hkind⟩ := patched_classified RP E ctx cls classified C {d with oracle := H}
            (.verifier j) a owner' marker
          cases kind with
          | transcript => exact (notTr hkind).elim
          | head => exact Or.inr (Or.inr (Or.inl ⟨pos,j,pub,hf,a,owner',marker,shown,hkind⟩))
          | root => exact Or.inr (Or.inr (Or.inr ⟨pos,j,pub,hf,a,owner',marker,shown,hkind⟩))
  · exact Or.inl hit

def ResidualTranscriptFailureP
    (J : List (Entry Pub Request Publication Bytes State Ctx ⊕ Aux Bytes State)) (c : Coins) : Prop :=
  ShownKindFailureC RP V RelS (extPub toIn D c) cls .transcript J ∧
  ¬ HiddenPatchFailureC RP V RelS (extPub toIn D c) J ∧
  ¬ ShownKindFailureC RP V RelS (extPub toIn D c) cls .head J ∧
  ¬ ShownKindFailureC RP V RelS (extPub toIn D c) cls .root J

theorem residual_split_pub (d : Draw Secrets Bytes State Seed) (c : Coins)
    (classified : ProviderClassified cls RP) :
    FreshFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d) →
    VPFailC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d) ∨
    ResidualTranscriptFailureP RP V D toIn cls (simJournal RP E ctx C d) c ∨
    ShownKindFailureC RP V RelS (extPub toIn D c) cls .head (simJournal RP E ctx C d) ∨
    ShownKindFailureC RP V RelS (extPub toIn D c) cls .root (simJournal RP E ctx C d) ∨
    HiddenPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d) := by
  intro failure
  by_cases hidden : HiddenPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d)
  · exact Or.inr (Or.inr (Or.inr (Or.inr hidden)))
  by_cases head : ShownKindFailureC RP V RelS (extPub toIn D c) cls .head (simJournal RP E ctx C d)
  · exact Or.inr (Or.inr (Or.inl head))
  by_cases root : ShownKindFailureC RP V RelS (extPub toIn D c) cls .root (simJournal RP E ctx C d)
  · exact Or.inr (Or.inr (Or.inr (Or.inl root)))
  rcases split3C RP V RelS (extPub toIn D c) _ failure with vp | shown | hid
  · exact Or.inl vp
  · rcases shownReuse_split RP V RelS (extPub toIn D c) cls _
      (patched_classified RP E ctx cls classified C d) shown with tr | hd | rt
    · exact Or.inr (Or.inl ⟨tr,hidden,head,root⟩)
    · exact (head hd).elim
    · exact (root rt).elim
  · exact (hidden hid).elim

theorem third_wave_hTr_pub
    (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40Pub RP toIn cls) (classified : ProviderClassified cls RP)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed))
    (targets : Draw Secrets Bytes State Seed → List State)
    (cover : FixedShownTargetCoverP RP E ctx law C cls targets)
    (pad : Draw Secrets Bytes State Seed → Input) (k : Nat)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k) :
    ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (c : Coins),
      ResidualTranscriptFailureP RP V D toIn cls (simJournal RP E ctx C {d with oracle := H}) c →
      TargetHit (targets d)
        (eval H (AspisRR.RoundKS2.camp D dsep (advOf (pad d) (mapProg toIn (coupledOf RP E ctx C d))) k [] [])) := by
  intro d hd H c hf
  rcases third_wave_transcript_split_pub RP E V ctx D toIn C cls hver hstmt parser frames classified
    d H (pad d) k (budget d hd H) (targets d) (cover d hd H) c hf.1 with hit | hid | head | root
  · exact hit
  · exact (hf.2.1 hid).elim
  · exact (hf.2.2.1 head).elim
  · exact (hf.2.2.2 root).elim

theorem third_wave_fresh_bound_pub
    (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V) (frames : ExposedFrames40Pub RP toIn cls) (classified : ProviderClassified cls RP)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (targets : Draw Secrets Bytes State Seed → List State)
    (cover : FixedShownTargetCoverP RP E ctx law C cls targets)
    (pad : Draw Secrets Bytes State Seed → Input) (k N : Nat)
    (budget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k)
    (sel : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (iv : State) (beta B1 B3 : ℚ)
    (hI : OracleResample law olaw)
    (hG : ∀ d ∈ law.weights.map Prod.fst,
      RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf (pad d) (mapProg toIn (coupledOf RP E ctx C d))) k [] []))
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      (eval H (AspisRR.RoundKS2.camp D dsep (advOf (pad d) (mapProg toIn (coupledOf RP E ctx C d))) k [] [])).1.length ≤ N)
    (hvalid : ∀ d log a g, sel d log a = some g → ValidReq 264 log g)
    (hTgt : TargetHitBound law
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (mapProg toIn (coupledOf RP E ctx C d))) k [] []) targets beta)
    (hHd : AspisRR.BlitzBoundary.HeadInclusion RP E V ctx D toIn law C cls
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (mapProg toIn (coupledOf RP E ctx C d))) k [] []) iv N targets)
    (hRt : AspisRR.BlitzBoundary.RootInclusion RP E V ctx D toIn law C cls
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (mapProg toIn (coupledOf RP E ctx C d))) k [] []) sel iv N targets)
    (h1 : cmean (fun c : Coins => law.mass (fun d => VPFailC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d))) ≤ B1)
    (h3 : cmean (fun c : Coins => law.mass (fun d => HiddenPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d))) ≤ B3) :
    cmean (fun c : Coins => law.mass (fun d => FreshFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d))) ≤
      B1 + ((N : ℚ) * kernelC 264 + 2 * kappa N + 3 * beta) + B3 := by
  let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (mapProg toIn (coupledOf RP E ctx C d))) k [] []
  have ht : cmean (fun c : Coins => law.mass (fun d =>
      ResidualTranscriptFailureP RP V D toIn cls (simJournal RP E ctx C d) c)) ≤ 0 + 0 + beta :=
    cmean_le_lazy3 law olaw hI prog hG _ (fun _ _ => False) (fun _ _ => False)
      (fun d v => TargetHit (targets d) v) 0 0 beta
      (fun c d hd H hf => Or.inr (Or.inr
        (third_wave_hTr_pub RP E V ctx D toIn C cls hver hstmt parser frames classified law targets cover pad k budget d hd H c hf)))
      (fun d _ => lazy_false (prog d)) (fun d _ => lazy_false (prog d)) hTgt
  have hh := AspisRR.BlitzBoundary.head_le RP E V ctx D toIn law C cls olaw prog iv N targets beta hI hG hcount hTgt hHd
  have hr := AspisRR.BlitzBoundary.root_le RP E V ctx D toIn law C cls olaw prog sel iv N targets beta hI hG hcount hvalid hTgt hRt
  have hs : ∀ c : Coins, law.mass (fun d => FreshFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d)) ≤
      law.mass (fun d => VPFailC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d)) +
      law.mass (fun d => ResidualTranscriptFailureP RP V D toIn cls (simJournal RP E ctx C d) c) +
      law.mass (fun d => ShownKindFailureC RP V RelS (extPub toIn D c) cls .head (simJournal RP E ctx C d)) +
      law.mass (fun d => ShownKindFailureC RP V RelS (extPub toIn D c) cls .root (simJournal RP E ctx C d)) +
      law.mass (fun d => HiddenPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C d)) := by
    intro c
    exact le_trans (mass_mono law _ _ (fun d hf => residual_split_pub RP E V ctx D toIn C cls d c classified hf))
      (mass_or5_le law _ _ _ _ _)
  have hm := cmean_mono hs
  simp only [cmean_add] at hm
  linarith

end Third
end AspisRR.BlitzAll4
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll4.third_wave_transcript_split_pub
#print axioms AspisRR.BlitzAll4.third_wave_transcript_split_pub
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll4.third_wave_fresh_bound_pub
#print axioms AspisRR.BlitzAll4.third_wave_fresh_bound_pub
end
