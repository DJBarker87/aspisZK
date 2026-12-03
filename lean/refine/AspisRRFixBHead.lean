import AspisRRFixBProv
import AspisRRSplitAHead

/-! Delivery-classified B2 transcript & head discharge WITHOUT `FixedDeliveredTargetCoverP`:
- Eliminates F1 completely: replaces `ParsedTargetCover` + `FixedDeliveredTargetCoverP` with
  `PatchAnswersCoinOnly` + `DeliveredTranscriptPred` + `coinTargets`.
- Any contact through the row-0 anchor oracle answer (`semanticStartAddress`) is discharged
  into `BinCombinedMerkleCollision.Coll` (already paid by `kappa Nr`) without entering the target list.
- Any precommit or opening-domain prefix collision is discharged into `DomainPrefixHit`
  (paid by `Nr * 16842752 / |State|`). -/

set_option autoImplicit false
noncomputable section
namespace AspisRR.FixB
open FS FS2 FS2.Duplex AspisR1
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame AspisRR.RealDelivered
open AspisRR.RealAssemble AspisRR.RealAssembleFinal AspisRR.RealKSBridge AspisRR.RealReuse AspisRR.RealReuseKS
open AspisRR.RealSwap
open AspisRR.BlitzB2aW2 AspisRR.BlitzB2aW3 AspisRR.BlitzB2a AspisRR.Round77 AspisRR.Round222
open AspisRR.BlitzB2d (TranscriptShape BindingShape AbsorbShape VerifierShape preDomain
  aliasPublic precommit_length binding_domain start_ne_precommit read_not_binding
  verifier_reads verifierShape_head_absorb transcript_coverage)
open AspisRR.BlitzBoundary (mapProg extPub)
open AspisRR.BlitzAll4 AspisRR.BlitzAll5 AspisRR.SplitA
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound (indicator)
open AspisR1.OraclePortStoredExperimentC4
open AspisR1.BinCombinedMerkleCollision
open AspisRR.RealCaseR (Req EventAt ValidReq kernelC)
attribute [local instance] Classical.propDecidable

/-! ### 1. Precommit prefix helper (same geometry as `SplitAHead`) -/

private theorem row_ordered_precommit_fixB (x : AspisRR.Public) (L : List (Bytes × State)) (root : State)
    (pl : Nat → Bytes) (i : Nat) (q : Bytes) (u : State)
    (read : L[i]? = some (q, u)) (row : RowRead x L root pl i q u)
    (y : AspisRR.Public) (v : Fin 256) (dg n : State) (hpre : q = Fixed.precommitAddress y v dg n) :
    ∃ j a s, j < i ∧ L[j]? = some (a, s) ∧ BinRawByteCollisionTargets.fixed 0 q = some s := by
  rcases row with ⟨m, _, chain⟩ | ⟨s, m, j, eq, _, earlier, chain⟩
  · cases chain with
    | start j s h =>
      have eq : q = Fixed.semanticStartAddress x root := congrArg Prod.fst (Option.some.inj (read.symm.trans h))
      exact (start_ne_precommit x y root dg n v (eq.symm.trans hpre)).elim
    | step m j k s t prior earlier bound h =>
      have eq : q = producingInput x root pl (m + 1) s := congrArg Prod.fst (Option.some.inj (read.symm.trans h))
      obtain ⟨a, ha⟩ := chain_idx prior
      refine ⟨j, a, s, earlier, ha, ?_⟩
      by_cases h55 : m + 1 = 55
      · exfalso
        have hlen1 := congrArg List.length (eq.symm.trans hpre)
        rw [h55, AspisRR.Round220.producing_reseed, AspisRR.Round220.reseed_length] at hlen1
        have hlen2 := precommit_length y v dg n
        omega
      · rw [eq]
        apply BinRawByteCollisionTargets.prefix_of_take
        have hne0 : m + 1 ≠ 0 := by omega
        simp only [producingInput, if_neg hne0, if_neg h55]
        split_ifs <;>
          simp [RawTranscriptFrameBytes.rowZero, RawTranscriptFrameBytes.absorb,
            Fixed.advanceInput, List.append_assoc, List.take_append, bytes_length]
    | resume32 m j k s t prior selected earlier h =>
      have eq : q = producingInput x root pl 73 s := congrArg Prod.fst (Option.some.inj (read.symm.trans h))
      obtain ⟨a, ha⟩ := chain_idx prior
      refine ⟨j, a, s, earlier, ha, ?_⟩
      rw [eq]
      apply BinRawByteCollisionTargets.prefix_of_take
      simp [producingInput, RawTranscriptFrameBytes.absorb, List.append_assoc, List.take_append, bytes_length]
  · obtain ⟨a, ha⟩ := chain_idx chain
    refine ⟨j, a, s, earlier, ha, ?_⟩
    rw [eq]
    exact BinRawByteCollisionTargets.fixed_frame 0 [] s [1] rfl

private theorem fixed0_precommit_prefix_fixB (y : AspisRR.Public) (v : Fin 256) (dg n s : State)
    (h : BinRawByteCollisionTargets.fixed 0 (Fixed.precommitAddress y v dg n) = some s) :
    (bytes s).take 30 = preDomain := by
  let q := Fixed.precommitAddress y v dg n
  have hlen32 : 32 ≤ q.length := by
    have := precommit_length y v dg n
    dsimp only [q]; omega
  let s0 : State := fun idx => q[idx.val]'(by have := idx.isLt; omega)
  have hbytes : bytes s0 = q.take 32 := by
    apply List.ext_getElem
    · simp [bytes_length, List.length_take, hlen32]
    · intro k hk1 hk2
      have hk32 : k < 32 := by rw [bytes_length] at hk1; exact hk1
      change (List.ofFn s0)[k]'(by rw [List.length_ofFn]; exact hk32) = (q.take 32)[k]'hk2
      rw [List.getElem_ofFn, List.getElem_take]
  have hf0 : BinRawByteCollisionTargets.fixed 0 q = some s0 :=
    BinRawByteCollisionTargets.prefix_of_take q s0 hbytes.symm
  have hseq : s = s0 := Option.some.inj (h.symm.trans hf0)
  rw [hseq, hbytes, List.take_take, Nat.min_eq_left (by omega)]
  change (preDomain ++ (y.pubBytes ++ ([v] ++ Fixed.contextBytes dg n))).take 30 = preDomain
  have hpd : preDomain.length = 30 := by decide
  rw [List.take_append_of_le_length (by omega), ← hpd, List.take_length]

private theorem auxOf_append_head {Public Request Publication Q A Ctx : Type}
    (j1 j2 : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    auxOf (j1 ++ j2) = auxOf j1 ++ auxOf j2 := by
  induction j1 with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [auxOf, ih]

private theorem entries_append_head {Public Request Publication Q A Ctx : Type}
    (j1 j2 : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    entries (j1 ++ j2) = entries j1 ++ entries j2 := by
  induction j1 with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [entries, ih]

/-! ### 2. `rowsLog` descent without `FixedDeliveredTargetCoverP` -/

section FixBHead
variable {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
variable (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (toIn : Publication → Input)
variable (C : Campaign Pub Witness Request Publication Bytes State Ctx)

/-- Core minimum-patched-index descent in `rowsLog` WITHOUT `FixedDeliveredTargetCoverP`:
uses `PatchAnswersCoinOnly` + `DeliveredTranscriptPred` + `DeliveredPatchGrammarOK` + `NoPatchOnFailure`.
Any row-0 anchor contact is discharged directly into `BinCombinedMerkleCollision.Coll iv Q lane`. -/
theorem rowsLog_contact_fixB {O : Type}
    (StmtOK : Pub → Prop) (n P : Nat)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (iv : State) (Q : Nat)
    (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V)
    (hCalls : CallsBelow n C)
    (hgram : DeliveredPatchGrammarOK RP toIn StmtOK n)
    (hNoFail : NoPatchOnFailure RP StmtOK n)
    (hCoin : PatchAnswersCoinOnly RP n P labels)
    (hPred : DeliveredTranscriptPred RP toIn StmtOK n labels extra)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State)
    (hStmtD : ∀ c r, RP.base.allowed c r → StmtOK (RP.base.publicOf d.family c r))
    (lane : LView Bytes State O)
    (hconsLane : ∀ av ∈ lane.1, av.2 = H av.1)
    (hfirst : firstReads emptyTable lane.1 ≤ Q)
    (c : Coins) (pos j : Nat) (pub : Publication) (ps : List (Bytes × State × Nat))
    (hf : FailAtC RP V RelS (extPub toIn D c) (simJournal RP E ctx C {d with oracle := H}) pos j pub)
    (segment : VerifierSegmentAtP RP.base D toIn H (simJournal RP E ctx C {d with oracle := H}) pos j pub ps)
    (rawEmb : RawJournalEmbeddingP (simJournal RP E ctx C {d with oracle := H}) pos lane)
    (accepted : (eval (effective ps H) (AspisR33.HitMass.verifier D dsep (toIn pub))).2 = true)
    (embed : ∀ a ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst,
      findPatch ps a = none → (a, H a) ∈ lane.1)
    (hhas : ∃ q u, (q, u) ∈ rowsLog D (effective ps H) (toIn pub) ∧ findPatch ps q ≠ none) :
    TargetHit (coinTargets n labels extra d) lane ∨
    DomainPrefixHit lane ∨
    BinCombinedMerkleCollision.Coll iv Q lane ∨
    WithheldPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C {d with oracle := H}) := by
  let dH : Draw Secrets Bytes State Seed := { d with oracle := H }
  let J := simJournal RP E ctx C dH
  let L := rowsLog D (effective ps H) (toIn pub)
  have hex : ∃ idx : Nat, ∃ q u, L[idx]? = some (q, u) ∧ findPatch ps q ≠ none := by
    obtain ⟨q, u, hmem, hne⟩ := hhas
    obtain ⟨idx, hget⟩ := List.getElem?_of_mem hmem
    exact ⟨idx, q, u, hget, hne⟩
  let i₀ := Nat.find hex
  have hi₀ : ∃ q u, L[i₀]? = some (q, u) ∧ findPatch ps q ≠ none := Nat.find_spec hex
  have hmin : ∀ j₀ < i₀, ∀ a₀ s₀, L[j₀]? = some (a₀, s₀) → findPatch ps a₀ = none := by
    intro j₀ hj₀ a₀ s₀ hget
    by_contra hne
    exact Nat.find_min hex hj₀ ⟨a₀, s₀, hget, hne⟩
  obtain ⟨q₀, u₀, hget₀, hne₀⟩ := hi₀
  have hmem₀ : (q₀, u₀) ∈ L := List.mem_of_getElem? hget₀
  have hver₀ : q₀ ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst := by
    obtain ⟨tail, htail⟩ := verifier_rows_split D (effective ps H) (toIn pub)
    rw [htail]
    exact List.mem_map.mpr ⟨(q₀, u₀), List.mem_append_left _ hmem₀, rfl⟩
  have htr40 : TranscriptShape40 q₀ := rowsLog_transcript40 D (effective ps H) (toIn pub) (q₀, u₀) hmem₀
  cases hfind₀ : findPatch ps q₀ with
  | none => exact (hne₀ hfind₀).elim
  | some pair =>
    obtain ⟨ans₀, owner₀⟩ := pair
    have marker₀ : Aux.patchedRead (.verifier j) q₀ owner₀ ∈ auxOf J :=
      segment_patch_marker_pub RP.base D toIn H J pos j pub ps segment q₀ ans₀ owner₀ hver₀ hfind₀
    by_cases hsh : ShownByD J owner₀
    · obtain ⟨shown, hdel⟩ := hsh
      have hinst₀ : InstalledBy J owner₀ q₀ :=
        patchedRead_implies_installed RP E ctx C dH (.verifier j) q₀ owner₀ marker₀
      have hgr := delivered_patch_grammar_fixB RP E ctx toIn StmtOK n P labels extra C hCalls
        hgram hNoFail hCoin hPred dH hStmtD owner₀ shown q₀ hdel hinst₀
      have hnotRoot : ¬ RootShape q₀ := transcriptShape40_not_root q₀ htr40
      obtain ⟨root, _, _, classified, _⟩ :=
        verifier_rows_chained D (toIn pub).stored (effective ps H) (toIn pub).statement (toIn pub).proof
          (accepted_rowShape_sep D _ (toIn pub) accepted)
      have hrow₀ := classified i₀ q₀ u₀ hget₀
      have hfreshContra : (toIn pub).statement.pubBytes = (toIn shown).statement.pubBytes → False := by
        intro eqBytes
        obtain ⟨_, s, hs, fresh, _⟩ := hf
        apply fresh
        rw [deliveredBook_visible]
        apply List.mem_filterMap.mpr
        refine ⟨RP.base.publicationStatement shown, ?_, ?_⟩
        · exact List.mem_filterMap.mpr ⟨.event (.replyReturned owner₀ (some shown) true), hdel, rfl⟩
        · rw [hstmt pub] at hs
          rw [hstmt shown, ← parser (toIn pub).statement (toIn shown).statement eqBytes]
          exact hs
      by_cases hhead : HeadShape BindingShape q₀
      · have hnotBind : ¬ BindingShape q₀ :=
          read_not_binding q₀ (transcriptShape40_imp_readShape q₀ htr40)
        rcases hhead with ⟨x_k, v, dg, n', hpre⟩ | hb
        · obtain ⟨j₀, a₀, s₀, hjlt, hgeta, hfix⟩ :=
            row_ordered_precommit_fixB (toIn pub).statement L root _ i₀ q₀ u₀ hget₀ hrow₀ x_k v dg n' hpre
          have hraw₀ : findPatch ps a₀ = none := hmin j₀ hjlt a₀ s₀ hgeta
          have hmema : (a₀, s₀) ∈ L := List.mem_of_getElem? hgeta
          have hcons : s₀ = H a₀ := by
            have hc := FS.eval_consistent (effective ps H) _ (a₀, s₀) hmema
            simpa only [effective, hraw₀] using hc
          have hvera : a₀ ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst := by
            obtain ⟨tail, htail⟩ := verifier_rows_split D (effective ps H) (toIn pub)
            rw [htail]
            exact List.mem_map.mpr ⟨(a₀, s₀), List.mem_append_left _ hmema, rfl⟩
          have hemb : (a₀, H a₀) ∈ lane.1 := embed a₀ hvera hraw₀
          have hpre30 : (bytes (H a₀)).take 30 = preDomain :=
            fixed0_precommit_prefix_fixB x_k v dg n' (H a₀) (by rw [← hcons, ← hpre]; exact hfix)
          exact Or.inr (Or.inl (Or.inl ⟨(a₀, H a₀), hemb, hpre30⟩))
        · exact (hnotBind hb).elim
      · have hf40 : TranscriptFrame40 (toIn shown).statement q₀ := by
          rcases hgr with h1 | h2 | h3
          · exact h1
          · exact (hhead h2).elim
          · exact (hnotRoot h3).elim
        -- Check whether `q₀` is the initial frame of `shown`
        by_cases hstartShown : ∃ rootS, q₀ = AspisRR.Fixed.semanticStartAddress (toIn shown).statement rootS
        · obtain ⟨rootS, hqEq⟩ := hstartShown
          have hframePub : TranscriptFrame (toIn pub).statement q₀ :=
            frame40_frame _ _ (rowsLog_transcriptFrame40 D (effective ps H) (toIn pub) (q₀, u₀) hmem₀)
          have eqBytes := initial_contact_binds (toIn shown).statement (toIn pub).statement rootS (hqEq ▸ hframePub)
          exact (hfreshContra eqBytes.symm).elim
        · rcases row_ordered_duplexPred (toIn pub).statement L root _ i₀ q₀ u₀ hget₀ hrow₀ with
            hstartPub | ⟨j₀, a₀, s₀, hjlt, hgeta, hdp⟩
          · have eqBytes := initial_contact_binds (toIn pub).statement (toIn shown).statement root
              (frame40_frame _ _ (hstartPub ▸ hf40))
            exact (hfreshContra eqBytes).elim
          · have hraw₀ : findPatch ps a₀ = none := hmin j₀ hjlt a₀ s₀ hgeta
            have hmema : (a₀, s₀) ∈ L := List.mem_of_getElem? hgeta
            have hcons : s₀ = H a₀ := by
              have hc := FS.eval_consistent (effective ps H) _ (a₀, s₀) hmema
              simpa only [effective, hraw₀] using hc
            have hvera : a₀ ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst := by
              obtain ⟨tail, htail⟩ := verifier_rows_split D (effective ps H) (toIn pub)
              rw [htail]
              exact List.mem_map.mpr ⟨(a₀, s₀), List.mem_append_left _ hmema, rfl⟩
            have hemb : (a₀, H a₀) ∈ lane.1 := embed a₀ hvera hraw₀
            rcases hdp with hdpEq | hop
            · -- `duplexPred q₀ = some s₀`: locate install of `q₀` strictly before `pos`
              have hsplitEx : ∃ pre1 pre2 aInst,
                  J = pre1 ++ .inr (.patch owner₀ q₀ aInst .installed) :: pre2 ∧
                  Aux.patchedRead (.verifier j) q₀ owner₀ ∈ auxOf pre2 := by
                have hrun := runFrom_patchedRead_after_install H
                  (pscheduled RP E (fun _ => .simulated) dH C ctx RP.base.initial RP.base.simInitial 0 0 0)
                  OracleState.empty (.verifier j) q₀ owner₀ marker₀
                rcases hrun with ⟨_, hbad⟩ | hexSplit
                · simp [OracleState.empty] at hbad
                · exact hexSplit
              obtain ⟨pre1, pre2, aInst, hJsplit, hprAfter⟩ := hsplitEx
              -- Show `pfTable (marked pre1) ⊆ lane.1` via `rawEmb`
              have hpre1Emb : ∀ av ∈ pfTable (marked pre1), av ∈ lane.1 := by
                obtain ⟨st, ss, reads, segPre, segPost, hJseg, hposEq, _, hpostNo⟩ := segment
                let zSeg := (HonestCall.Rev2.embed
                  (external RP.base (.verifier j) (verifyI D (toIn pub)) st ss)).runFrom H ⟨ps, reads⟩
                let A := segPre ++ zSeg.journal
                let B : List (Entry Pub Request Publication Bytes State Ctx ⊕ Aux Bytes State) :=
                  .inl (.event (.submitted j pub zSeg.result.1)) :: segPost
                let Ppref : List (Entry Pub Request Publication Bytes State Ctx ⊕ Aux Bytes State) :=
                  pre1 ++ [.inr (.patch owner₀ q₀ aInst .installed)]
                have hAB : Ppref ++ pre2 = A ++ B := by
                  have h1 : J = Ppref ++ pre2 := by simpa only [Ppref, List.append_assoc, List.cons_append, List.nil_append] using hJsplit
                  exact h1.symm.trans hJseg
                have hAeq : ∃ u, A = Ppref ++ u := by
                  rcases List.append_eq_append_iff.mp hAB with ⟨u, hA, _⟩ | ⟨u, _, hB⟩
                  · exact ⟨u, hA⟩
                  · exfalso
                    have hmemB : Aux.patchedRead (.verifier j) q₀ owner₀ ∈ auxOf B := by
                      rw [hB, auxOf_append_head, List.mem_append]
                      exact Or.inr hprAfter
                    exact hpostNo q₀ owner₀ hmemB
                obtain ⟨u, hAu⟩ := hAeq
                have hMarkA : marked A = marked pre1 ++ marked (.inr (.patch owner₀ q₀ aInst .installed) :: u) := by
                  have hAu' : A = pre1 ++ (.inr (.patch owner₀ q₀ aInst .installed) :: u) := by
                    simpa only [Ppref, List.append_assoc, List.cons_append, List.nil_append] using hAu
                  rw [hAu']
                  exact marked_append pre1 (.inr (.patch owner₀ q₀ aInst .installed) :: u) rfl
                have hMarkJ : marked J = marked A ++ marked B := by
                  have hJeq : J = A ++ B := hJseg
                  rw [hJeq]
                  exact marked_append_inl A segPost (.event (.submitted j pub zSeg.result.1))
                have hLenA : (marked A).length = pos := by
                  have hml : (marked A).length = (entries A).length := by
                    simpa only [List.length_map] using congrArg List.length (marked_fst A)
                  rw [hml, hposEq, entries_append_head, List.length_append]
                have hTake : (marked J).take pos = marked A := by
                  rw [hMarkJ, ← hLenA, List.take_left]
                intro av hav
                apply rawEmb av
                rw [hTake, hMarkA, pfTable_append]
                exact List.mem_append_left _ hav
              rcases delivered_transcript_pred_journal RP E ctx toIn StmtOK n P labels extra C hCalls
                  hgram hNoFail hCoin hPred dH hStmtD pre1 pre2 owner₀ q₀ aInst shown s₀
                  hJsplit hdel hf40 hhead hstartShown hdpEq with hmemTgt | ⟨rootSim, hsimRaw⟩
              · exact Or.inl ⟨(a₀, H a₀), hemb, hcons ▸ hmemTgt⟩
              · -- Row-0 anchor read `(a_sim, s₀) ∈ lane.1`: distinct from `a₀` ⇒ `Coll iv Q lane`!
                let aSim := AspisRR.Fixed.semanticStartAddress (toIn shown).statement rootSim
                have hsimLane : (aSim, s₀) ∈ lane.1 := hpre1Emb (aSim, s₀) hsimRaw
                have hneAddr : a₀ ≠ aSim := by
                  intro heq
                  have hframeA0 : TranscriptFrame (toIn pub).statement a₀ :=
                    frame40_frame _ _ (rowsLog_transcriptFrame40 D (effective ps H) (toIn pub) (a₀, s₀) hmema)
                  have eqBytes := initial_contact_binds (toIn shown).statement (toIn pub).statement rootSim
                    (by change TranscriptFrame (toIn pub).statement aSim; rw [← heq]; exact hframeA0)
                  exact hfreshContra eqBytes.symm
                have hHsim : s₀ = H aSim := hconsLane (aSim, s₀) hsimLane
                have hCollOr := AspisRR.Round50.recorded_equal_or_collision iv Q H lane hconsLane hfirst
                  a₀ aSim hemb (hHsim ▸ hsimLane) (hcons.symm.trans hHsim)
                exact Or.inr (Or.inr (Or.inl (hCollOr.resolve_left hneAddr)))
            · exact Or.inr (Or.inl (Or.inr ⟨(a₀, H a₀), hemb, by rw [← hcons]; exact hop⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨pos, j, pub, hf, q₀, owner₀, marker₀, hsh⟩))

/-- Head case without `FixedDeliveredTargetCoverP`: reduces to `TargetHit ∨ DomainPrefixHit ∨ Coll ∨ WithheldPatchFailureC`. -/
theorem head_split_fixB
    (StmtOK : Pub → Prop) (n P : Nat)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (iv : State) (Q : Nat)
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V)
    (hCalls : CallsBelow n C)
    (hgram : DeliveredPatchGrammarOK RP toIn StmtOK n)
    (hNoFail : NoPatchOnFailure RP StmtOK n)
    (hCoin : PatchAnswersCoinOnly RP n P labels)
    (hPred : DeliveredTranscriptPred RP toIn StmtOK n labels extra)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State)
    (hStmtD : ∀ c r, RP.base.allowed c r → StmtOK (RP.base.publicOf d.family c r))
    (pad : Input) (k : Nat)
    (budget : subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k)
    (hfirst : firstReads emptyTable (eval H (AspisRR.RoundKS2.camp D dsep
      (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] [])).1 ≤ Q)
    (c : Coins)
    (failure : ShownKindFailureD RP V RelS (extPub toIn D c) clsAll5 .head
      (simJournal RP E ctx C {d with oracle := H})) :
    TargetHit (coinTargets n labels extra d)
      (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] [])) ∨
    DomainPrefixHit
      (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] [])) ∨
    BinCombinedMerkleCollision.Coll iv Q
      (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] [])) ∨
    WithheldPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C {d with oracle := H}) := by
  let J := simJournal RP E ctx C {d with oracle := H}
  obtain ⟨pos, j, pub, hf, q, owner, hp, _, hhead⟩ := failure
  obtain ⟨ps, segment⟩ := simJournal_segment_pub D toIn RP E ctx hver C {d with oracle := H} pos j pub hf.1
  have raw := rawJournalEmbedding_ks_pub RP E ctx D toIn hver C d H pad k pos j pub hf.1 budget
  obtain ⟨accepted, read, embed⟩ := segment_model_receipt_pub RP.base D toIn H J pos j pub ps q owner _ segment hf.1 hp raw
  have hrow : q ∈ (rowsLog D (effective ps H) (toIn pub)).map Prod.fst :=
    head_read_is_row D (effective ps H) (toIn pub) q read hhead
  obtain ⟨⟨q', u⟩, hmem, rfl⟩ := List.mem_map.mp hrow
  have hne : findPatch ps q' ≠ none :=
    segment_patched_find_pub RP.base D toIn H J pos j pub ps q' owner segment hp
  exact rowsLog_contact_fixB RP E V ctx D toIn C StmtOK n P labels extra iv Q
    hstmt parser hCalls hgram hNoFail hCoin hPred d H hStmtD _ (FS.eval_consistent H _) hfirst
    c pos j pub ps hf segment raw accepted embed ⟨q', u, hmem, hne⟩

/-- Unified non-root discharge for ANY delivered-call patch contact WITHOUT `FixedDeliveredTargetCoverP`. -/
theorem shownReuseD_split_fixB
    (StmtOK : Pub → Prop) (n P : Nat)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (iv : State) (Q : Nat)
    (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (parser : ParserByBytes V)
    (hCalls : CallsBelow n C)
    (hgram : DeliveredPatchGrammarOK RP toIn StmtOK n)
    (hNoFail : NoPatchOnFailure RP StmtOK n)
    (hCoin : PatchAnswersCoinOnly RP n P labels)
    (hPred : DeliveredTranscriptPred RP toIn StmtOK n labels extra)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State)
    (hStmtD : ∀ c r, RP.base.allowed c r → StmtOK (RP.base.publicOf d.family c r))
    (pad : Input) (k : Nat)
    (budget : subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k)
    (hfirst : firstReads emptyTable (eval H (AspisRR.RoundKS2.camp D dsep
      (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] [])).1 ≤ Q)
    (c : Coins)
    (failure : ShownReuseFailureD RP V RelS (extPub toIn D c) (simJournal RP E ctx C {d with oracle := H})) :
    TargetHit (coinTargets n labels extra d)
      (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] [])) ∨
    DomainPrefixHit
      (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] [])) ∨
    BinCombinedMerkleCollision.Coll iv Q
      (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] [])) ∨
    WithheldPatchFailureC RP V RelS (extPub toIn D c) (simJournal RP E ctx C {d with oracle := H}) ∨
    ShownKindFailureD RP V RelS (extPub toIn D c) clsAll5 .root (simJournal RP E ctx C {d with oracle := H}) := by
  let J := simJournal RP E ctx C {d with oracle := H}
  obtain ⟨pos, j, pub, hf, q, owner, hp, hsh⟩ := failure
  obtain ⟨shown, hdel⟩ := hsh
  have hinst := patchedRead_implies_installed RP E ctx C {d with oracle := H} (.verifier j) q owner hp
  rcases delivered_patch_grammar_fixB RP E ctx toIn StmtOK n P labels extra C hCalls
      hgram hNoFail hCoin hPred {d with oracle := H} hStmtD owner shown q hdel hinst with hf40 | hhead | hroot
  · obtain ⟨ps, segment⟩ := simJournal_segment_pub D toIn RP E ctx hver C {d with oracle := H} pos j pub hf.1
    have raw := rawJournalEmbedding_ks_pub RP E ctx D toIn hver C d H pad k pos j pub hf.1 budget
    obtain ⟨accepted, read, embed⟩ := segment_model_receipt_pub RP.base D toIn H J pos j pub ps q owner _ segment hf.1 hp raw
    have hrow : q ∈ (rowsLog D (effective ps H) (toIn pub)).map Prod.fst :=
      frame40_read_is_row D (effective ps H) (toIn pub) q read (toIn shown).statement hf40
    obtain ⟨⟨q', u⟩, hmem, rfl⟩ := List.mem_map.mp hrow
    have hne : findPatch ps q' ≠ none :=
      segment_patched_find_pub RP.base D toIn H J pos j pub ps q' owner segment hp
    rcases rowsLog_contact_fixB RP E V ctx D toIn C StmtOK n P labels extra iv Q
        hstmt parser hCalls hgram hNoFail hCoin hPred d H hStmtD _ (FS.eval_consistent H _) hfirst
        c pos j pub ps hf segment raw accepted embed ⟨q', u, hmem, hne⟩ with hit | dom | coll | hid
    · exact Or.inl hit
    · exact Or.inr (Or.inl dom)
    · exact Or.inr (Or.inr (Or.inl coll))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hid)))
  · rcases head_split_fixB RP E V ctx D toIn C StmtOK n P labels extra iv Q
        hver hstmt parser hCalls hgram hNoFail hCoin hPred d H hStmtD pad k budget hfirst c
        ⟨pos, j, pub, hf, q, owner, hp, ⟨shown, hdel⟩, hhead⟩ with hit | dom | coll | hid
    · exact Or.inl hit
    · exact Or.inr (Or.inl dom)
    · exact Or.inr (Or.inr (Or.inl coll))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hid)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨pos, j, pub, hf, q, owner, hp, ⟨shown, hdel⟩, hroot⟩)))

end FixBHead

#check @rowsLog_contact_fixB
#check @head_split_fixB
#check @shownReuseD_split_fixB
#print axioms rowsLog_contact_fixB
#print axioms head_split_fixB
#print axioms shownReuseD_split_fixB
end AspisRR.FixB
end
