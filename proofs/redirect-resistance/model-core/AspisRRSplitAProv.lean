import AspisRRSplitADefs
import AspisRRBlitzAll5Root

/-! Provenance, 40-row transcript grammar, and `PrecommitPrefixHit` for delivery
classification ("Option A").

Establishes:
1. `TranscriptShape40` (with `row < 40`): satisfied by every read of `rowsLog` and
   every `QueryRead`, disjoint from `TerminalAddress` and `RootShape`.
2. `PrecommitPrefixHit`: raw oracle read hitting the fixed 30-byte `preDomain` prefix,
   bounded symbolically by `N * 65536 / |State| = N / 2^240` (`precommitPrefixHit_lazy`).
3. `patchedRead_implies_installed`: every `Aux.patchedRead o q k` in `simJournal`
   comes from an installed patch `Aux.patch k q a .installed`.
4. `DeliveredPatchGrammar` → `delivered_patch_grammar_journal`: pure provider-local
   `AllOut` grammar on `RP.simulateP.code` implies every patch installed by a delivered
   call `k` (with publication `pub`) satisfies `TranscriptFrame40 (toIn pub).statement q`,
   `HeadShape BindingShape q`, or `RootShape q`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.SplitA
open FS FS2 FS2.Duplex AspisR1
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame AspisRR.RealDelivered
open AspisRR.RealAssemble AspisRR.RealAssembleFinal AspisRR.RealKSBridge AspisRR.RealReuse AspisRR.RealReuseKS
open AspisRR.BlitzB2aW2 AspisRR.BlitzB2aW3 AspisRR.BlitzB2a
open AspisRR.BlitzB2d (TranscriptShape BindingShape AbsorbShape VerifierShape preDomain
  aliasPublic precommit_length binding_domain start_ne_precommit read_not_binding
  verifier_reads verifierShape_head_absorb transcript_coverage)
open AspisRR.BlitzB2cW2 (QueryRead)
open AspisRR.BlitzAll4 AspisRR.BlitzAll5
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound (indicator)
open AspisR1.OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-! ### 1. Bounded 40-row transcript grammar and disjointness from root / terminal -/

/-- Bounded 40-row transcript frame shape (row `< 40`), matching `rowsLog` and
disjoint from `RootShape` (`nodeAddress` has byte 33 = 255 vs label `< 200`). -/
def TranscriptShape40 (q : Bytes) : Prop :=
  (∃ s row payload, row < 40 ∧ q = RawTranscriptFrameBytes.absorb s row payload) ∨
  (∃ x root, q = Fixed.semanticStartAddress x root) ∨
  (∃ s, q = Fixed.challengeInput s) ∨
  (∃ s, q = Fixed.advanceInput s) ∨
  (∃ tag s, q = RawTranscriptFrameBytes.reseed tag s)

theorem transcriptShape40_exists_frame40 (q : Bytes) (h : TranscriptShape40 q) :
    ∃ x : AspisRR.Public, TranscriptFrame40 x q := by
  rcases h with ⟨s, row, payload, hrow, rfl⟩ | ⟨x, root, rfl⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨tag, s, rfl⟩
  · exact ⟨aliasPublic, Or.inr (Or.inl ⟨s, row, payload, hrow, rfl⟩)⟩
  · exact ⟨x, Or.inl ⟨root, rfl⟩⟩
  · exact ⟨aliasPublic, Or.inr (Or.inr (Or.inl ⟨s, rfl⟩))⟩
  · exact ⟨aliasPublic, Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl⟩)))⟩
  · exact ⟨⟨[0, 0, 0, 161], by decide, tag⟩, Or.inr (Or.inr (Or.inr (Or.inr ⟨s, rfl⟩)))⟩

theorem transcriptShape40_imp_readShape (q : Bytes) (h : TranscriptShape40 q) :
    AspisRR.BlitzB2d.ReadShape q := by
  rcases h with ⟨s, row, payload, _, rfl⟩ | ⟨x, root, rfl⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨tag, s, rfl⟩
  · exact .absorb s row payload
  · exact .start x root
  · exact .challenge s
  · exact .advance s
  · exact .reseed tag s

theorem transcriptShape40_not_terminal (a : Bytes) (ht : TerminalAddress a) :
    ¬ TranscriptShape40 a := by
  intro h
  obtain ⟨x, hx⟩ := transcriptShape40_exists_frame40 a h
  exact terminal_not_frame40 a ht x hx

theorem transcriptShape40_not_root (a : Bytes) (h : TranscriptShape40 a) :
    ¬ RootShape a := by
  obtain ⟨x, hx⟩ := transcriptShape40_exists_frame40 a h
  have hb := frame40_bytes x a hx
  rintro ⟨l, r, rfl⟩
  have hfirst : ((Fixed.nodeAddress l r).getD 0 0).val = 18 := by
    simp [Fixed.nodeAddress]
  have hlen : (Fixed.nodeAddress l r).length = 66 := by
    simp [Fixed.nodeAddress, bytes_length]
  have hlabel : ((Fixed.nodeAddress l r).getD 33 0).val = 255 := by
    simp [Fixed.nodeAddress, List.getD_eq_getElem?_getD, List.getElem?_append_right, bytes_length]
  rcases hb with h0 | h1 | h2 | h3 <;> omega

theorem headShape_not_terminal (a : Bytes) (ht : TerminalAddress a) :
    ¬ HeadShape BindingShape a := by
  have hfirst : (a.getD 0 0).val = 16 ∨ (a.getD 0 0).val = 18 := by
    rcases ht with ⟨p, _, _, kind, pos, _, rfl⟩ | ⟨l, r, rfl⟩
    · exact Or.inl (AspisRR.RoundKS5.leaf_first_byte p kind pos)
    · exact Or.inr (by simp [AspisRR.RoundKS14.separatedNode, AspisRR.RoundKS9.nodeC])
  rintro (⟨x, v, dg, n, rfl⟩ | ⟨p, dg, n, rfl⟩)
  · have h85 : ((Fixed.precommitAddress x v dg n).getD 0 0).val = 85 := by
      simp [Fixed.precommitAddress]
    rcases hfirst with h16 | h18 <;> omega
  · have h97 : ((Round121.bindingFrame p dg n).getD 0 0).val = 97 := by
      simp [Round121.bindingFrame, binding_domain]
    rcases hfirst with h16 | h18 <;> omega

theorem head_read_is_row (D : Decoder) (H : Bytes → State) (i : Input) (a : Bytes)
    (hread : a ∈ (verifierLog D H i).map Prod.fst) (hh : HeadShape BindingShape a) :
    a ∈ (rowsLog D H i).map Prod.fst := by
  by_contra outside
  exact headShape_not_terminal a (terminal_contact D H i a hread outside) hh

private abbrev TReads40 {O : Type} (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State O) :=
  AllAsk TranscriptShape40 (toHC p)

private theorem treads40_bind {O R : Type}
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State O)
    (f : O → AspisV8R19.MemoizedProgramLaw.Program Bytes State R)
    (hp : TReads40 p) (hf : ∀ o, TReads40 (f o)) : TReads40 (bind p f) := by
  induction p with
  | done o => exact hf o
  | ask q next ih => exact ⟨hp.1, fun a => ih a (hp.2 a)⟩

private theorem squeeze_tshape40 (s : State) :
    TranscriptShape40 (squeezeA SelectedTranscriptParams.params s).toBytes := by
  rw [squeezeA, Addr.toBytes_ofBytes]
  exact Or.inr (Or.inr (Or.inl ⟨s, rfl⟩))

private theorem advance_tshape40 (s : State) :
    TranscriptShape40 (advanceA SelectedTranscriptParams.params s).toBytes := by
  rw [advanceA, Addr.toBytes_ofBytes]
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl⟩)))

private theorem absorb_tshape40 (s : State) (row : Nat) (hrow : row < 40)
    (payload : SelectedTranscriptParams.Message) :
    TranscriptShape40 (absorbA SelectedTranscriptParams.params s
      (SelectedTranscriptParams.params.lbl row) (SelectedTranscriptParams.params.enc payload)
      (SelectedTranscriptParams.params.encLen payload)).toBytes := by
  rw [← RawTranscriptFrameBytes.absorb_eq]
  exact Or.inl ⟨s, row, payload.val, hrow, rfl⟩

private theorem query_chain_treads40 {O : Type} (out : List State → List State → O)
    (n : Nat) (s : State) (bs xs : List State) :
    TReads40 (rename Addr.toBytes (QuerySampler.chain SelectedTranscriptParams.params out n s bs xs).toProgram) := by
  induction n generalizing s bs xs with
  | zero => trivial
  | succ n ih =>
    exact ⟨squeeze_tshape40 s, fun b => ⟨advance_tshape40 s, fun x => ih x _ _⟩⟩

private theorem sampler_treads40 (row : Nat) (hrow : row < 40)
    (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) :
    TReads40 (LiteralByteSampler.samp row P m).toProgram := by
  unfold LiteralByteSampler.samp ProgramSamplerMap.map
  rw [ProgramSamplerMap.toProgram_fromProgram]
  unfold LiteralTranscript.samp
  cases row with
  | zero =>
    cases m with
    | initial root word =>
      refine ⟨?_, fun s => ⟨?_, fun a => ⟨squeeze_tshape40 a, fun _ => ⟨advance_tshape40 a, fun _ => trivial⟩⟩⟩⟩
      · rw [← RawTranscriptFrameBytes.publicInit_eq]
        exact Or.inr (Or.inl ⟨P.statement, root, rfl⟩)
      · rw [← RawTranscriptFrameBytes.rowZero_eq]
        exact Or.inl ⟨s, 0, [0, 0, 0, 0, 0], by omega, rfl⟩
    | payload b => exact ⟨squeeze_tshape40 _, fun _ => trivial⟩
    | c2 b w => exact ⟨squeeze_tshape40 _, fun _ => trivial⟩
    | second b w => exact ⟨squeeze_tshape40 _, fun _ => trivial⟩
  | succ row =>
    have payload (b : SelectedTranscriptParams.Message) :
        TReads40 (rename Addr.toBytes (UnifiedSampler.samp SelectedTranscriptParams.params
          (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) (row+1)
          (LiteralTranscript.erasePrefix P) (.payload b)).toProgram) := by
      simp only [UnifiedSampler.samp]
      split
      · refine ⟨absorb_tshape40 _ (row + 1) hrow b, fun s => ⟨squeeze_tshape40 s, fun _ =>
          ⟨advance_tshape40 s, fun x => ⟨?_, fun _ => trivial⟩⟩⟩⟩
        rw [← RawTranscriptFrameBytes.reseed_eq]
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, x, rfl⟩)))
      · split
        · exact ⟨absorb_tshape40 _ (row + 1) hrow b, fun s => query_chain_treads40 _ 8 s [] []⟩
        · exact ⟨absorb_tshape40 _ (row + 1) hrow b, fun s => ⟨squeeze_tshape40 s, fun _ =>
            ⟨advance_tshape40 s, fun _ => trivial⟩⟩⟩
    cases m with
    | initial root word => exact ⟨squeeze_tshape40 _, fun _ => trivial⟩
    | payload b => exact payload b
    | c2 b w => exact payload b
    | second b w => exact payload b

private theorem rows_treads40 (D : Decoder) (stored : Bytes) (pf : LiteralByteProtocol.Proof)
    (n row : Nat) (hbound : row + n ≤ 40) (P : LiteralTranscript.Prefix) :
    TReads40 (AspisR33.rowsR33 (AspisR33.pr D) stored pf n row P) := by
  induction n generalizing row P with
  | zero => trivial
  | succ n ih =>
    exact treads40_bind _ _ (sampler_treads40 row (by omega) P _) (fun c => ih (row + 1) (by omega) _)

theorem rowsLog_transcript40 (D : Decoder) (H : Bytes → State) (i : Input) :
    ∀ av ∈ rowsLog D H i, TranscriptShape40 av.1 :=
  allAsk_eval TranscriptShape40 H _ (rows_treads40 D i.stored i.proof 40 0 (by omega) ⟨i.statement, []⟩)

theorem queryRead_transcript40 (a : Bytes) (h : QueryRead a) : TranscriptShape40 a := by
  rcases h with ⟨x, hf⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩
  · cases hf with
    | opening s row n payload shape width =>
      have hrow : row < 40 := by
        unfold AspisRR.Round84.openingWidth at shape
        split at shape <;> simp_all
      exact Or.inl ⟨s, row, _, hrow, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨s, rfl⟩))

/-! ### 2. Precommit prefix hit (`(bytes s).take 30 = preDomain`, lazy mass `≤ N * 65536 / |State|`) -/

/-- A raw oracle read returned a state whose first 30 bytes equal `preDomain`
("UNPROVED:R1:P3:PRIVATE-ATTEMPT"), the fixed 30-byte prefix of every precommit address. -/
def PrecommitPrefixHit {O : Type} (v : LView Bytes State O) : Prop :=
  ∃ av ∈ v.1, (bytes av.2).take 30 = preDomain

private def mkPreState (b0 b1 : Fin 256) : State :=
  fun i => if h : i.val < 30 then preDomain[i.val]'(by simp [preDomain]; omega)
           else if i.val = 30 then b0 else b1

def precommitPrefixList : List State :=
  (List.finRange 256).flatMap fun b0 => (List.finRange 256).map fun b1 => mkPreState b0 b1

theorem precommitPrefixList_length : precommitPrefixList.length ≤ 65536 := by
  have h1 := AspisRR.BlitzGlue.flatMap_length_cap
    (fun b0 : Fin 256 => (List.finRange 256).map fun b1 => mkPreState b0 b1)
    256 (List.finRange 256) (fun _ _ => by rw [List.length_map, List.length_finRange])
  rw [List.length_finRange] at h1
  exact h1

theorem mem_precommitPrefixList (s : State) (h : (bytes s).take 30 = preDomain) :
    s ∈ precommitPrefixList := by
  have heq : mkPreState (s ⟨30, by omega⟩) (s ⟨31, by omega⟩) = s := by
    funext i
    unfold mkPreState
    split_ifs with h1 h2
    · have hget := congrArg (fun l : Bytes => l[i.val]?) h
      have hlt : i.val < (bytes s).length := by rw [bytes_length]; omega
      have hpd : i.val < preDomain.length := by simp [preDomain]; omega
      rw [List.getElem?_take_of_lt h1, List.getElem?_eq_getElem hlt,
          List.getElem?_eq_getElem hpd] at hget
      have hbs : (bytes s)[i.val] = s i := by
        change (List.ofFn s)[i.val]'(by rw [List.length_ofFn]; exact i.isLt) = s i
        rw [List.getElem_ofFn]
      rw [hbs] at hget
      exact (Option.some.inj hget).symm
    · exact congrArg s (Fin.ext h2.symm)
    · have h31 : i.val = 31 := by have := i.isLt; omega
      exact congrArg s (Fin.ext h31.symm)
  exact List.mem_flatMap.mpr ⟨s ⟨30, by omega⟩, List.mem_finRange _,
    List.mem_map.mpr ⟨s ⟨31, by omega⟩, List.mem_finRange _, heq⟩⟩

theorem precommitPrefixHit_imp_targetHit {O : Type} (v : LView Bytes State O) :
    PrecommitPrefixHit v → TargetHit precommitPrefixList v := by
  rintro ⟨av, hav, hpre⟩
  exact ⟨av, hav, mem_precommitPrefixList av.2 hpre⟩

theorem precommitPrefixHit_lazy {O : Type} (p : LProgram Bytes State O) (N : Nat)
    (hN : ∀ H : Bytes → State, (eval H p).1.length ≤ N) :
    lazyMean p (fun _ => none) (fun v => indicator (PrecommitPrefixHit v)) ≤
      (N : ℚ) * 65536 / Fintype.card State := by
  have h1 : lazyMean p (fun _ => none) (fun v => indicator (PrecommitPrefixHit v)) ≤
      (N : ℚ) * precommitPrefixList.length / Fintype.card State := by
    apply targetHit_lazy precommitPrefixList p N (fun _ => none)
      (fun v => indicator (PrecommitPrefixHit v))
    · intro H _; exact hN H
    · intro _ _ h; simp at h
    · intro v
      unfold indicator
      by_cases h : PrecommitPrefixHit v
      · have ht : ∃ av ∈ v.1, av.2 ∈ precommitPrefixList := precommitPrefixHit_imp_targetHit v h
        simp [h, ht]
      · simp only [if_neg h]
        split_ifs <;> linarith
  have hlen : (precommitPrefixList.length : ℚ) ≤ 65536 := by
    exact_mod_cast precommitPrefixList_length
  have hpos : (0 : ℚ) ≤ Fintype.card State := by positivity
  have hN0 : (0 : ℚ) ≤ N := by positivity
  exact le_trans h1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hN0) hpos)

/-! ### 3. Journal provenance: `patchedRead_implies_installed` and `DeliveredPatchGrammar` -/

section Provenance
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}

private theorem findPatch_mem [DecidableEq Q] (ps : List (Q × A × Nat)) (q : Q) (a : A) (k : Nat)
    (h : findPatch ps q = some (a, k)) : (q, a, k) ∈ ps := by
  induction ps with
  | nil => simp [findPatch] at h
  | cons hd tl ih =>
    rcases hd with ⟨q', a', k'⟩
    simp only [findPatch] at h
    split_ifs at h with he
    · subst he; cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

private theorem install_no_patchedRead [DecidableEq Q] (owner : Nat) (p : Patch Q A) (s : OracleState Q A) :
    ∀ o q k, Aux.patchedRead o q k ∉ (install owner p s).2 := by
  induction p generalizing s with
  | nil => intro o q k h; simp [install] at h
  | cons hd tl ih =>
    rcases hd with ⟨q', a'⟩
    intro o q k h
    simp only [install, List.mem_cons] at h
    rcases h with h | h
    · cases h
    · exact ih _ o q k h

private theorem install_patches_mem [DecidableEq Q] (owner : Nat) (p : Patch Q A) (s : OracleState Q A) :
    ∀ q a k, (q, a, k) ∈ (install owner p s).1.patches →
      (q, a, k) ∈ s.patches ∨ (k = owner ∧ Aux.patch owner q a .installed ∈ (install owner p s).2) := by
  induction p generalizing s with
  | nil => intro q a k h; exact Or.inl h
  | cons hd tl ih =>
    rcases hd with ⟨q', a'⟩
    intro q a k h
    simp only [install] at h ⊢
    rcases ih _ q a k h with h' | ⟨rfl, hmem⟩
    · cases hc : classify s q' with
      | installed =>
        rw [hc] at h'
        simp only [List.mem_cons, Prod.mk.injEq] at h'
        rcases h' with ⟨rfl, rfl, rfl⟩ | h'
        · exact Or.inr ⟨rfl, List.mem_cons_self ..⟩
        · exact Or.inl h'
      | readBefore o => rw [hc] at h'; exact Or.inl h'
      | patchedBefore o => rw [hc] at h'; exact Or.inl h'
    · exact Or.inr ⟨rfl, List.mem_cons_of_mem _ hmem⟩

private theorem install_patch_owner [DecidableEq Q] (owner : Nat) (p : Patch Q A) (s : OracleState Q A) :
    ∀ k q a out, Aux.patch k q a out ∈ (install owner p s).2 → k = owner ∧ (q, a) ∈ p := by
  induction p generalizing s with
  | nil => intro k q a out h; simp [install] at h
  | cons hd tl ih =>
    rcases hd with ⟨q', a'⟩
    intro k q a out h
    simp only [install, List.mem_cons] at h
    rcases h with h | h
    · cases h; exact ⟨rfl, List.mem_cons_self ..⟩
    · obtain ⟨rfl, hmem⟩ := ih _ k q a out h
      exact ⟨rfl, List.mem_cons_of_mem _ hmem⟩

private theorem auxOf_map_inr (l : List (Aux Q A)) :
    auxOf (l.map (Sum.inr (α := Entry Public Request Publication Q A Ctx))) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [auxOf, ih]

theorem runFrom_patchedRead_mem [DecidableEq Q] {R : Type} (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A) :
    ∀ o q k, Aux.patchedRead o q k ∈ auxOf (T.runFrom H s).journal →
      (∃ a, (q, a, k) ∈ s.patches) ∨ InstalledBy (T.runFrom H s).journal k q := by
  induction T generalizing s with
  | done r => intro o q k h; simp [PTrace.runFrom, auxOf] at h
  | read o' q' next ih =>
    intro o q k h
    simp only [PTrace.runFrom] at h ⊢
    change Aux.patchedRead o q k ∈ auxOf (_ ++ _) at h
    rw [auxOf_append, List.mem_append] at h
    rcases h with hhit | htail
    · cases hf : findPatch s.patches q' with
      | none => rw [hf] at hhit; simp [auxOf] at hhit
      | some p =>
        rw [hf] at hhit
        simp only [auxOf, List.mem_singleton] at hhit
        cases hhit
        exact Or.inl ⟨p.1, findPatch_mem s.patches _ p.1 p.2 hf⟩
    · rcases ih (effective s.patches H q') { s with reads := (q', o') :: s.reads } o q k htail with
        ⟨a, ha⟩ | ⟨a, ha⟩
      · exact Or.inl ⟨a, ha⟩
      · refine Or.inr ⟨a, ?_⟩
        change Aux.patch k q a .installed ∈ auxOf (_ ++ _)
        rw [auxOf_append, List.mem_append]
        exact Or.inr ha
  | mark e next ih =>
    intro o q k h
    simp only [PTrace.runFrom, auxOf] at h ⊢
    exact ih s o q k h
  | program owner p next ih =>
    intro o q k h
    simp only [PTrace.runFrom] at h ⊢
    rw [auxOf_append, auxOf_map_inr, List.mem_append] at h
    rcases h with hinst | htail
    · exact (install_no_patchedRead owner p s o q k hinst).elim
    · rcases ih (install owner p s).1 o q k htail with ⟨a, ha⟩ | ⟨a, ha⟩
      · rcases install_patches_mem owner p s q a k ha with hs | ⟨rfl, hmem⟩
        · exact Or.inl ⟨a, hs⟩
        · refine Or.inr ⟨a, ?_⟩
          rw [auxOf_append, auxOf_map_inr, List.mem_append]
          exact Or.inl hmem
      · refine Or.inr ⟨a, ?_⟩
        rw [auxOf_append, auxOf_map_inr, List.mem_append]
        exact Or.inr ha

theorem patchedRead_implies_installed [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed)
    (o : Origin) (q : Q) (k : Nat)
    (h : Aux.patchedRead o q k ∈ auxOf (simJournal RP E ctx C d)) :
    InstalledBy (simJournal RP E ctx C d) k q := by
  rcases runFrom_patchedRead_mem d.oracle
      (pscheduled RP E (fun _ => .simulated) d C ctx RP.base.initial RP.base.simInitial 0 0 0)
      OracleState.empty o q k h with ⟨a, ha⟩ | hinst
  · simp [OracleState.empty] at ha
  · exact hinst

private theorem embed_no_patch [DecidableEq Q] {R : Type} (H : Q → A)
    (T : Trace Public Request Publication Q A Ctx R) (s : OracleState Q A) :
    ∀ k q a out, Aux.patch k q a out ∉ auxOf ((embed T).runFrom H s).journal := by
  induction T generalizing s with
  | done r => intro k q a out h; simp [embed, PTrace.runFrom, auxOf] at h
  | read o q' next ih =>
    intro k q a out h
    simp only [embed, PTrace.runFrom] at h
    change Aux.patch k q a out ∈ auxOf (_ ++ _) at h
    rw [auxOf_append, List.mem_append] at h
    rcases h with hhit | htail
    · cases hf : findPatch s.patches q' with
      | none => rw [hf] at hhit; simp [auxOf] at hhit
      | some p => rw [hf] at hhit; simp [auxOf] at hhit
    · exact ih _ _ k q a out htail
  | mark e next ih =>
    intro k q a out h
    simp only [embed, PTrace.runFrom, auxOf] at h
    exact ih _ k q a out h

private theorem plift_no_event [DecidableEq Q] {R : Type} (H : Q → A) (o : Origin)
    (p : HonestCall.Program Q A R) (s : OracleState Q A) :
    ∀ e, Entry.event e ∉ entries ((plift (Public := Public) (Request := Request)
      (Publication := Publication) (Ctx := Ctx) o p).runFrom H s).journal := by
  induction p generalizing s with
  | done r => intro e h; simp [plift, HonestCall.lift, embed, PTrace.runFrom] at h
  | ask q next ih =>
    intro e h
    simp only [plift, HonestCall.lift, embed, PTrace.runFrom, entries_inl, List.mem_cons,
      entries_append, List.mem_append] at h
    rcases h with h | hhit | htail
    · cases h
    · cases hf : findPatch s.patches q with
      | none => rw [hf] at hhit; simp at hhit
      | some p => rw [hf] at hhit; simp at hhit
    · exact ih _ _ e htail

private theorem external_no_event [DecidableEq Q] {R : Type}
    (B : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (H : Q → A) (o : Origin) (p : HonestCall.Program Q A R) (st : Store) (ss : SimStore)
    (s : OracleState Q A) :
    ∀ e, Entry.event e ∉ entries ((embed (external B o p st ss)).runFrom H s).journal := by
  induction p generalizing st ss s with
  | done r => intro e h; simp [external, embed, PTrace.runFrom] at h
  | ask q next ih =>
    intro e h
    simp only [external, embed, PTrace.runFrom, entries_inl, List.mem_cons,
      entries_append, List.mem_append] at h
    rcases h with h | hhit | htail
    · cases h
    · cases hf : findPatch s.patches q with
      | none => rw [hf] at hhit; simp at hhit
      | some p => rw [hf] at hhit; simp at hhit
    · exact ih _ _ _ _ e htail

private theorem plift_allOut [DecidableEq Q] {R : Type} (H : Q → A) (o : Origin)
    (φ : R → Prop) (p : HonestCall.Program Q A R) (hp : AllOut φ p) (s : OracleState Q A) :
    φ ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p).runFrom H s).result := by
  induction p generalizing s with
  | done r => exact hp
  | ask q next ih => exact ih _ (hp _) _

end Provenance

/-- PURE PROVIDER-LOCAL PREMISE (replaces `ExposedFrames40PubAt` + `hExp`).
Every patch point output by `RP.simulateP.code` on a publishing call (`some pub`) is either:
- a 40-row transcript frame for `(toIn pub).statement`,
- a head frame (`HeadShape BindingShape`), or
- a root frame (`RootShape`).
Mentions no `exposed`, no campaign, no law, and no verifier. -/
def DeliveredPatchGrammar
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (toIn : Publication → Input) : Prop :=
  ∀ (i : Nat) (c : Ctx) (r : Request) (x : Pub) (m : SimSample) (ss : SimStore) (cc : Seed),
    AllOut (fun w : (HonestCall.Reply Publication × Patch Bytes State) × SimStore =>
      match w.1.1 with
      | some pub => ∀ qa ∈ w.1.2,
          TranscriptFrame40 (toIn pub).statement qa.1 ∨
          HeadShape BindingShape qa.1 ∨
          RootShape qa.1
      | none => True)
      (RP.simulateP.code i c r x m ss cc)

private theorem simPhaseCall_props
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (toIn : Publication → Input) (hgram : DeliveredPatchGrammar RP toIn)
    (H : Bytes → State) (i : Nat) (c : Ctx) (r : Request) (x : Pub) (ss : SimStore) (sc cc : Seed)
    (s : OracleState Bytes State) :
    let J := (simPhaseCall RP i c r x ss sc cc).runFrom H s
    (∀ k rep del, Entry.event (.replyReturned k rep del) ∉ entries J.journal) ∧
    (∀ k q a out, Aux.patch k q a out ∈ auxOf J.journal →
      k = i ∧ match J.result.1 with
        | some pub => TranscriptFrame40 (toIn pub).statement q ∨ HeadShape BindingShape q ∨ RootShape q
        | none => True) := by
  dsimp only [simPhaseCall, PTrace.runFrom]
  rw [runFrom_bind]
  set a1 := (plift (Public := Pub) (Request := Request) (Publication := Publication) (Ctx := Ctx)
    (.simulator i .sampler) (RP.simulateP.sampler i c r x ss sc)).runFrom H s
  dsimp only [PTrace.runFrom]
  rw [runFrom_bind]
  set a2 := (plift (Public := Pub) (Request := Request) (Publication := Publication) (Ctx := Ctx)
    (.simulator i .code) (RP.simulateP.code i c r x a1.result.1 a1.result.2 cc)).runFrom H a1.final
  dsimp only [PTrace.runFrom]
  have hcode := plift_allOut (Public := Pub) (Request := Request) (Publication := Publication) (Ctx := Ctx)
    H (.simulator i .code) _ _ (hgram i c r x a1.result.1 a1.result.2 cc) a1.final
  refine ⟨?_, ?_⟩
  · intro k rep del h
    simp only [entries_inl, entries_append, entries_map_inr, entries_nil, List.mem_cons,
      List.mem_append, List.append_nil] at h
    rcases h with h | h | h | h
    · cases h
    · exact plift_no_event H _ _ s _ h
    · cases h
    · exact plift_no_event H _ _ a1.final _ h
  · intro k q a out h
    simp only [auxOf, auxOf_append, auxOf_map_inr, List.mem_append, List.append_nil] at h
    rcases h with h | h | h
    · exact (embed_no_patch H _ s k q a out h).elim
    · exact (embed_no_patch H _ a1.final k q a out h).elim
    · obtain ⟨rfl, hmem⟩ := install_patch_owner i a2.result.1.2 a2.final k q a out h
      refine ⟨rfl, ?_⟩
      cases hrep : a2.result.1.1 with
      | none => trivial
      | some pub =>
        rw [hrep] at hcode
        exact hcode (q, a) hmem

private theorem pcheckedCall_sim_props
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (toIn : Publication → Input) (hgram : DeliveredPatchGrammar RP toIn)
    (H : Bytes → State) (d : Draw Secrets Bytes State Seed) (i : Nat) (c : Ctx) (r : Request)
    (st : Store) (ss : SimStore) (s : OracleState Bytes State) :
    let J := (pcheckedCall RP .simulated d i c r st ss).runFrom H s
    (∀ k rep del, Entry.event (.replyReturned k rep del) ∉ entries J.journal) ∧
    (∀ k q a out, Aux.patch k q a out ∈ auxOf J.journal →
      k = i ∧ match J.result.1 with
        | some pub => TranscriptFrame40 (toIn pub).statement q ∨ HeadShape BindingShape q ∨ RootShape q
        | none => True) := by
  dsimp only [pcheckedCall]
  by_cases hall : @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) = true
  · simp only [hall, ↓reduceIte, PTrace.runFrom]
    rw [runFrom_bind]
    dsimp only [PTrace.runFrom]
    have hsp := simPhaseCall_props RP toIn hgram H i c r (RP.base.publicOf d.family c r) ss
      (d.simSamplerCoins i) (d.simCodeCoins i) s
    refine ⟨?_, ?_⟩
    · intro k rep del h
      simp only [entries_inl, entries_append, entries_nil, List.mem_cons, List.mem_append, List.append_nil] at h
      rcases h with h | h | h
      · cases h
      · cases h
      · exact hsp.1 k rep del h
    · intro k q a out h
      simp only [auxOf, auxOf_append, List.append_nil] at h
      exact hsp.2 k q a out h
  · simp only [hall, Bool.false_eq_true, ↓reduceIte, PTrace.runFrom]
    refine ⟨?_, ?_⟩
    · intro k rep del h
      simp only [entries_inl, entries_nil, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> cases h
    · intro k q a out h
      simp [auxOf] at h

private theorem pscheduled_below_and_grammar
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed)
    (toIn : Publication → Input) (hgram : DeliveredPatchGrammar RP toIn)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx) :
    ∀ c st ss i j o s,
      let J := (pscheduled RP E (fun _ => .simulated) d C c st ss i j o).runFrom H s
      (∀ k rep del, Entry.event (.replyReturned k rep del) ∈ entries J.journal → i ≤ k) ∧
      (∀ k q a out, Aux.patch k q a out ∈ auxOf J.journal → i ≤ k) ∧
      (∀ k pub q a out,
        Entry.event (.replyReturned k (some pub) true) ∈ entries J.journal →
        Aux.patch k q a out ∈ auxOf J.journal →
        TranscriptFrame40 (toIn pub).statement q ∨ HeadShape BindingShape q ∨ RootShape q) := by
  induction C with
  | stop b =>
    intro c st ss i j o s
    refine ⟨fun _ _ _ h => by simp [pscheduled, PTrace.runFrom] at h,
      fun _ _ _ _ h => by simp [pscheduled, PTrace.runFrom, auxOf] at h,
      fun _ _ _ _ _ h _ => by simp [pscheduled, PTrace.runFrom] at h⟩
  | ask q next ih =>
    intro c st ss i j o s
    dsimp only [pscheduled, PTrace.runFrom]
    have hih := ih (effective s.patches H q) c
      (RP.base.observeRead q (effective s.patches H q) st)
      (RP.base.simObserveRead q (effective s.patches H q) ss)
      i j o { s with reads := (q, .requester) :: s.reads }
    refine ⟨?_, ?_, ?_⟩
    · intro k rep del h
      simp only [entries_inl, List.mem_cons, entries_append, List.mem_append] at h
      rcases h with h | hhit | htail
      · cases h
      · cases hf : findPatch s.patches q with
        | none => rw [hf] at hhit; simp at hhit
        | some p => rw [hf] at hhit; simp at hhit
      · exact hih.1 k rep del htail
    · intro k q' a out h
      change Aux.patch k q' a out ∈ auxOf (_ ++ _) at h
      rw [auxOf_append, List.mem_append] at h
      rcases h with hhit | htail
      · cases hf : findPatch s.patches q with
        | none => rw [hf] at hhit; simp [auxOf] at hhit
        | some p => rw [hf] at hhit; simp [auxOf] at hhit
      · exact hih.2.1 k q' a out htail
    · intro k pub q' a out hrep hpat
      simp only [entries_inl, List.mem_cons, entries_append, List.mem_append] at hrep
      change Aux.patch k q' a out ∈ auxOf (_ ++ _) at hpat
      rw [auxOf_append, List.mem_append] at hpat
      rcases hrep with h | hhit | htail1
      · cases h
      · cases hf : findPatch s.patches q with
        | none => rw [hf] at hhit; simp at hhit
        | some p => rw [hf] at hhit; simp at hhit
      · rcases hpat with hhit | htail2
        · cases hf : findPatch s.patches q with
          | none => rw [hf] at hhit; simp [auxOf] at hhit
          | some p => rw [hf] at hhit; simp [auxOf] at hhit
        · exact hih.2.2 k pub q' a out htail1 htail2
  | advance proposed next ih =>
    intro c st ss i j o s
    dsimp only [pscheduled, PTrace.runFrom]
    have hih := ih (E.contextStep c proposed) st ss i j o s
    refine ⟨?_, hih.2.1, ?_⟩
    · intro k rep del h
      simp only [entries_inl, List.mem_cons] at h
      rcases h with h | h
      · cases h
      · exact hih.1 k rep del h
    · intro k pub q a out hrep hpat
      simp only [entries_inl, List.mem_cons] at hrep
      rcases hrep with h | h
      · cases h
      · exact hih.2.2 k pub q a out h hpat
  | prove x w next ih =>
    intro c st ss i j o s
    dsimp only [pscheduled]
    rw [runFrom_bind]
    dsimp only [PTrace.runFrom]
    set a0 := (embed (external RP.base (.ownProver o)
      (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
       then E.ownProve c x w (d.ownCoins o) else .done none) st ss)).runFrom H s
    have hih := ih a0.result.1 c a0.result.2.1 a0.result.2.2 i j (o + 1) a0.final
    refine ⟨?_, ?_, ?_⟩
    · intro k rep del h
      rw [entries_append, List.mem_append, entries_inl, List.mem_cons] at h
      rcases h with ha | hev | htail
      · exact (external_no_event RP.base H _ _ st ss s _ ha).elim
      · cases hev
      · exact hih.1 k rep del htail
    · intro k q a out h
      rw [auxOf_append, List.mem_append] at h
      rcases h with ha | htail
      · exact (embed_no_patch H _ s k q a out ha).elim
      · exact hih.2.1 k q a out htail
    · intro k pub q a out hrep hpat
      rw [entries_append, List.mem_append, entries_inl, List.mem_cons] at hrep
      rw [auxOf_append, List.mem_append] at hpat
      rcases hrep with ha | hev | htail1
      · exact (external_no_event RP.base H _ _ st ss s _ ha).elim
      · cases hev
      · rcases hpat with ha | htail2
        · exact (embed_no_patch H _ s k q a out ha).elim
        · exact hih.2.2 k pub q a out htail1 htail2
  | submit code next ih =>
    intro c st ss i j o s
    dsimp only [pscheduled]
    rw [runFrom_bind]
    dsimp only
    set z0 := (embed (external RP.base .requester code st ss)).runFrom H s
    rw [runFrom_bind]
    dsimp only [PTrace.runFrom]
    set v0 := (embed (external RP.base (.verifier j) (E.verify z0.result.1) z0.result.2.1 z0.result.2.2)).runFrom H z0.final
    have hih := ih v0.result.1 c v0.result.2.1 v0.result.2.2 i (j + 1) o v0.final
    refine ⟨?_, ?_, ?_⟩
    · intro k rep del h
      rw [entries_append, List.mem_append, entries_append, List.mem_append, entries_inl, List.mem_cons] at h
      rcases h with hz | hv | hev | htail
      · exact (external_no_event RP.base H _ _ st ss s _ hz).elim
      · exact (external_no_event RP.base H _ _ _ _ z0.final _ hv).elim
      · cases hev
      · exact hih.1 k rep del htail
    · intro k q a out h
      rw [auxOf_append, List.mem_append, auxOf_append, List.mem_append] at h
      rcases h with hz | hv | htail
      · exact (embed_no_patch H _ s k q a out hz).elim
      · exact (embed_no_patch H _ z0.final k q a out hv).elim
      · exact hih.2.1 k q a out htail
    · intro k pub q a out hrep hpat
      rw [entries_append, List.mem_append, entries_append, List.mem_append, entries_inl, List.mem_cons] at hrep
      rw [auxOf_append, List.mem_append, auxOf_append, List.mem_append] at hpat
      rcases hrep with hz | hv | hev | htail1
      · exact (external_no_event RP.base H _ _ st ss s _ hz).elim
      · exact (external_no_event RP.base H _ _ _ _ z0.final _ hv).elim
      · cases hev
      · rcases hpat with hz | hv | htail2
        · exact (embed_no_patch H _ s k q a out hz).elim
        · exact (embed_no_patch H _ z0.final k q a out hv).elim
        · exact hih.2.2 k pub q a out htail1 htail2
  | call r deliver next ih =>
    intro c st ss i j o s
    dsimp only [pscheduled]
    rw [runFrom_bind]
    set pc := (pcheckedCall RP .simulated d i c r st ss).runFrom H s
    dsimp only [PTrace.runFrom]
    have hpc := pcheckedCall_sim_props RP toIn hgram H d i c r st ss s
    have hih := ih (if deliver then some pc.result.1 else none) c pc.result.2.1 pc.result.2.2 (i + 1) j o pc.final
    refine ⟨?_, ?_, ?_⟩
    · intro k rep del h
      rw [entries_append, List.mem_append, entries_inl, List.mem_cons] at h
      rcases h with h1 | h2 | h3
      · exact (hpc.1 k rep del h1).elim
      · cases h2; exact le_refl i
      · exact Nat.le_of_succ_le (hih.1 k rep del h3)
    · intro k q a out h
      rw [auxOf_append, List.mem_append] at h
      rcases h with h1 | h2
      · exact (hpc.2 k q a out h1).1 ▸ le_refl i
      · exact Nat.le_of_succ_le (hih.2.1 k q a out h2)
    · intro k pub q a out hrep hpat
      rw [entries_append, List.mem_append, entries_inl, List.mem_cons] at hrep
      rw [auxOf_append, List.mem_append] at hpat
      rcases hrep with h1 | h2 | h3
      · exact (hpc.1 k (some pub) true h1).elim
      · injection h2 with h2'
        injection h2' with hk hrepEq _
        rcases hpat with hp1 | hp2
        · have hg := (hpc.2 k q a out hp1).2
          rw [← hrepEq] at hg
          exact hg
        · have hge := hih.2.1 k q a out hp2
          omega
      · rcases hpat with hp1 | hp2
        · have hk := (hpc.2 k q a out hp1).1
          have hge := hih.1 k (some pub) true h3
          omega
        · exact hih.2.2 k pub q a out h3 hp2

theorem delivered_patch_grammar_journal
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (toIn : Publication → Input) (hgram : DeliveredPatchGrammar RP toIn)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx) (d : Draw Secrets Bytes State Seed)
    (k : Nat) (pub : Publication) (q : Bytes)
    (hdel : Entry.event (.replyReturned k (some pub) true) ∈ entries (simJournal RP E ctx C d))
    (hinst : InstalledBy (simJournal RP E ctx C d) k q) :
    TranscriptFrame40 (toIn pub).statement q ∨ HeadShape BindingShape q ∨ RootShape q := by
  obtain ⟨a, ha⟩ := hinst
  exact (pscheduled_below_and_grammar RP E toIn hgram d d.oracle C ctx RP.base.initial RP.base.simInitial
    0 0 0 OracleState.empty).2.2 k pub q a .installed hdel ha

end AspisRR.SplitA

set_option pp.maxSteps 20 in
#check @AspisRR.SplitA.rowsLog_transcript40
#print axioms AspisRR.SplitA.rowsLog_transcript40
set_option pp.maxSteps 20 in
#check @AspisRR.SplitA.queryRead_transcript40
#print axioms AspisRR.SplitA.queryRead_transcript40
set_option pp.maxSteps 20 in
#check @AspisRR.SplitA.precommitPrefixHit_lazy
#print axioms AspisRR.SplitA.precommitPrefixHit_lazy
set_option pp.maxSteps 20 in
#check @AspisRR.SplitA.patchedRead_implies_installed
#print axioms AspisRR.SplitA.patchedRead_implies_installed
set_option pp.maxSteps 20 in
#check @AspisRR.SplitA.delivered_patch_grammar_journal
#print axioms AspisRR.SplitA.delivered_patch_grammar_journal
end
