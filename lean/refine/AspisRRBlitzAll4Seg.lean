import AspisRRBlitzAll4Core
import AspisRRBlitzBoundaryReuse

/-! Fourth integration: the journal-segment machinery of the third wave, re-issued for an
arbitrary publication type with the verifier input `toIn pub`.  The campaign's journal keeps its
full publications; only the verifier program is `verifyI D (toIn pub)`.  Obstacle found: the
Input-level statements `VerifierSegmentAt`, `Segments`, `simJournal_segment`, `RawJournalEmbedding`,
`submission_raw_transport`, `segment_model_receipt` and `segment_patch_marker` have the journal's
publication slot typed `Input` and name `verifyI D pub`; the KS side (`camp`, `ks_prefix_transport`)
is already Input-typed after `mapProg toIn`.  Proofs are copies with `pub` replaced by `toIn pub`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzAll4
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealAssemble AspisRR.RealKSBridge AspisRR.BlitzB2aW2 AspisRR.BlitzB2aW3 AspisRR.BlitzB2a
open AspisRR.BlitzBoundary (mapProg mapEntry run_map table_map sub_map)
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1.OraclePortStoredExperimentC4

abbrev JLogP (Publication Request Ctx : Type) :=
  List (Entry AspisR1.RawCutProverCompiler.Public Request Publication Bytes State Ctx ⊕ Aux Bytes State)

theorem verifyI_frozen_pub
    {Secrets Witness Request Publication Ctx Store SimStore Seed Sample SimSample : Type}
    (P : Provider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State Ctx
      Store SimStore Seed Sample SimSample)
    (D : AspisR1.LiteralByteProtocol.Decoder) (H : Bytes → State) (j : Nat)
    (i : Input) (st : Store) (ss : SimStore) (s : OracleState Bytes State) :
    let z := (embed (external P (.verifier j) (verifyI D i) st ss)).runFrom H s
    z.result.1 = (eval (effective s.patches H) (AspisR33.HitMass.verifier D dsep i)).2 ∧
    z.final.patches = s.patches ∧
    entries z.journal = (AspisRR.BlitzB2a.verifierLog D (effective s.patches H) i).map
      (fun qa => Entry.read (.verifier j) qa.1 qa.2) := by
  simpa only [verifyI, progRun_toHC] using external_frozen P H (.verifier j) (verifyI D i) st ss s

section Seg
variable {Secrets Witness Request Publication Ctx Store SimStore Seed Sample SimSample O : Type}

def VerifierSegmentAtP
    (P : Provider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State Ctx
      Store SimStore Seed Sample SimSample)
    (D : Decoder) (toIn : Publication → Input) (H : Bytes → State)
    (J : JLogP Publication Request Ctx)
    (pos j : Nat) (pub : Publication) (ps : List (Bytes × State × Nat)) : Prop :=
  ∃ st ss reads pre post,
    let z := (embed (external P (.verifier j) (verifyI D (toIn pub)) st ss)).runFrom H ⟨ps,reads⟩
    J = (pre ++ z.journal) ++ (.inl (.event (.submitted j pub z.result.1)) :: post) ∧
    pos = (entries pre).length + (entries z.journal).length ∧
    (∀ q k, Aux.patchedRead (.verifier j) q k ∉ auxOf pre) ∧
    (∀ q k, Aux.patchedRead (.verifier j) q k ∉ auxOf post)

def RawJournalEmbeddingP (J : JLogP Publication Request Ctx) (pos : Nat) (v : View Bytes State O) : Prop :=
  ∀ z ∈ pfTable ((marked J).take pos), z ∈ v.1

theorem segment_model_receipt_pub
    (P : Provider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State Ctx
      Store SimStore Seed Sample SimSample)
    (D : Decoder) (toIn : Publication → Input) (H : Bytes → State)
    (J : JLogP Publication Request Ctx)
    (pos j : Nat) (pub : Publication) (ps : List (Bytes × State × Nat)) (q : Bytes) (k : Nat)
    (v : View Bytes State O)
    (segment : VerifierSegmentAtP P D toIn H J pos j pub ps)
    (submitted : (entries J)[pos]? = some (.event (.submitted j pub true)))
    (hit : Aux.patchedRead (.verifier j) q k ∈ auxOf J)
    (raw : RawJournalEmbeddingP J pos v) :
    (eval (effective ps H) (AspisR33.HitMass.verifier D dsep (toIn pub))).2 = true ∧
    q ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst ∧
    ∀ a ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst,
      findPatch ps a = none → (a,H a) ∈ v.1 := by
  obtain ⟨st,ss,reads,pre,post,hJ,hpos,hpre,hpost⟩ := segment
  let T := embed (external P (.verifier j) (verifyI D (toIn pub)) st ss)
  let s : OracleState Bytes State := ⟨ps,reads⟩
  let z := T.runFrom H s
  change J = (pre ++ z.journal) ++ (.inl (.event (.submitted j pub z.result.1)) :: post) at hJ
  have event : z.result.1 = true := by
    rw [hJ,entries_append,entries_append,entries_inl,hpos,← List.length_append,
      List.getElem?_append_right (le_refl _),Nat.sub_self] at submitted
    exact (Event.submitted.inj (Entry.event.inj (Option.some.inj submitted))).2.2
  have localhit : Aux.patchedRead (.verifier j) q k ∈ auxOf z.journal := by
    rw [hJ,auxOf_append,auxOf_append] at hit
    simp only [auxOf,List.mem_append] at hit
    rcases hit with (h | h) | h
    · exact (hpre q k h).elim
    · exact h
    · exact (hpost q k h).elim
  have frozen := verifyI_frozen_pub P D H j (toIn pub) st ss s
  have read := external_patched_read P H (.verifier j) (verifyI D (toIn pub)) st ss s q k localhit
  rw [verifyI,progRun_toHC] at read
  refine ⟨frozen.1.symm.trans event,read,?_⟩
  intro a ha hp
  obtain ⟨av,hav,he⟩ := List.mem_map.mp ha
  have consistent := FS.eval_consistent (effective ps H) (AspisR33.HitMass.verifier D dsep (toIn pub)) av hav
  have avEq : av = (a,H a) := by
    apply Prod.ext he
    simpa only [he,effective,hp] using consistent
  have localraw : (a,H a) ∈ pfTable (marked z.journal) := by
    rw [external_raw P H (.verifier j) (verifyI D (toIn pub)) st ss s,verifyI,progRun_toHC]
    apply List.mem_filter.mpr
    exact ⟨avEq ▸ hav,by simp only [s,hp,Option.isNone_none]⟩
  apply raw (a,H a)
  have marked_length (K : JLogP Publication Request Ctx) :
      (marked K).length = (entries K).length := by
    simpa only [List.length_map] using congrArg List.length (marked_fst K)
  change (a,H a) ∈ pfTable ((marked J).take pos)
  rw [hJ,marked_append_inl,marked_append_run,hpos,← marked_length pre,← marked_length z.journal,
    ← List.length_append,List.take_left,pfTable_append]
  exact List.mem_append_right _ localraw

theorem segment_patch_marker_pub
    (P : Provider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State Ctx
      Store SimStore Seed Sample SimSample)
    (D : Decoder) (toIn : Publication → Input) (H : Bytes → State)
    (J : JLogP Publication Request Ctx)
    (pos j : Nat) (pub : Publication) (ps : List (Bytes × State × Nat))
    (segment : VerifierSegmentAtP P D toIn H J pos j pub ps)
    (q : Bytes) (a : State) (k : Nat)
    (read : q ∈ (verifierLog D (effective ps H) (toIn pub)).map Prod.fst)
    (patch : findPatch ps q = some (a,k)) :
    Aux.patchedRead (.verifier j) q k ∈ auxOf J := by
  obtain ⟨st,ss,reads,pre,post,hJ,_,_,_⟩ := segment
  have localhit := external_patch_marker P H (.verifier j) (verifyI D (toIn pub)) st ss
    ⟨ps,reads⟩ q a k (by simpa only [verifyI,progRun_toHC] using read) patch
  rw [hJ,auxOf_append,auxOf_append]
  exact List.mem_append_left _ (List.mem_append_right _ localhit)

def SegmentsP
    (P : Provider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State Ctx
      Store SimStore Seed Sample SimSample)
    (D : Decoder) (toIn : Publication → Input) (H : Bytes → State)
    (J : JLogP Publication Request Ctx) (lo : Nat) : Prop :=
  ∀ pos j pub, (entries J)[pos]? = some (.event (.submitted j pub true)) →
    lo ≤ j ∧ ∃ ps, VerifierSegmentAtP P D toIn H J pos j pub ps

theorem segment_prepend_pub
    (P : Provider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State Ctx
      Store SimStore Seed Sample SimSample)
    (D : Decoder) (toIn : Publication → Input) (H : Bytes → State)
    (pre J : JLogP Publication Request Ctx) (pos j : Nat) (pub : Publication)
    (ps : List (Bytes × State × Nat))
    (hseg : VerifierSegmentAtP P D toIn H J pos j pub ps)
    (hpre : ∀ q k, Aux.patchedRead (.verifier j) q k ∉ auxOf pre) :
    VerifierSegmentAtP P D toIn H (pre ++ J) ((entries pre).length + pos) j pub ps := by
  obtain ⟨st,ss,reads,left,right,hJ,hpos,hl,hr⟩ := hseg
  refine ⟨st,ss,reads,pre ++ left,right,?_,?_,?_,hr⟩
  · rw [hJ]; simp only [List.append_assoc]
  · rw [entries_append,List.length_append,hpos]; omega
  · intro q k hm
    rcases List.mem_append.mp (by simpa only [auxOf_append] using hm) with hm | hm
    · exact hpre q k hm
    · exact hl q k hm

theorem segments_prefix_pub
    (P : Provider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State Ctx
      Store SimStore Seed Sample SimSample)
    (D : Decoder) (toIn : Publication → Input) (H : Bytes → State)
    (pre J : JLogP Publication Request Ctx) (lo : Nat)
    (hseg : SegmentsP P D toIn H J lo)
    (hsub : ∀ j pub b, Entry.event (.submitted j pub b) ∉ entries pre)
    (hhit : ∀ j q k, Aux.patchedRead (.verifier j) q k ∉ auxOf pre) :
    SegmentsP P D toIn H (pre ++ J) lo := by
  intro pos j pub h
  rw [entries_append] at h
  have hlen : (entries pre).length ≤ pos := by
    by_contra hn
    rw [List.getElem?_append_left (by omega)] at h
    exact hsub j pub true (List.mem_of_getElem? h)
  rw [List.getElem?_append_right hlen] at h
  obtain ⟨lower,ps,hps⟩ := hseg _ j pub h
  refine ⟨lower,ps,?_⟩
  have hs := segment_prepend_pub P D toIn H pre J _ j pub ps hps (hhit j)
  convert hs using 1 <;> omega

theorem nsub_no_submit_pub (H : Bytes → State) {R : Type}
    (T : PTrace AspisR1.RawCutProverCompiler.Public Request Publication Bytes State Ctx R)
    (hT : NSub T) : ∀ s j pub b,
      Entry.event (.submitted j pub b) ∉ entries (T.runFrom H s).journal := by
  induction T with
  | done r => intro s j pub b hm; simp [PTrace.runFrom,entries] at hm
  | read o q next ih =>
    intro s j pub b hm
    rw [runFrom_read_eq,entries_inl,entries_append,entries_hitList,List.nil_append] at hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
    · exact ih _ (hT _) _ j pub b hm
  | mark ev next ih =>
    intro s j pub b hm
    simp only [PTrace.runFrom,entries_inl,List.mem_cons] at hm
    rcases hm with he | hm
    · cases he
      exact Bool.noConfusion hT.1
    · exact ih hT.2 s j pub b hm
  | program owner patch next ih =>
    intro s j pub b hm
    simp only [PTrace.runFrom,entries_append,entries_map_inr,List.nil_append] at hm
    exact ih hT _ j pub b hm

theorem segments_bind_NV_pub
    (P : Provider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State Ctx
      Store SimStore Seed Sample SimSample)
    (D : Decoder) (toIn : Publication → Input) (H : Bytes → State) {R S : Type}
    (T : PTrace AspisR1.RawCutProverCompiler.Public Request Publication Bytes State Ctx R)
    (f : R → PTrace AspisR1.RawCutProverCompiler.Public Request Publication Bytes State Ctx S)
    (hT : NV T) (s : OracleState Bytes State) (lo : Nat)
    (hf : SegmentsP P D toIn H ((f (T.runFrom H s).result).runFrom H (T.runFrom H s).final).journal lo) :
    SegmentsP P D toIn H ((T.bind f).runFrom H s).journal lo := by
  rw [runFrom_bind]
  apply segments_prefix_pub P D toIn H _ _ lo hf (nsub_no_submit_pub H T (NV_NSub T hT) s)
  intro j q k hm
  have hmem := (mem_hitOrds (T.runFrom H s).journal j).2 ⟨q,k,hm⟩
  rw [NV_hitOrds H T hT s] at hmem
  exact List.not_mem_nil hmem

theorem segments_mark_pub
    (P : Provider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State Ctx
      Store SimStore Seed Sample SimSample)
    (D : Decoder) (toIn : Publication → Input) (H : Bytes → State) {R : Type}
    (ev : Event AspisR1.RawCutProverCompiler.Public Request Publication Ctx)
    (T : PTrace AspisR1.RawCutProverCompiler.Public Request Publication Bytes State Ctx R)
    (s : OracleState Bytes State) (lo : Nat) (he : isSub ev = false)
    (hT : SegmentsP P D toIn H (T.runFrom H s).journal lo) :
    SegmentsP P D toIn H ((PTrace.mark ev T).runFrom H s).journal lo := by
  apply segments_prefix_pub P D toIn H [.inl (.event ev)] _ lo hT
  · intro j pub b hm
    simp only [entries,List.mem_singleton] at hm
    cases hm
    exact Bool.noConfusion he
  · intro j q k hm; simp [auxOf] at hm

theorem segments_read_pub
    (P : Provider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State Ctx
      Store SimStore Seed Sample SimSample)
    (D : Decoder) (toIn : Publication → Input) (H : Bytes → State) {R : Type} (o : Origin) (q : Bytes)
    (next : State → PTrace AspisR1.RawCutProverCompiler.Public Request Publication Bytes State Ctx R)
    (s : OracleState Bytes State) (lo : Nat) (ho : isVer o = false)
    (hn : ∀ a, SegmentsP P D toIn H ((next a).runFrom H {s with reads := (q,o)::s.reads}).journal lo) :
    SegmentsP P D toIn H ((PTrace.read o q next).runFrom H s).journal lo := by
  have hT : NV (PTrace.read o q (fun a => PTrace.done a) :
      PTrace AspisR1.RawCutProverCompiler.Public Request Publication Bytes State Ctx State) := ⟨ho,fun _ => trivial⟩
  have hf := hn (effective s.patches H q)
  exact segments_bind_NV_pub P D toIn H (.read o q (fun a => .done a)) next hT s lo hf

attribute [local irreducible] verifyI in
theorem segments_verify_pub
    (P : Provider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State Ctx
      Store SimStore Seed Sample SimSample)
    (D : Decoder) (toIn : Publication → Input) (H : Bytes → State) {R : Type}
    (j : Nat) (pub : Publication) (st : Store) (ss : SimStore)
    (s : OracleState Bytes State)
    (g : Bool × Store × SimStore → PTrace AspisR1.RawCutProverCompiler.Public Request Publication Bytes State Ctx R)
    (hg : SegmentsP P D toIn H ((g ((embed (external P (.verifier j) (verifyI D (toIn pub)) st ss)).runFrom H s).result).runFrom H
      ((embed (external P (.verifier j) (verifyI D (toIn pub)) st ss)).runFrom H s).final).journal (j+1))
    (hno : ∀ q k, Aux.patchedRead (.verifier j) q k ∉ auxOf
      ((g ((embed (external P (.verifier j) (verifyI D (toIn pub)) st ss)).runFrom H s).result).runFrom H
      ((embed (external P (.verifier j) (verifyI D (toIn pub)) st ss)).runFrom H s).final).journal) :
    SegmentsP P D toIn H (((embed (external P (.verifier j) (verifyI D (toIn pub)) st ss)).bind fun v =>
      .mark (.submitted j pub v.1) (g v)).runFrom H s).journal j := by
  let z := (embed (external P (.verifier j) (verifyI D (toIn pub)) st ss)).runFrom H s
  let J := ((g z.result).runFrom H z.final).journal
  change SegmentsP P D toIn H J (j+1) at hg
  change ∀ q k, Aux.patchedRead (.verifier j) q k ∉ auxOf J at hno
  rw [runFrom_bind]
  change SegmentsP P D toIn H (z.journal ++ .inl (.event (.submitted j pub z.result.1)) :: J) j
  intro pos j' pub' h
  rw [entries_append,entries_inl] at h
  have hlen : (entries z.journal).length ≤ pos := by
    by_contra hn
    rw [List.getElem?_append_left (by omega)] at h
    have hm := List.mem_of_getElem? h
    exact nsub_no_submit_pub H _ (NSub_ext P _ _ st ss) s j' pub' true hm
  rw [List.getElem?_append_right hlen] at h
  cases he : pos - (entries z.journal).length with
  | zero =>
    rw [he] at h
    simp only [List.getElem?_cons_zero,Option.some.injEq,Entry.event.injEq,Event.submitted.injEq] at h
    obtain ⟨rfl,rfl,_⟩ := h
    refine ⟨le_refl _,s.patches,st,ss,s.reads,[],J,?_,?_,?_,hno⟩
    · simp only [List.nil_append]; rfl
    · have eta : ({patches := s.patches, reads := s.reads} : OracleState Bytes State) = s := by
        cases s; rfl
      rw [eta]
      simp only [entries,List.length_nil,Nat.zero_add]
      change pos = (entries z.journal).length
      omega
    · intro q k hm; simp [auxOf] at hm
  | succ p =>
    rw [he] at h
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨lower,ps,hseg⟩ := hg p j' pub' h
    have hp : ∀ q k, Aux.patchedRead (.verifier j') q k ∉
        auxOf (z.journal ++ [.inl (.event (.submitted j pub z.result.1))]) := by
      intro q k hm
      rw [auxOf_append] at hm
      simp only [auxOf,List.append_nil] at hm
      have ho := ext_hitOrds P H j (verifyI D (toIn pub)) st ss s j'
        ((mem_hitOrds z.journal j').2 ⟨q,k,hm⟩)
      omega
    have hs := segment_prepend_pub P D toIn H (z.journal ++ [.inl (.event (.submitted j pub z.result.1))])
      J p j' pub' ps hseg hp
    refine ⟨by omega,ps,?_⟩
    simpa only [List.append_assoc,List.singleton_append,entries_append,entries,
      List.length_append,List.length_cons,List.length_nil] using
      (show VerifierSegmentAtP P D toIn H
        ((z.journal ++ [.inl (.event (.submitted j pub z.result.1))]) ++ J) pos j' pub' ps from by
          convert hs using 1 <;> simp only [entries_append,entries,List.length_append,
            List.length_cons,List.length_nil] <;> omega)

attribute [local irreducible] verifyI in
theorem pscheduled_segments_pub
    (D : Decoder) (toIn : Publication → Input) (H : Bytes → State)
    (RP : ProgProvider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State Ctx
      Store SimStore Seed Sample SimSample)
    (E : Environment AspisR1.RawCutProverCompiler.Public Witness Publication Bytes State Ctx Seed)
    (hver : ∀ p, E.verify p = verifyI D (toIn p)) (d : Draw Secrets Bytes State Seed)
    (C : Campaign AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State Ctx) :
    ∀ c st ss i j o s,
    SegmentsP RP.base D toIn H ((pscheduled RP E (fun _ => .simulated) d C c st ss i j o).runFrom H s).journal j := by
  induction C with
  | stop b => intro c st ss i j o s pos j' pub h; simp [pscheduled,PTrace.runFrom,entries] at h
  | ask q next ih =>
    intro c st ss i j o s
    exact segments_read_pub RP.base D toIn H .requester q _ s j rfl (fun a => ih a _ _ _ _ _ _ _)
  | call r deliver next ih =>
    intro c st ss i j o s
    simp only [pscheduled]
    apply segments_bind_NV_pub RP.base D toIn H _ _ (NV_pchecked RP d i c r st ss) s j
    apply segments_mark_pub RP.base D toIn H _ _ _ j rfl
    exact ih _ _ _ _ _ _ _ _
  | prove x w next ih =>
    intro c st ss i j o s
    simp only [pscheduled]
    apply segments_bind_NV_pub RP.base D toIn H _ _ (NV_ext RP.base (.ownProver o) rfl _ st ss) s j
    apply segments_mark_pub RP.base D toIn H _ _ _ j rfl
    exact ih _ _ _ _ _ _ _ _
  | submit code next ih =>
    intro c st ss i j o s
    simp only [pscheduled]
    apply segments_bind_NV_pub RP.base D toIn H _ _ (NV_ext RP.base .requester rfl code st ss) s j
    simp only [hver]
    apply segments_verify_pub RP.base D toIn H
    · exact ih _ _ _ _ _ _ _ _
    · intro q k hm
      have hb := (inv_pscheduled RP E d H (next _) _ _ _ _ (j+1) _ _ [] [] (by simp)).2 j
        ((mem_hitOrds _ j).2 ⟨q,k,hm⟩)
      omega
  | advance proposed next ih =>
    intro c st ss i j o s
    exact segments_mark_pub RP.base D toIn H _ _ s j rfl (ih _ _ _ _ _ _ _)

theorem simJournal_segment_pub
    (D : Decoder) (toIn : Publication → Input)
    (RP : ProgProvider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State Ctx
      Store SimStore Seed Sample SimSample)
    (E : Environment AspisR1.RawCutProverCompiler.Public Witness Publication Bytes State Ctx Seed)
    (ctx : Ctx) (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (C : Campaign AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed) (pos j : Nat) (pub : Publication)
    (h : (entries (simJournal RP E ctx C d))[pos]? = some (.event (.submitted j pub true))) :
    ∃ ps, VerifierSegmentAtP RP.base D toIn d.oracle (simJournal RP E ctx C d) pos j pub ps :=
  (pscheduled_segments_pub D toIn d.oracle RP E hver d C ctx RP.base.initial RP.base.simInitial 0 0 0
    OracleState.empty pos j pub h).2

theorem subEvM_before_pub
    (M : List (Entry AspisR1.RawCutProverCompiler.Public Request Publication Bytes State Ctx × Option Nat)) :
    ∀ pos j pub v owner, M[pos]? = some (.event (.submitted j pub v),owner) →
      subEvM (M.take pos) < subEvM M := by
  induction M with
  | nil => intro pos j pub v owner h; simp at h
  | cons x M ih =>
    intro pos j pub v owner h
    cases pos with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst x
      simp [subEvM,isSub]
    | succ pos =>
      have ht := ih pos j pub v owner (by simpa using h)
      obtain ⟨e,o⟩ := x
      cases e with
      | read origin q a => simpa only [List.take_succ_cons,subEvM] using ht
      | event ev =>
        simp only [List.take_succ_cons,subEvM]
        omega

theorem submission_raw_transport_pub
    (RP : ProgProvider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State Ctx
      Store SimStore Seed Sample SimSample)
    (E : Environment AspisR1.RawCutProverCompiler.Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (D : Decoder) (toIn : Publication → Input) (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (C : Campaign AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed)
    (pad : Input) (k pos j : Nat) (pub : Publication) (v : Bool)
    (submitted : (entries (simJournal RP E ctx C d))[pos]? = some (.event (.submitted j pub v)))
    (budget : subEvents (entries (simJournal RP E ctx C d)) ≤ k) :
    (pfTable ((marked (simJournal RP E ctx C d)).take pos)).Sublist
      (eval d.oracle (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] [])).1 := by
  let J := simJournal RP E ctx C d
  let M := marked J
  have hprefix : (cjour emitC (M.take pos) [] []).1.IsPrefix
      ((coupledOf RP E ctx C d).run E.verify d.oracle) := by
    rw [coupled_log]
    exact cjour_take_prefix M pos [] []
  have hmap := run_map toIn E.verify (verifyI D) hver d.oracle (coupledOf RP E ctx C d)
  have hprefix' : ((cjour emitC (M.take pos) [] []).1.map (mapEntry toIn)).IsPrefix
      ((mapProg toIn (coupledOf RP E ctx C d)).run (verifyI D) d.oracle) := by
    rw [hmap]
    exact hprefix.map _
  obtain ⟨owner,hm⟩ := marked_get J pos _ submitted
  have strict := subEvM_before_pub M pos j pub v owner hm
  have full : subEvM M ≤ k := by
    rw [subEvM_eq,marked_fst]
    exact budget
  have small : subCount (cjour emitC (M.take pos) [] []).1 < k :=
    lt_of_le_of_lt (cjour_sub _ [] []) (lt_of_lt_of_le strict full)
  have small' : subCount ((cjour emitC (M.take pos) [] []).1.map (mapEntry toIn)) < k := by
    rw [sub_map]; exact small
  have tr := (ks_prefix_transport D pad _ d.oracle k _ hprefix' small').sublist
  rw [table_map] at tr
  exact (raw_cjour_sublist _ [] []).trans tr

theorem rawJournalEmbedding_ks_pub
    (RP : ProgProvider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State Ctx
      Store SimStore Seed Sample SimSample)
    (E : Environment AspisR1.RawCutProverCompiler.Public Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (D : Decoder) (toIn : Publication → Input) (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (C : Campaign AspisR1.RawCutProverCompiler.Public Witness Request Publication Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (pad : Input) (k pos j : Nat) (pub : Publication)
    (submitted : (entries (simJournal RP E ctx C {d with oracle := H}))[pos]? =
      some (.event (.submitted j pub true)))
    (budget : subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k) :
    RawJournalEmbeddingP (simJournal RP E ctx C {d with oracle := H}) pos
      (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] [])) := by
  have h := submission_raw_transport_pub RP E ctx D toIn hver C {d with oracle := H} pad k pos j pub true submitted budget
  rw [coupledOf_oracle] at h
  exact h.subset

end Seg
end AspisRR.BlitzAll4
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll4.simJournal_segment_pub
#print axioms AspisRR.BlitzAll4.simJournal_segment_pub
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll4.segment_model_receipt_pub
#print axioms AspisRR.BlitzAll4.segment_model_receipt_pub
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll4.rawJournalEmbedding_ks_pub
#print axioms AspisRR.BlitzAll4.rawJournalEmbedding_ks_pub
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll4.segment_patch_marker_pub
#print axioms AspisRR.BlitzAll4.segment_patch_marker_pub
end
