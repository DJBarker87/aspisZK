import AspisRRBlitzB2aW3SegmentOps

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2aW3
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealKSBridge AspisRR.BlitzB2aW2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1.OraclePortStoredExperimentC4
attribute [local irreducible] verifyI
variable {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
variable (P : Provider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Input Bytes State Ctx
  Store SimStore Seed Sample SimSample) (D : Decoder) (H : Bytes → State)

theorem segments_verify {R : Type} (j : Nat) (pub : Input) (st : Store) (ss : SimStore)
    (s : OracleState Bytes State)
    (g : Bool × Store × SimStore → PTrace AspisR1.RawCutProverCompiler.Public Request Input Bytes State Ctx R)
    (hg : Segments P D H ((g ((embed (external P (.verifier j) (verifyI D pub) st ss)).runFrom H s).result).runFrom H
      ((embed (external P (.verifier j) (verifyI D pub) st ss)).runFrom H s).final).journal (j+1))
    (hno : ∀ q k, Aux.patchedRead (.verifier j) q k ∉ auxOf
      ((g ((embed (external P (.verifier j) (verifyI D pub) st ss)).runFrom H s).result).runFrom H
      ((embed (external P (.verifier j) (verifyI D pub) st ss)).runFrom H s).final).journal) :
    Segments P D H (((embed (external P (.verifier j) (verifyI D pub) st ss)).bind fun v =>
      .mark (.submitted j pub v.1) (g v)).runFrom H s).journal j := by
  let z := (embed (external P (.verifier j) (verifyI D pub) st ss)).runFrom H s
  let J := ((g z.result).runFrom H z.final).journal
  change Segments P D H J (j+1) at hg
  change ∀ q k, Aux.patchedRead (.verifier j) q k ∉ auxOf J at hno
  rw [runFrom_bind]
  change Segments P D H (z.journal ++ .inl (.event (.submitted j pub z.result.1)) :: J) j
  intro pos j' pub' h
  rw [entries_append,entries_inl] at h
  have hlen : (entries z.journal).length ≤ pos := by
    by_contra hn
    rw [List.getElem?_append_left (by omega)] at h
    have hm := List.mem_of_getElem? h
    exact nsub_no_submit H _ (NSub_ext P _ _ st ss) s j' pub' true hm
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
      have ho := ext_hitOrds P H j (verifyI D pub) st ss s j'
        ((mem_hitOrds z.journal j').2 ⟨q,k,hm⟩)
      omega
    have hs := segment_prepend P D H (z.journal ++ [.inl (.event (.submitted j pub z.result.1))])
      J p j' pub' ps hseg hp
    refine ⟨by omega,ps,?_⟩
    simpa only [List.append_assoc,List.singleton_append,entries_append,entries,
      List.length_append,List.length_cons,List.length_nil] using
      (show VerifierSegmentAt P D H
        ((z.journal ++ [.inl (.event (.submitted j pub z.result.1))]) ++ J) pos j' pub' ps from by
          convert hs using 1 <;> simp only [entries_append,entries,List.length_append,
            List.length_cons,List.length_nil] <;> omega)

variable (RP : ProgProvider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Input Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (E : Environment AspisR1.RawCutProverCompiler.Public Witness Input Bytes State Ctx Seed)

theorem pscheduled_segments (hver : E.verify = verifyI D) (d : Draw Secrets Bytes State Seed)
    (C : Campaign AspisR1.RawCutProverCompiler.Public Witness Request Input Bytes State Ctx) :
    ∀ c st ss i j o s,
    Segments RP.base D H ((pscheduled RP E (fun _ => .simulated) d C c st ss i j o).runFrom H s).journal j := by
  induction C with
  | stop b => intro c st ss i j o s pos j' pub h; simp [pscheduled,PTrace.runFrom,entries] at h
  | ask q next ih =>
    intro c st ss i j o s
    exact segments_read RP.base D H .requester q _ s j rfl (fun a => ih a _ _ _ _ _ _ _)
  | call r deliver next ih =>
    intro c st ss i j o s
    simp only [pscheduled]
    apply segments_bind_NV RP.base D H _ _ (NV_pchecked RP d i c r st ss) s j
    apply segments_mark RP.base D H _ _ _ j rfl
    exact ih _ _ _ _ _ _ _ _
  | prove x w next ih =>
    intro c st ss i j o s
    simp only [pscheduled]
    apply segments_bind_NV RP.base D H _ _ (NV_ext RP.base (.ownProver o) rfl _ st ss) s j
    apply segments_mark RP.base D H _ _ _ j rfl
    exact ih _ _ _ _ _ _ _ _
  | submit code next ih =>
    intro c st ss i j o s
    simp only [pscheduled]
    apply segments_bind_NV RP.base D H _ _ (NV_ext RP.base .requester rfl code st ss) s j
    simp only [hver]
    apply segments_verify RP.base D H
    · exact ih _ _ _ _ _ _ _ _
    · intro q k hm
      have hb := (inv_pscheduled RP E d H (next _) _ _ _ _ (j+1) _ _ [] [] (by simp)).2 j
        ((mem_hitOrds _ j).2 ⟨q,k,hm⟩)
      omega
  | advance proposed next ih =>
    intro c st ss i j o s
    exact segments_mark RP.base D H _ _ s j rfl (ih _ _ _ _ _ _ _)

/-- Every actual accepted submission has the exact segment, frozen snapshot,
and unique verifier ordinal needed by the second-wave local receipt. -/
theorem simJournal_segment (ctx : Ctx) (hver : E.verify = verifyI D)
    (C : Campaign AspisR1.RawCutProverCompiler.Public Witness Request Input Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed) (pos j : Nat) (pub : Input)
    (h : (entries (simJournal RP E ctx C d))[pos]? = some (.event (.submitted j pub true))) :
    ∃ ps, VerifierSegmentAt RP.base D d.oracle (simJournal RP E ctx C d) pos j pub ps :=
  (pscheduled_segments D d.oracle RP E hver d C ctx RP.base.initial RP.base.simInitial 0 0 0
    OracleState.empty pos j pub h).2

end AspisRR.BlitzB2aW3
#check AspisRR.BlitzB2aW3.segments_verify
#print axioms AspisRR.BlitzB2aW3.segments_verify
#check AspisRR.BlitzB2aW3.pscheduled_segments
#print axioms AspisRR.BlitzB2aW3.pscheduled_segments
#check AspisRR.BlitzB2aW3.simJournal_segment
#print axioms AspisRR.BlitzB2aW3.simJournal_segment
