import AspisRRBlitzB2aW3Transport

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2aW3
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealKSBridge AspisRR.BlitzB2aW2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1.OraclePortStoredExperimentC4
variable {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
abbrev JLog (Request Ctx : Type) :=
  List (Entry AspisR1.RawCutProverCompiler.Public Request Input Bytes State Ctx ⊕ Aux Bytes State)
variable (P : Provider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Input Bytes State Ctx
  Store SimStore Seed Sample SimSample) (D : Decoder) (H : Bytes → State)

/-- Inductive assertion, proved for `pscheduled` in the next module. -/
def Segments (J : JLog Request Ctx) (lo : Nat) : Prop :=
  ∀ pos j pub, (entries J)[pos]? = some (.event (.submitted j pub true)) →
    lo ≤ j ∧ ∃ ps, VerifierSegmentAt P D H J pos j pub ps

theorem segment_prepend (pre J : JLog Request Ctx) (pos j : Nat) (pub : Input)
    (ps : List (Bytes × State × Nat))
    (hseg : VerifierSegmentAt P D H J pos j pub ps)
    (hpre : ∀ q k, Aux.patchedRead (.verifier j) q k ∉ auxOf pre) :
    VerifierSegmentAt P D H (pre ++ J) ((entries pre).length + pos) j pub ps := by
  obtain ⟨st,ss,reads,left,right,hJ,hpos,hl,hr⟩ := hseg
  refine ⟨st,ss,reads,pre ++ left,right,?_,?_,?_,hr⟩
  · rw [hJ]; simp only [List.append_assoc]
  · rw [entries_append,List.length_append,hpos]; omega
  · intro q k hm
    rcases List.mem_append.mp (by simpa only [auxOf_append] using hm) with hm | hm
    · exact hpre q k hm
    · exact hl q k hm

theorem segments_prefix (pre J : JLog Request Ctx) (lo : Nat)
    (hseg : Segments P D H J lo)
    (hsub : ∀ j pub b, Entry.event (.submitted j pub b) ∉ entries pre)
    (hhit : ∀ j q k, Aux.patchedRead (.verifier j) q k ∉ auxOf pre) :
    Segments P D H (pre ++ J) lo := by
  intro pos j pub h
  rw [entries_append] at h
  have hlen : (entries pre).length ≤ pos := by
    by_contra hn
    rw [List.getElem?_append_left (by omega)] at h
    exact hsub j pub true (List.mem_of_getElem? h)
  rw [List.getElem?_append_right hlen] at h
  obtain ⟨lower,ps,hps⟩ := hseg _ j pub h
  refine ⟨lower,ps,?_⟩
  have hs := segment_prepend P D H pre J _ j pub ps hps (hhit j)
  convert hs using 1 <;> omega

theorem nsub_no_submit {R : Type}
    (T : PTrace AspisR1.RawCutProverCompiler.Public Request Input Bytes State Ctx R)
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

theorem segments_bind_NV {R S : Type}
    (T : PTrace AspisR1.RawCutProverCompiler.Public Request Input Bytes State Ctx R)
    (f : R → PTrace AspisR1.RawCutProverCompiler.Public Request Input Bytes State Ctx S)
    (hT : NV T) (s : OracleState Bytes State) (lo : Nat)
    (hf : Segments P D H ((f (T.runFrom H s).result).runFrom H (T.runFrom H s).final).journal lo) :
    Segments P D H ((T.bind f).runFrom H s).journal lo := by
  rw [runFrom_bind]
  apply segments_prefix P D H _ _ lo hf (nsub_no_submit H T (NV_NSub T hT) s)
  intro j q k hm
  have hmem := (mem_hitOrds (T.runFrom H s).journal j).2 ⟨q,k,hm⟩
  rw [NV_hitOrds H T hT s] at hmem
  exact List.not_mem_nil hmem

theorem segments_mark {R : Type} (ev : Event AspisR1.RawCutProverCompiler.Public Request Input Ctx)
    (T : PTrace AspisR1.RawCutProverCompiler.Public Request Input Bytes State Ctx R)
    (s : OracleState Bytes State) (lo : Nat) (he : isSub ev = false)
    (hT : Segments P D H (T.runFrom H s).journal lo) :
    Segments P D H ((PTrace.mark ev T).runFrom H s).journal lo := by
  apply segments_prefix P D H [.inl (.event ev)] _ lo hT
  · intro j pub b hm
    simp only [entries,List.mem_singleton] at hm
    cases hm
    exact Bool.noConfusion he
  · intro j q k hm; simp [auxOf] at hm

theorem segments_read {R : Type} (o : Origin) (q : Bytes)
    (next : State → PTrace AspisR1.RawCutProverCompiler.Public Request Input Bytes State Ctx R)
    (s : OracleState Bytes State) (lo : Nat) (ho : isVer o = false)
    (hn : ∀ a, Segments P D H ((next a).runFrom H {s with reads := (q,o)::s.reads}).journal lo) :
    Segments P D H ((PTrace.read o q next).runFrom H s).journal lo := by
  have hT : NV (PTrace.read o q (fun a => PTrace.done a) :
      PTrace AspisR1.RawCutProverCompiler.Public Request Input Bytes State Ctx State) := ⟨ho,fun _ => trivial⟩
  have hf := hn (effective s.patches H q)
  exact segments_bind_NV P D H (.read o q (fun a => .done a)) next hT s lo hf

end AspisRR.BlitzB2aW3
#check AspisRR.BlitzB2aW3.segment_prepend
#print axioms AspisRR.BlitzB2aW3.segment_prepend
#check AspisRR.BlitzB2aW3.segments_prefix
#print axioms AspisRR.BlitzB2aW3.segments_prefix
#check AspisRR.BlitzB2aW3.nsub_no_submit
#print axioms AspisRR.BlitzB2aW3.nsub_no_submit
#check AspisRR.BlitzB2aW3.segments_bind_NV
#print axioms AspisRR.BlitzB2aW3.segments_bind_NV
#check AspisRR.BlitzB2aW3.segments_mark
#print axioms AspisRR.BlitzB2aW3.segments_mark
#check AspisRR.BlitzB2aW3.segments_read
#print axioms AspisRR.BlitzB2aW3.segments_read
