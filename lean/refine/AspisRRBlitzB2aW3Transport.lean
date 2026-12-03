import AspisRRBlitzB2aW3KS

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2aW3
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealAssemble AspisRR.RealKSBridge AspisRR.BlitzB2aW2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1.OraclePortStoredExperimentC4
variable {Secrets Public Witness Request Ctx Store SimStore Seed Sample SimSample : Type}

/-- A prefix before an actual submission has strictly fewer submission
markers than the full journal; no positivity premise is silently added. -/
theorem subEvM_before
    (M : List (Entry Public Request Input Bytes State Ctx × Option Nat)) :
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

/-- The exact raw-log transport requested at a submission, for the k-step KS
campaign of `coupledOf`. Both ordering and multiplicities are retained. -/
theorem submission_raw_transport
    (RP : ProgProvider Secrets Public Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Input Bytes State Ctx Seed) (ctx : Ctx)
    (D : Decoder) (hver : E.verify = verifyI D)
    (C : Campaign Public Witness Request Input Bytes State Ctx) (d : Draw Secrets Bytes State Seed)
    (pad : Input) (k pos j : Nat) (pub : Input) (v : Bool)
    (submitted : (entries (simJournal RP E ctx C d))[pos]? = some (.event (.submitted j pub v)))
    (budget : subEvents (entries (simJournal RP E ctx C d)) ≤ k) :
    (pfTable ((marked (simJournal RP E ctx C d)).take pos)).Sublist
      (eval d.oracle (AspisRR.RoundKS2.camp D dsep (advOf pad (coupledOf RP E ctx C d)) k [] [])).1 := by
  let J := simJournal RP E ctx C d
  let M := marked J
  have hprefix : (cjour emitC (M.take pos) [] []).1.IsPrefix
      ((coupledOf RP E ctx C d).run (verifyI D) d.oracle) := by
    rw [← hver,coupled_log]
    exact cjour_take_prefix M pos [] []
  obtain ⟨owner,hm⟩ := marked_get J pos _ submitted
  have strict := subEvM_before M pos j pub v owner hm
  have full : subEvM M ≤ k := by
    rw [subEvM_eq,marked_fst]
    exact budget
  have small : subCount (cjour emitC (M.take pos) [] []).1 < k :=
    lt_of_le_of_lt (cjour_sub _ [] []) (lt_of_lt_of_le strict full)
  exact (raw_cjour_sublist _ [] []).trans
    (ks_prefix_transport D pad _ d.oracle k _ hprefix small).sublist

/-- Resampling keeps the coupled program fixed: this is precisely the old
`RawJournalEmbedding` object, now proved instead of assumed. -/
theorem rawJournalEmbedding_ks
    (RP : ProgProvider Secrets AspisR1.RawCutProverCompiler.Public Witness Request Input Bytes State Ctx
      Store SimStore Seed Sample SimSample)
    (E : Environment AspisR1.RawCutProverCompiler.Public Witness Input Bytes State Ctx Seed) (ctx : Ctx)
    (D : Decoder) (hver : E.verify = verifyI D)
    (C : Campaign AspisR1.RawCutProverCompiler.Public Witness Request Input Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) (pad : Input) (k pos j : Nat) (pub : Input)
    (submitted : (entries (simJournal RP E ctx C {d with oracle := H}))[pos]? =
      some (.event (.submitted j pub true)))
    (budget : subEvents (entries (simJournal RP E ctx C {d with oracle := H})) ≤ k) :
    RawJournalEmbedding (simJournal RP E ctx C {d with oracle := H}) pos
      (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad (coupledOf RP E ctx C d)) k [] [])) := by
  have h := submission_raw_transport RP E ctx D hver C {d with oracle := H} pad k pos j pub true submitted budget
  rw [coupledOf_oracle] at h
  exact h.subset

end AspisRR.BlitzB2aW3
#check AspisRR.BlitzB2aW3.subEvM_before
#print axioms AspisRR.BlitzB2aW3.subEvM_before
#check AspisRR.BlitzB2aW3.submission_raw_transport
#print axioms AspisRR.BlitzB2aW3.submission_raw_transport
#check AspisRR.BlitzB2aW3.rawJournalEmbedding_ks
#print axioms AspisRR.BlitzB2aW3.rawJournalEmbedding_ks
