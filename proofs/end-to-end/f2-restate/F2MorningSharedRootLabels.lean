import F2MorningSharedRootInventory
import AspisRRTableAbsLabels

/-! The original attempt labels and frontier targets depend only on the
same shared TC/TR draw. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace AspisE2E.F2Morning

open Classical V1Close PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P
open PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic24P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.TypedSpecPivot PTOP.TypedAssemblyPivot
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open HonestCall HonestCall.Rev2 ManySpend ManySpend.FiniteLaw ManySpend.PublicSampler
open AspisRR.Table AspisRR.TableRoot AspisRR.TableB4
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.RplPrem.Labels

attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] Finset.univ Fintype.card supportT publicJoint publicTCReader publicIssued

abbrev RootTR (tc : RootTC) := PublicTR (decodePublic40 (publicTCReader tc)).queries → State
abbrev RootTranscript := Σ tc : RootTC, RootTR tc

def rootTranscriptLaw : Law RootTranscript :=
  bind (uniformLaw RootTC) fun tc =>
    push (uniformLaw (RootTR tc)) (fun tr => ⟨tc,tr⟩)

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

def rootAttemptTranscript {p : RowParams pivot F E} (a : RootAttempt p) : RootTranscript :=
  ⟨a.tc, a.tr⟩

def rootAttemptAfterTranscript (p : RowParams pivot F E) (tr : RootTranscript) : Law (RootAttempt p) := by
  letI : Nonempty (FieldSeed pivot p.g p.base p.words p.tower p.ext p.terminal p.queryPoint p.foldPoint tr.1) :=
    (PTOP.ComposeSupportW.supportT_nonemptyW pivot p.base p.terminal
      (fun _ : Unit => publicIssued p.g (canonicalRep22 p.base p.words p.tower)
        p.ext p.queryPoint p.foldPoint (publicTCReader tr.1)) ()).to_subtype
  exact bind (uniformLaw (JointSeed pivot p.g p.base p.words p.layout p.tower)) fun joint =>
    push (uniformLaw (FieldSeed pivot p.g p.base p.words p.tower p.ext p.terminal p.queryPoint p.foldPoint tr.1))
      (fun fields => ⟨tr.1, tr.2, joint, fields⟩)

theorem rootAttemptAfterTranscript_expectation (p : RowParams pivot F E) (test : RootAttempt p → ℚ) :
    expectation (bind rootTranscriptLaw (rootAttemptAfterTranscript p)) test =
      expectation (publicSeedLaw pivot p.g p.base p.words p.layout p.tower p.ext p.terminal p.queryPoint p.foldPoint) test := by
  rw [← rootAttemptGiven_factored]
  simp only [rootTranscriptLaw, rootAttemptAfterTranscript, rootAttemptGiven,
    expectation_bind, expectation_push]

theorem rootAttemptAfterTranscript_support (p : RowParams pivot F E) (tr : RootTranscript)
    (a : RootAttempt p) (h : a ∈ (rootAttemptAfterTranscript p tr).weights.map Prod.fst) :
    rootAttemptTranscript (p := p) a = tr := by
  rw [rootAttemptAfterTranscript] at h
  obtain ⟨_, hw, rfl⟩ := List.mem_map.mp h
  obtain ⟨_, _, hJoint⟩ := List.mem_flatMap.mp hw
  obtain ⟨_, hField, rfl⟩ := List.mem_map.mp hJoint
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hField
  cases tr
  rfl

variable {m : Nat} (prm : Fin m → RowParams pivot F E)

def sharedRootTranscriptTapes : Law (∀ row, RowTape (prm row)) :=
  commonRowTapeLaw (fun row => RootAttempt (prm row)) rootTranscriptLaw
    (fun row => rootAttemptAfterTranscript (prm row)) PTOP.CallLawPivot.K

theorem sharedRootTranscriptTapes_coordinate (row : Fin m) (test : RowTape (prm row) → ℚ) :
    expectation (sharedRootTranscriptTapes prm) (fun rows => test (rows row)) =
      expectation (publicTapeLaw pivot (prm row).g (prm row).base (prm row).words
        (prm row).layout (prm row).tower (prm row).ext (prm row).terminal
        (prm row).queryPoint (prm row).foldPoint) test := by
  rw [sharedRootTranscriptTapes, commonRowTapeLaw_coordinate, publicTapeLaw]
  simp only [expectation_tapeLaw, show expectation (bind rootTranscriptLaw (rootAttemptAfterTranscript (prm row))) =
    expectation (publicSeedLaw pivot (prm row).g (prm row).base (prm row).words (prm row).layout
      (prm row).tower (prm row).ext (prm row).terminal (prm row).queryPoint (prm row).foldPoint) from
    funext (rootAttemptAfterTranscript_expectation (prm row))]

theorem sharedRootTranscriptTapes_support (rows : ∀ row, RowTape (prm row))
    (h : rows ∈ (sharedRootTranscriptTapes prm).weights.map Prod.fst) :
    ∃ tape : Fin PTOP.CallLawPivot.K → RootTranscript, ∀ row i,
      rootAttemptTranscript (p := prm row) (rows row i) = tape i :=
  commonRowTapeLaw_support (fun row => RootAttempt (prm row)) rootTranscriptLaw
    (fun row => rootAttemptAfterTranscript (prm row)) PTOP.CallLawPivot.K
    (fun row => rootAttemptTranscript (p := prm row))
    (fun row => rootAttemptAfterTranscript_support (prm row)) rows h

abbrev callLabels (p : RowParams pivot F E) (t : RowTape p) : List State :=
  allAttemptLabels pivot p.g p.base p.words p.layout p.tower p.ext p.terminal p.queryPoint p.foldPoint t ++
  fixedCallTargets pivot p.g p.base p.words p.layout p.tower p.ext p.terminal p.queryPoint p.foldPoint t

theorem callLabels_length (p : RowParams pivot F E) (t : RowTape p) :
    (callLabels p t).length = 10464 := by
  simp only [callLabels, List.length_append, allAttemptLabels_length, fixedCallTargets_length]

theorem callLabels_common {p q : RowParams pivot F E} (a : RowTape p) (b : RowTape q)
    (h : ∀ i, rootAttemptTranscript (p := p) (a i) = rootAttemptTranscript (p := q) (b i)) :
    callLabels p a = callLabels q b := by
  let before := fun tr : RootTranscript =>
    finiteReader (publicTRPositions (decodePublic40 (publicTCReader tr.1)).queries) tr.2
  have hBefore (i : Fin PTOP.CallLawPivot.K) := congrArg before (h i)
  have hTC (i : Fin PTOP.CallLawPivot.K) := congrArg Sigma.fst (h i)
  unfold callLabels allAttemptLabels attemptLabels fixedCallTargets fixedTreeTargets
  simp only [rootAttemptTranscript] at hTC
  simp only [before, rootAttemptTranscript] at hBefore
  simp only [hBefore, hTC]

section TargetBound

open AspisRR.RealReuseKS AspisRR.FixB
open FS AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound (indicator)

theorem sharedTranscript_targetHitBound
    {TSeed Sample TSim O : Type}
    (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (rd : RowDispatch prm T) (law : Law (DrawT TSeed))
    (prog : DrawT TSeed → AspisRR.RealKSBridge.LProgram Bytes State O)
    (n N : Nat) (extra : List State) (fallback : Fin m)
    (count : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ N)
    (hCommon : ∀ d ∈ law.weights.map Prod.fst, ∀ i < n, ∀ (row : Fin m) (j : Fin PTOP.CallLawPivot.K),
      rootAttemptTranscript (p := prm row) ((rd.proj row (d.simSamplerCoins i)).publicTape j) =
      rootAttemptTranscript (p := prm fallback) ((rd.proj fallback (d.simSamplerCoins i)).publicTape j)) :
    TargetHitBound law prog (coinTargets n (absLabels prm T rd) extra)
      ((N : ℚ) * ((extra.length + n * 10464 : Nat) : ℚ) / Fintype.card State) := by
  let single := fun (_ : Nat) (sc _ : TSeed) =>
    callLabels (prm fallback) (rd.proj fallback sc).publicTape
  have hCap : ∀ i < n, ∀ sc cc : TSeed, (single i sc cc).length ≤ 10464 :=
    fun _ _ sc _ => (callLabels_length (prm fallback) (rd.proj fallback sc).publicTape).le
  have hSingle := targetHitBound_of_coinOnly law prog N n 10464 single hCap extra count
  intro d hd
  have hSub : ∀ v ∈ coinTargets n (absLabels prm T rd) extra d, v ∈ coinTargets n single extra d := by
    intro v hv
    rcases List.mem_append.mp hv with he | hc
    · exact List.mem_append.mpr (Or.inl he)
    · obtain ⟨i, hi, hRow⟩ := List.mem_flatMap.mp hc
      obtain ⟨row, _, hr⟩ := List.mem_flatMap.mp hRow
      have eq := callLabels_common (p := prm row) (q := prm fallback)
        (rd.proj row (d.simSamplerCoins i.val)).publicTape
        (rd.proj fallback (d.simSamplerCoins i.val)).publicTape (hCommon d hd i.val i.isLt row)
      have hs : v ∈ single i.val (d.simSamplerCoins i.val) (d.simCodeCoins i.val) := by
        change v ∈ callLabels (prm row) (rd.proj row (d.simSamplerCoins i.val)).publicTape at hr
        simpa only [single, eq] using hr
      exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i, hi, hs⟩))
  refine (lazyMean_mono (prog d) (fun _ => none) ?_).trans (hSingle d hd)
  intro v
  unfold indicator
  split
  · rename_i h
    obtain ⟨av, hav, ht⟩ := h
    have hSmall : TargetHit (coinTargets n single extra d) v := ⟨av, hav, hSub av.2 ht⟩
    simp only [ite_eq_left hSmall, le_refl]
  · split <;> norm_num

end TargetBound

#print axioms rootAttemptAfterTranscript_expectation
#print axioms sharedRootTranscriptTapes_coordinate
#print axioms sharedRootTranscriptTapes_support
#print axioms callLabels_length
#print axioms callLabels_common
#print axioms sharedTranscript_targetHitBound
end AspisE2E.F2Morning
