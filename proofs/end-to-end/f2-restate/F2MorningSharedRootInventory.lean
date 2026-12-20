import F2MorningSharedTape
import AspisRRTableInv
import PublicSimFiniteLaw

/-! Factoring the actual public attempt law through a common challenge tape.
The simulator keeps the original dependent distribution inside each row. -/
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
open AspisRR.RealSimSplit

attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] Finset.univ Fintype.card supportT publicJoint publicTCReader publicIssued

abbrev RootTC := ReplayTC → State

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

abbrev RootAttempt (p : RowParams pivot F E) :=
  AttemptSeed pivot p.g p.base p.words p.layout p.tower p.ext p.terminal p.queryPoint p.foldPoint

/-- The unchanged TR, joint and field fibres after sampling tc. -/
def rootAttemptGiven (p : RowParams pivot F E) (tc : RootTC) : Law (RootAttempt p) := by
  letI : Nonempty (FieldSeed pivot p.g p.base p.words p.tower p.ext p.terminal p.queryPoint p.foldPoint tc) :=
    (PTOP.ComposeSupportW.supportT_nonemptyW pivot p.base p.terminal
      (fun _ : Unit => publicIssued p.g (canonicalRep22 p.base p.words p.tower)
        p.ext p.queryPoint p.foldPoint (publicTCReader tc)) ()).to_subtype
  exact bind (uniformLaw (PublicTR (decodePublic40 (publicTCReader tc)).queries → State)) fun tr =>
    bind (uniformLaw (JointSeed pivot p.g p.base p.words p.layout p.tower)) fun joint =>
      push (uniformLaw (FieldSeed pivot p.g p.base p.words p.tower p.ext p.terminal p.queryPoint p.foldPoint tc))
        (fun fields => ⟨tc, tr, joint, fields⟩)

theorem rootAttemptGiven_factored (p : RowParams pivot F E) :
    bind (uniformLaw RootTC) (rootAttemptGiven p) =
      publicSeedLaw pivot p.g p.base p.words p.layout p.tower p.ext p.terminal p.queryPoint p.foldPoint := by
  unfold publicSeedLaw dependentLaw rootAttemptGiven
  rfl

theorem rootAttemptGiven_support (p : RowParams pivot F E) (tc : RootTC) (a : RootAttempt p)
    (h : a ∈ (rootAttemptGiven p tc).weights.map Prod.fst) : a.tc = tc := by
  rw [rootAttemptGiven] at h
  obtain ⟨_, hw, rfl⟩ := List.mem_map.mp h
  obtain ⟨_, _, htr⟩ := List.mem_flatMap.mp hw
  obtain ⟨_, htrSeed, rfl⟩ := List.mem_map.mp htr
  obtain ⟨_, _, hjoint⟩ := List.mem_flatMap.mp htrSeed
  obtain ⟨_, hfieldSeed, rfl⟩ := List.mem_map.mp hjoint
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hfieldSeed
  rfl

variable {m : Nat} (prm : Fin m → RowParams pivot F E)

def sharedRootRowTapes : Law (∀ row, RowTape (prm row)) :=
  commonRowTapeLaw (fun row => RootAttempt (prm row))
    (uniformLaw RootTC) (fun row => rootAttemptGiven (prm row)) PTOP.CallLawPivot.K

theorem sharedRootRowTapes_coordinate (row : Fin m) (test : RowTape (prm row) → ℚ) :
    expectation (sharedRootRowTapes prm) (fun rows => test (rows row)) =
      expectation (publicTapeLaw pivot (prm row).g (prm row).base (prm row).words
        (prm row).layout (prm row).tower (prm row).ext (prm row).terminal
        (prm row).queryPoint (prm row).foldPoint) test := by
  rw [sharedRootRowTapes, commonRowTapeLaw_coordinate, rootAttemptGiven_factored, publicTapeLaw]

theorem sharedRootRowTapes_support (rows : ∀ row, RowTape (prm row))
    (h : rows ∈ (sharedRootRowTapes prm).weights.map Prod.fst) :
    ∃ tc : Fin PTOP.CallLawPivot.K → RootTC, ∀ row i, (rows row i).tc = tc i :=
  commonRowTapeLaw_support (fun row => RootAttempt (prm row)) (uniformLaw RootTC)
    (fun row => rootAttemptGiven (prm row)) PTOP.CallLawPivot.K (fun _ a => a.tc)
    (fun row => rootAttemptGiven_support (prm row)) rows h

theorem rowInv1408_commonTC {p q : RowParams pivot F E}
    (a : RowSeed p) (b : RowSeed q) (k : Fin 3)
    (h : ∀ i, (a.publicTape i).tc = (b.publicTape i).tc) :
    rowInv1408 p a k = rowInv1408 q b k := by
  unfold rowInv1408
  simp only [h]

/-- With shared tc, the actual table invariant supplies a single
inventory per owner/tree slot, even under oracle-dependent dispatch. -/
theorem sharedTC_providerCallInventoryDK
    {TSeed Sample TSim : Type}
    (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request
      AspisRR.Table.RplWire Bytes State Unit WalletStore
      WalletStore TSeed Sample TSim)
    (rd : RowDispatch prm T)
    (Env : EnvT F TSeed) (law : Law (DrawT TSeed)) (C : CampT F) (n : Nat) (fallback : Fin m)
    (hCommon : ∀ d ∈ law.weights.map Prod.fst, ∀ (owner : Fin n) (row : Fin m)
      (i : Fin PTOP.CallLawPivot.K),
      ((rd.proj row (d.simSamplerCoins owner.val)).publicTape i).tc =
      ((rd.proj fallback (d.simSamplerCoins owner.val)).publicTape i).tc) :
    AspisRR.FixB.ProviderCallInventoryDK T Env () law C n 1408
      (tableCallS prm T rd Env C)
      (fun d owner k => tableInvOf1408 prm T rd n d owner fallback k) := by
  have h := table_providerCallInventoryDKT_1408 prm T rd Env law C n
  intro d hd owner k
  refine ⟨(h d hd owner k).1 fallback, ?_⟩
  intro H addr
  dsimp only
  intro hshown hinst hroot
  obtain ⟨row, hsub⟩ := (h d hd owner k).2 H addr hshown hinst hroot
  have he : tableInvOf1408 prm T rd n d owner row k =
      tableInvOf1408 prm T rd n d owner fallback k :=
    rowInv1408_commonTC _ _ k (hCommon d hd owner row)
  exact he ▸ hsub

#print axioms rootAttemptGiven_factored
#print axioms sharedRootRowTapes_coordinate
#print axioms sharedRootRowTapes_support
#print axioms rowInv1408_commonTC
#print axioms sharedTC_providerCallInventoryDK
end AspisE2E.F2Morning
