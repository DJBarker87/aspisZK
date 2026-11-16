import AspisDigOracleDomain
import AspisDigScheduleRun

/-! Finite length domains. The maximum is a property of a program, taken over
all reply branches. No oracle table is filtered. -/
set_option autoImplicit false
-- The constructor-name style linter traverses the enormous finite State type.
set_option linter.constructorNameAsVariable false
noncomputable section
namespace AspisRefine.LengthDomain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleFiniteSupport
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open FS FS2 FS2.Duplex

/-- Conservative selected address cap; not a query-count charge. -/
def verifierLength : Nat := 131072

def Bounded {O : Type} (n : Nat) (p : Program Bytes State O) : Prop :=
  ∀ q ∈ support p, q.length ≤ n

def adversaryLength (P : Prover) : Nat := (support P).sup List.length

theorem adversary_bounded (P : Prover) : Bounded (adversaryLength P) P := by
  intro q hq
  exact Finset.le_sup hq

theorem bounded_done {O : Type} (n : Nat) (o : O) : Bounded n (.done o) := by
  simp [Bounded, support]

theorem bounded_bind {A B : Type} (n : Nat) (p : Program Bytes State A)
    (f : A → Program Bytes State B) (hp : Bounded n p)
    (hf : ∀ a, Bounded n (f a)) : Bounded n (bind p f) := by
  induction p with
  | done a => exact hf a
  | ask q next ih =>
    have hhead : q.length ≤ n := hp q (by simp only [support, Finset.mem_union, Finset.mem_singleton, true_or])
    have hchild (a : State) : Bounded n (next a) :=
      fun s hs => hp s (by
        simp only [support, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
          Finset.mem_univ, true_and]
        exact Or.inr ⟨a, hs⟩)
    intro r hr
    simp only [AspisV8R19.OracleProgramOps.bind, support, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at hr
    rcases hr with rfl | ⟨a,ha⟩
    · exact hhead
    · exact ih a (hchild a) r ha

theorem bounded_mono {O : Type} {n m : Nat} (h : n ≤ m)
    {p : Program Bytes State O} (hp : Bounded n p) : Bounded m p :=
  fun q hq => (hp q hq).trans h

theorem bounded_record {O : Type} (n : Nat) (p : Program Bytes State O)
    (hp : Bounded n p) : Bounded n (OracleProgramRecording.record p) := by
  induction p with
  | done a => exact bounded_done _ _
  | ask q next ih =>
    have hhead : q.length ≤ n := hp q (by simp only [support, Finset.mem_union, Finset.mem_singleton, true_or])
    have hchild (a : State) : Bounded n (next a) :=
      fun s hs => hp s (by
        simp only [support, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
          Finset.mem_univ, true_and]
        exact Or.inr ⟨a, hs⟩)
    intro r hr
    simp only [OracleProgramRecording.record, support, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_univ, true_and] at hr
    rcases hr with rfl | ⟨a,ha⟩
    · exact hhead
    · exact bounded_bind n _ _ (ih a (hchild a))
        (fun _ => bounded_done _ _) r ha

theorem bounded_rename {O : Type} (p : Program (Addr SelectedTranscriptParams.L) State O) :
    Bounded verifierLength (rename Addr.toBytes p) := by
  induction p with
  | done a => exact bounded_done _ _
  | ask q next ih =>
    intro r hr
    simp only [rename, support, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at hr
    rcases hr with rfl | ⟨a,ha⟩
    · exact (List.length_filterMap_le _ _).trans (by change q.val.length ≤ 131072; exact q.property.le)
    · exact ih a r ha

/-- All forty rows, every prefix and every message supplier, including rejected
model message constructors. No successful-oracle or accepted-run premise. -/
theorem rows_bounded (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (pf : LiteralByteProtocol.Proof) (k i : Nat) (P : LiteralTranscript.Prefix) :
    Bounded verifierLength (AspisR33.rowsR33 (AspisR33.pr D) stored pf k i P) := by
  rw [← Operations.run_eq, ← ScheduleRun.bounded_eq]
  exact bounded_rename _

/-- Pending P1-MERKLE input-length interface, solely for the Merkle program. -/
def MerkleFact_inputLength : Prop :=
  ∀ (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144),
    Bounded verifierLength (AspisOneTx.verifyMergedAll p q)

theorem decision_bounded (MerkleFact_inputLength : MerkleFact_inputLength)
    (stored : Bytes) (tr : RawCutTranscriptRun.ErasedPrefix)
    (m : RawCutTranscriptRun.ErasedMessage) :
    Bounded verifierLength (AspisR33.dV_aspisR33 stored tr m) := by
  unfold AspisR33.dV_aspisR33
  split
  · split
    · exact bounded_bind _ _ _ (MerkleFact_inputLength _ _) (fun _ => bounded_done _ _)
    · exact bounded_done _ _
  · exact bounded_done _ _

theorem verifier_bounded (MerkleFact_inputLength : MerkleFact_inputLength)
    (D : LiteralByteProtocol.Decoder) (input : Input) :
    Bounded verifierLength (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input) := by
  apply bounded_bind
  · exact rows_bounded D _ _ _ _ _
  · intro tr
    exact decision_bounded MerkleFact_inputLength _ _ _

/-- Domain L(P,V), retaining the original adversary and its query budget. -/
def lengthLimit (P : Prover) : Nat := max (adversaryLength P) verifierLength

theorem experiment_bounded (MerkleFact_inputLength : MerkleFact_inputLength)
    (D : LiteralByteProtocol.Decoder) (P : Prover) :
    Bounded (lengthLimit P) (AspisR33.exp D P) := by
  have hv : ∀ input, Bounded (lengthLimit P)
      (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input) :=
    fun input => bounded_mono (Nat.le_max_right _ _) (verifier_bounded MerkleFact_inputLength D input)
  have ho : ∀ R : Prover, Bounded (lengthLimit P) R →
      Bounded (lengthLimit P) (AspisR33.HitMass.original D AspisR33.dV_aspisR33 R) := by
    intro R hR
    exact bounded_bind _ _ _ hR (fun input => bounded_bind _ _ _ (hv input)
      (fun _ => bounded_done _ _))
  have hc : Bounded (lengthLimit P) (canon P) :=
    bounded_bind _ _ _ (bounded_mono (Nat.le_max_left _ _) (adversary_bounded P))
      (fun _ => bounded_done _ _)
  apply bounded_bind
  · apply ho
    apply bounded_bind
    · exact bounded_record _ _ (ho _ hc)
    · exact fun _ => bounded_done _ _
  · exact fun _ => bounded_done _ _

/-- Every byte string up to n, with no dependence on its oracle reply. -/
def domain (n : Nat) : Finset Bytes :=
  Finset.univ.biUnion fun k : Fin (n+1) =>
    Finset.univ.image (fun f : Fin k.val → Fin 256 => List.ofFn f)

theorem mem_domain (n : Nat) (q : Bytes) : q ∈ domain n ↔ q.length ≤ n := by
  simp only [domain, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨k,f,_,rfl⟩
    simp only [List.length_ofFn]
    omega
  · intro h
    refine ⟨⟨q.length, by omega⟩, (fun j => q[j.val]), ?_⟩
    exact List.ofFn_get q

theorem experiment_domain (MerkleFact_inputLength : MerkleFact_inputLength)
    (D : LiteralByteProtocol.Decoder) (P : Prover) :
    support (AspisR33.exp D P) ⊆ domain (lengthLimit P) := by
  intro q hq
  exact (mem_domain _ _).mpr (experiment_bounded MerkleFact_inputLength D P q hq)

#print axioms adversary_bounded
#print axioms bounded_done
#print axioms bounded_bind
#print axioms bounded_mono
#print axioms bounded_record
#print axioms bounded_rename
#print axioms rows_bounded
#print axioms decision_bounded
#print axioms verifier_bounded
#print axioms experiment_bounded
#print axioms mem_domain
#print axioms experiment_domain
end AspisRefine.LengthDomain
