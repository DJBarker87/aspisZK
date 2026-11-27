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

/-- A single bounded request, with every reply branch retained. -/
theorem bounded_ask {O : Type} (n : Nat) (q : Bytes)
    (next : State → Program Bytes State O) (hq : q.length ≤ n)
    (hn : ∀ a, Bounded n (next a)) : Bounded n (.ask q next) := by
  intro r hr
  simp only [support, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_biUnion, Finset.mem_univ, true_and] at hr
  rcases hr with rfl | ⟨a,ha⟩
  · exact hq
  · exact hn a r ha

open OraclePortFrozenOrder in
theorem merkle_level_bounded (fuel : Nat) (live : Live) (nodes : Bytes) :
    Bounded verifierLength (runLevel fuel live nodes) := by
  induction fuel generalizing live nodes with
  | zero => exact bounded_done _ _
  | succ fuel ih =>
    have step (cs : BinMerkle32Path.Children) (rest : Live) (ns : Bytes)
        (i : Nat) : Bounded verifierLength
          (.ask (BinMerkle32Path.nodeInput cs) fun d =>
            bind (runLevel fuel rest ns) fun out =>
              .done (out.map fun x => ((i/2,d)::x.1,x.2))) := by
      apply bounded_ask
      · rw [BinMerkle32Path.nodeInput_length]; exact (by decide : 66 ≤ verifierLength)
      · intro d
        exact bounded_bind _ _ _ (ih _ _) (fun _ => bounded_done _ _)
    cases live with
    | nil => exact bounded_done _ _
    | cons item rest =>
      rcases item with ⟨i,v⟩
      cases rest with
      | nil =>
        simp only [runLevel, Bool.false_eq_true, ↓reduceIte]
        split
        · exact bounded_done _ _
        · exact step _ _ _ _
      | cons item tail =>
        rcases item with ⟨j,w⟩
        simp only [runLevel]
        split
        · exact step _ _ _ _
        · split
          · exact bounded_done _ _
          · exact step _ _ _ _

open OraclePortFrozenOrder in
theorem merkle_levels_bounded (h : Nat) (live : Live) (nodes : Bytes) :
    Bounded verifierLength (runLevels h live nodes) := by
  induction h generalizing live nodes with
  | zero => exact bounded_done _ _
  | succ h ih =>
    apply bounded_bind _ _ _ (merkle_level_bounded _ _ _)
    intro out
    cases out with
    | none => exact bounded_done _ _
    | some pair => exact ih _ _

theorem merkle_leaf_length (p : OraclePortCompactDraft.Parsed) (kind pos : Nat) :
    (OraclePortSelectedDraft.leaf p kind pos).length ≤ 514 := by
  unfold OraclePortSelectedDraft.leaf
  dsimp only
  have takeBound (b : Bytes) (n : Nat) : (b.take n).length ≤ n := List.length_take_le _ _
  split
  all_goals try split
  all_goals
    simp only [BinMerkle32Leaf.leafInput, List.length_cons, List.length_append,
      OraclePortCompactDraft.slice]
  all_goals
    (have h1 := takeBound (OraclePortSelectedDraft.opening p pos) 480
     have h2 := takeBound ((OraclePortSelectedDraft.opening p pos).drop 608) 32
     have h3 := takeBound ((OraclePortSelectedDraft.opening p pos).drop 480) 128
     have h4 := takeBound ((OraclePortSelectedDraft.opening p pos).drop 640) 32
     have h5 := takeBound ((OraclePortSelectedDraft.opening p pos).drop 672) 128
     have h6 := takeBound ((OraclePortSelectedDraft.opening p pos).drop 800) 32
     omega)

open OraclePortFrozenOrder in
theorem merkle_leaves_bounded (p : OraclePortCompactDraft.Parsed)
    (q : Fin 22 → Fin 262144) (kind : Nat) (ps : List Nat) (rev : Live) :
    Bounded verifierLength (hashLeaves p q kind ps rev) := by
  induction ps generalizing rev with
  | nil => exact bounded_done _ _
  | cons pos rest ih =>
    apply bounded_ask
    · exact (merkle_leaf_length p kind pos).trans (by decide)
    · intro d
      cases rev with
      | nil => exact ih _
      | cons item tail =>
        rcases item with ⟨j,v⟩
        dsimp only
        split
        · split
          · exact ih _
          · exact bounded_done _ _
        · exact ih _

/-- Model-side length fact, proved on all Parsed values, including short wires.
Leaves are at most 514 bytes; every binary node request is exactly 65 bytes. -/
theorem MerkleFact_inputLength (p : OraclePortCompactDraft.Parsed)
    (q : Fin 22 → Fin 262144) :
    Bounded verifierLength (AspisOneTx.verifyMergedAll p q) := by
  have hi (n : Nat) (root : State) (live : OraclePortFrozenOrder.Live) (nodes : Bytes) :
      Bounded verifierLength (AspisOneTx.verifyInPlaceB n root live nodes) := by
    unfold AspisOneTx.verifyInPlaceB
    split
    · exact bounded_bind _ _ _ (merkle_levels_bounded _ _ _) (fun _ => bounded_done _ _)
    · exact bounded_done _ _
  have hm (kind : Nat) : Bounded verifierLength (AspisOneTx.verifyMerged p q kind) := by
    unfold AspisOneTx.verifyMerged AspisOneTx.slotB
    apply bounded_bind _ _ _ (merkle_leaves_bounded _ _ _ _ _)
    intro out
    cases out with
    | none => exact bounded_done _ _
    | some live =>
      unfold AspisOneTx.tailB
      dsimp only
      split
      · split
        · exact hi _ _ _ _
        · exact bounded_done _ _
      · exact bounded_done _ _
  have hs (ps : List (Program Bytes State Bool))
      (hp : ∀ v ∈ ps, Bounded verifierLength v) :
      Bounded verifierLength (OraclePortShortCircuit.short ps) := by
    induction ps with
    | nil => exact bounded_done _ _
    | cons v rest ih =>
      apply bounded_bind _ _ _ (hp v (List.mem_cons_self))
      intro ok
      cases ok with
      | false => exact bounded_done _ _
      | true => exact ih (fun v hv => hp v (List.mem_cons_of_mem _ hv))
  apply hs
  intro v hv
  simp only [AspisOneTx.mergedPrograms, List.mem_map] at hv
  obtain ⟨kind,_,rfl⟩ := hv
  exact hm kind

theorem decision_bounded (stored : Bytes) (tr : RawCutTranscriptRun.ErasedPrefix)
    (m : RawCutTranscriptRun.ErasedMessage) :
    Bounded verifierLength (AspisR33.dV_aspisR33 stored tr m) := by
  unfold AspisR33.dV_aspisR33
  split
  · split
    · exact bounded_bind _ _ _ (MerkleFact_inputLength _ _) (fun _ => bounded_done _ _)
    · exact bounded_done _ _
  · exact bounded_done _ _

theorem verifier_bounded (D : LiteralByteProtocol.Decoder) (input : Input) :
    Bounded verifierLength (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input) := by
  apply bounded_bind
  · exact rows_bounded D _ _ _ _ _
  · intro tr
    exact decision_bounded _ _ _

/-- Domain L(P,V), retaining the original adversary and its query budget. -/
def lengthLimit (P : Prover) : Nat := max (adversaryLength P) verifierLength

theorem experiment_bounded (D : LiteralByteProtocol.Decoder) (P : Prover) :
    Bounded (lengthLimit P) (AspisR33.exp D P) := by
  have hv : ∀ input, Bounded (lengthLimit P)
      (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input) :=
    fun input => bounded_mono (Nat.le_max_right _ _) (verifier_bounded D input)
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

theorem experiment_domain (D : LiteralByteProtocol.Decoder) (P : Prover) :
    support (AspisR33.exp D P) ⊆ domain (lengthLimit P) := by
  intro q hq
  exact (mem_domain _ _).mpr (experiment_bounded D P q hq)

#print axioms adversary_bounded
#print axioms bounded_done
#print axioms bounded_bind
#print axioms bounded_mono
#print axioms bounded_record
#print axioms bounded_rename
#print axioms rows_bounded
#print axioms bounded_ask
#print axioms merkle_level_bounded
#print axioms merkle_levels_bounded
#print axioms merkle_leaf_length
#print axioms merkle_leaves_bounded
#print axioms MerkleFact_inputLength
#print axioms decision_bounded
#print axioms verifier_bounded
#print axioms experiment_bounded
#print axioms mem_domain
#print axioms experiment_domain
end AspisRefine.LengthDomain
