import AspisCampaignTerminalCharge
import AspisR33Decision

/-! Every terminal issued read, including reads before rejection, has one of
the three geometries. The parser-size and sorted-position checks are used. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.Terminal
open FS FS2 AspisR1 AspisOneTx
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
attribute [local instance] Classical.propDecidable

theorem node_terminal (cs : BinMerkle32Path.Children) :
    TerminalAddress (BinMerkle32Path.nodeInput cs) :=
  ⟨Or.inl (BinMerkle32Path.nodeInput_length cs), Or.inl rfl⟩

theorem leaf_terminal (stored : Bytes) (p : Parsed) (hp : parseSummed stored = some p)
    (kind pos : Nat) (hpos : pos < 22) : TerminalAddress (leaf p kind pos) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := opening_fields_summed stored p hp pos hpos
  unfold leaf
  dsimp only
  split_ifs <;> constructor
  · exact Or.inr (Or.inl (by simp [BinMerkle32Leaf.leafInput, h0, h2]))
  · exact Or.inr rfl
  · exact Or.inr (Or.inr (by simp [BinMerkle32Leaf.leafInput, h1, h3]))
  · exact Or.inr rfl
  · exact Or.inr (Or.inr (by simp [BinMerkle32Leaf.leafInput, h4, h5]))
  · exact Or.inr rfl

/-- A syntactic read property, proved for the actual program below. -/
def TerminalReads {A : Type} : Program Bytes State A → Prop
  | .done _ => True
  | .ask a next => TerminalAddress a ∧ ∀ v, TerminalReads (next v)

theorem terminalReads_ite {A : Type} (c : Prop) [Decidable c]
    (x y : Program Bytes State A) (hx : TerminalReads x) (hy : TerminalReads y) :
    TerminalReads (if c then x else y) := by split <;> assumption

theorem terminalReads_bind {A B : Type} (q : Program Bytes State A)
    (f : A → Program Bytes State B) (hq : TerminalReads q)
    (hf : ∀ a, TerminalReads (f a)) : TerminalReads (bind q f) := by
  induction q with
  | done a => exact hf a
  | ask a next ih => exact ⟨hq.1, fun v => ih v (hq.2 v)⟩

theorem terminalReads_eval {A : Type} (q : Program Bytes State A)
    (hq : TerminalReads q) (H : Bytes → State) :
    ∀ cell ∈ (eval H q).1, TerminalAddress cell.1 := by
  induction q with
  | done a => simp [eval]
  | ask a next ih =>
    intro cell hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hq.1
    · exact ih (H a) (hq.2 (H a)) cell hc

attribute [local irreducible] hashLeaves

theorem leaves_terminal (stored : Bytes) (p : Parsed) (hp : parseSummed stored = some p)
    (q : Fin 22 → Fin 262144) (kind : Nat) (ps : List Nat) (rev : Live)
    (hps : ∀ pos ∈ ps, pos < 22) : TerminalReads (hashLeaves p q kind ps rev) := by
  induction ps generalizing rev with
  | nil => simp only [hashLeaves, TerminalReads]
  | cons pos rest ih =>
    rw [hashLeaves]
    refine ⟨leaf_terminal stored p hp kind pos (hps pos (by simp)), ?_⟩
    intro d
    have hh : ∀ x ∈ rest, x < 22 := fun x hx => hps x (List.mem_cons_of_mem pos hx)
    cases rev with
    | nil => exact ih [(index q kind pos,d)] hh
    | cons entry tail =>
      rcases entry with ⟨j,v⟩
      change TerminalReads (if index q kind pos = j then
        if d = v then hashLeaves p q kind rest ((j,v)::tail) else .done none
        else hashLeaves p q kind rest ((index q kind pos,d)::(j,v)::tail))
      apply terminalReads_ite (index q kind pos = j)
        (if d = v then hashLeaves p q kind rest ((j,v)::tail) else .done none)
        (hashLeaves p q kind rest ((index q kind pos,d)::(j,v)::tail))
      · exact terminalReads_ite (d = v) (hashLeaves p q kind rest ((j,v)::tail))
          (.done none) (ih ((j,v)::tail) hh) True.intro
      · exact ih ((index q kind pos,d)::(j,v)::tail) hh

theorem level_terminal (fuel : Nat) (live : Live) (nodes : Bytes) :
    TerminalReads (runLevel fuel live nodes) := by
  induction fuel generalizing live nodes with
  | zero => trivial
  | succ fuel ih =>
    cases live with
    | nil => trivial
    | cons entry rest =>
      rcases entry with ⟨i,v⟩
      cases rest with
      | nil =>
        simp only [runLevel, Bool.false_eq_true, if_false]
        split
        · trivial
        · exact ⟨node_terminal _, fun d => terminalReads_bind _ _ (ih _ _) (fun _ => trivial)⟩
      | cons entry tail =>
        simp only [runLevel]
        split
        · exact ⟨node_terminal _, fun d => terminalReads_bind _ _ (ih _ _) (fun _ => trivial)⟩
        · split
          · trivial
          · exact ⟨node_terminal _, fun d => terminalReads_bind _ _ (ih _ _) (fun _ => trivial)⟩

theorem levels_terminal (h : Nat) (live : Live) (nodes : Bytes) :
    TerminalReads (runLevels h live nodes) := by
  induction h generalizing live nodes with
  | zero => trivial
  | succ h ih =>
    apply terminalReads_bind _ _ (level_terminal _ _ _)
    intro out
    cases out with
    | none => trivial
    | some out => exact ih _ _

theorem tail_terminal (n cap start : Nat) (p : Parsed) (kind : Nat) (live : Live) :
    TerminalReads (tailB n cap start p kind live) := by
  unfold tailB
  dsimp only
  split
  · split
    · unfold verifyInPlaceB
      split
      · exact terminalReads_bind _ _ (levels_terminal _ _ _) (fun _ => trivial)
      · trivial
    · trivial
  · trivial

theorem merged_terminal (stored : Bytes) (p : Parsed) (hp : parseSummed stored = some p)
    (q : Fin 22 → Fin 262144) (kind : Nat) : TerminalReads (verifyMerged p q kind) := by
  unfold verifyMerged slotB
  apply terminalReads_bind _ _ (leaves_terminal stored p hp q kind (sortedAll q kind) [] ?_)
  · intro out
    cases out with
    | none => trivial
    | some live => exact tail_terminal _ _ _ _ _ _
  · intro pos hm
    simpa only [sortedAll, List.mem_mergeSort, List.mem_range] using hm

theorem short_terminal (ps : List (Program Bytes State Bool))
    (hs : ∀ q ∈ ps, TerminalReads q) : TerminalReads (OraclePortShortCircuit.short ps) := by
  induction ps with
  | nil => trivial
  | cons q rest ih =>
    apply terminalReads_bind _ _ (hs q (by simp))
    intro b
    cases b
    · trivial
    · exact ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))

theorem mergedAll_terminal (stored : Bytes) (p : Parsed) (hp : parseSummed stored = some p)
    (q : Fin 22 → Fin 262144) : TerminalReads (verifyMergedAll p q) := by
  apply short_terminal
  intro prog hprog
  obtain ⟨kind,_,rfl⟩ := List.mem_map.mp hprog
  exact merged_terminal stored p hp q kind

theorem decision_terminal (stored : Bytes) (tr : RawCutTranscriptRun.ErasedPrefix)
    (m : RawCutTranscriptRun.ErasedMessage) : TerminalReads (AspisR33.dV_aspisR33 stored tr m) := by
  unfold AspisR33.dV_aspisR33
  split
  · split
    · rename_i p q hp hq
      exact terminalReads_bind _ _ (mergedAll_terminal stored p (parsedS stored tr p hp).1 q)
        (fun _ => trivial)
    · trivial
  · trivial

#print axioms leaf_terminal
#print axioms leaves_terminal
#print axioms level_terminal
#print axioms mergedAll_terminal
#print axioms decision_terminal
end AspisCampaign.Terminal
end
