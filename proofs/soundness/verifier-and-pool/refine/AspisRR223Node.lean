import AspisRR223Entry

/-! Round 223, item 2 (decodable addresses): which addresses of the log can be decoded by `decFinal`.

`NodeInert L`: no address that is a node address of an entry of `L` decodes at a table whose cells
lie in `L`.  Two sufficient conditions are proved:
* `NodeInert.of_notEv`: the log has no two answers related by the shift (`Ev`, round 216; its mass
  is charged by round 216's `Ev_mass`);
* `NodeInert.of_sep`: `NodeSepModel`, that `decFinal` rejects `Fixed.nodeAddress l r` at every
  table.  This is the named assumption `NodeTagSeparated` for the model's node address.  It does
  NOT hold for the model's present `Fixed.nodeAddress` (`0x12 || l || r`: round 215's
  `node_parse_witness` and round 216's `node_decodes_anchor` show a node address can decode at a
  table holding a cell with the answer `shiftS l`); it is the property of the redesigned node
  format `0x12 || l || 0xFF || r`, whose model (`nodeC 0xFF`) is RR-KS round 9's
  `nodeC_ff_separated`.

`decodable_class`: an address that decodes at a table whose cells lie in an inert log is not a
sampler or leaf address, not a challenge input and not a node address of the log.
`run_log_consistent`: every log entry of a trace is the oracle's answer. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round223
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round215 AspisRR.Round216
attribute [local instance] Classical.propDecidable

theorem eval_log_consistent {O : Type} (H : Bytes → State) (P : Program Bytes State O) :
    ∀ q ∈ (eval H P).1, q.2 = H q.1 := by
  induction P with
  | done o => simp [eval]
  | ask a next ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hm
    · rfl
    · exact ih (H a) q hm

theorem run_log_consistent {O : Type} (H : Bytes → State) (P : Trace SRun O) :
    ∀ q ∈ (run H P).1, q.2 = H q.1 := by
  intro q hq
  have h1 : (run H P).1 = (eval H (VisitTrace.erase P)).1 := congrArg Prod.fst (run_projection H P)
  rw [h1] at hq
  exact eval_log_consistent H _ q hq

/-- The cells of the table before the first read of `a` are cells of the trace (or of the start
table). -/
theorem tableBefore_cells (a : Bytes) :
    ∀ (t : Table Bytes State) (L : List (Bytes × State)) (b : Bytes) (v : State),
      tableBefore t L a b = some v → t b = some v ∨ (b, v) ∈ L := by
  intro t L
  induction L generalizing t with
  | nil => intro b v h; exact Or.inl h
  | cons q rest ih =>
    obtain ⟨i, w⟩ := q
    intro b v h
    by_cases hia : i = a
    · simp only [tableBefore, hia, if_true] at h
      exact Or.inl h
    · simp only [tableBefore, hia, if_false] at h
      rcases ih (put t i w) b v h with h' | h'
      · by_cases hbi : b = i
        · subst hbi
          simp only [put, if_true] at h'
          have : w = v := Option.some.inj h'
          subst this
          exact Or.inr (List.mem_cons_self ..)
        · simp only [put, hbi, if_false] at h'
          exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem _ h')

/-- No node address of the log decodes at a table whose cells lie in the log. -/
def NodeInert (L : List (Bytes × State)) : Prop :=
  ∀ a, NodeAddr L a → ∀ T : Table Bytes State, (∀ b w, T b = some w → (b, w) ∈ L) →
    AspisRows40.FinalStarts.decFinal a T = none

theorem NodeInert.of_notEv (L : List (Bytes × State)) (hE : ¬ Ev L) : NodeInert L := by
  intro a ⟨l, r, c, ea, hc⟩ T hT
  subst ea
  by_contra hne
  obtain ⟨b, hb⟩ := node_decodes_anchor l r T hne
  exact hE ⟨_, hT b _ hb, (c, l), hc, rfl⟩

/-- The named assumption `NodeTagSeparated`, for the model's node address. -/
def NodeSepModel : Prop :=
  ∀ (l r : State) (T : Table Bytes State),
    AspisRows40.FinalStarts.decFinal (AspisRR.Fixed.nodeAddress l r) T = none

theorem NodeInert.of_sep (L : List (Bytes × State)) (h : NodeSepModel) : NodeInert L := by
  intro a ⟨l, r, c, ea, hc⟩ T hT
  subst ea
  exact h l r T

/-- A decodable address is not a sampler, leaf or challenge address, and is not a node address of
an inert log. -/
theorem decodable_class (L : List (Bytes × State)) (hI : NodeInert L) (a : Bytes)
    (T : Table Bytes State) (hT : ∀ b w, T b = some w → (b, w) ∈ L)
    (hdec : AspisRows40.FinalStarts.decFinal a T ≠ none) :
    liveB a ∧ ¬ LeafShape a ∧ ¬ ChalShape a ∧ ¬ NodeAddr L a := by
  refine ⟨not_not.mp (fun h => hdec (hdead_live a h T)), fun h => hdec (decFinal_none_leaf a h T),
    fun ⟨s, h⟩ => hdec (by rw [h]; exact challenge_dead s T), fun h => hdec (hI a h T hT)⟩
  
#print axioms run_log_consistent
#print axioms tableBefore_cells
#print axioms NodeInert.of_notEv
#print axioms NodeInert.of_sep
#print axioms decodable_class
end AspisRR.Round223
end
