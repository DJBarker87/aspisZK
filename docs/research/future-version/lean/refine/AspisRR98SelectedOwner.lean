import AspisRR98CandidateDecoder

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round98
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open Round96
attribute [local instance] Classical.propDecidable

/-- One pre-answer root/owner selector for each of the three fixed kinds. -/
def chainSelector (past : Past) (log : List (Bytes × State)) (a : Bytes) (kind : Nat) : Option Selection := do
  let root ← decodeRoot log a kind
  selectOwner past root

theorem published_owner (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round89.HonestRunsClassified code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    (∀ K, firstReads emptyTable (eval K (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ¬ Round56.Collision iv Q z →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
    ∀ f ∈ Round72.cuts H T [] [],
      (∃ w ∈ f.beforeCalls, committedRoot p kind ∈ (Round47.drawn w.publicInput w.history w.call).roots) →
      ∃ s, selectOwner (f.beforeCalls.map Round57.invocationData) (committedRoot p kind) = some s ∧
        OwnerAt (f.beforeCalls.map Round57.invocationData) (committedRoot p kind) s := by
  intro G T z budget accepted noCollision p q kind k v candidate f cut matched
  obtain ⟨w,mem,drawn⟩ := matched
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨after,split⟩ := (Round72.cut_prefix H T [] [] f cut).2
  have whole : z.2.2.2 = f.beforeCalls ++ after := by simpa using split
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  have read : z.2.2.2[i]? = some w := by
    rw [whole]; simpa [List.getElem?_append,bound] using hit
  have chosen : Round56.Candidate D z p q kind i w :=
    ⟨candidate.1,candidate.2.1,candidate.2.2.1,read,drawn⟩
  obtain ⟨id,t,done,rootEvent,b,marker,rest⟩ :=
    (Round95.candidate_witness_composition H x0 iv n c Q sample runs code honest provider law nc pc adv D coins
      budget accepted p q kind i w chosen).resolve_left noCollision
  have owner : OwnerAt (f.beforeCalls.map Round57.invocationData) (committedRoot p kind) (i,id,t) := by
    refine ⟨w.publicInput,w.history,w.call,?_,drawn,?_⟩
    · simp only [List.getElem?_map,hit,Option.map_some,Round57.invocationData]
    · exact ⟨done,18,rootEvent,marker⟩
  obtain ⟨s,selected,owned⟩ := selectOwner_exists _ _ ⟨(i,id,t),owner⟩
  exact ⟨s,selected,owned⟩


theorem verifier_tail_calls {O R : Type} (H : Bytes → State) (origin : VisitTrace.Origin)
    (P : Program Bytes State O) (k : O → R) :
    (run H (seq (VisitTrace.lift (Tape := SRun) origin P) (fun o => .done (k o)))).2.2.2 = [] := by
  induction P with
  | done o => rfl
  | ask a next ih => exact ih (H a)

/-- The root and owner selectors depend on the query and strict prior DATA.
The current answer, accepted q and Invocation.after are not inspected. -/
theorem chainSelector_pre_answer (f g : Round72.QueryCut) (kind : Nat)
    (input : f.address = g.address) (log : f.beforeLog = g.beforeLog)
    (past : f.beforeCalls.map Round57.invocationData = g.beforeCalls.map Round57.invocationData) :
    chainSelector (f.beforeCalls.map Round57.invocationData) f.beforeLog f.address kind =
      chainSelector (g.beforeCalls.map Round57.invocationData) g.beforeLog g.address kind := by
  rw [input,log,past]

#print axioms chainSelector_pre_answer

#print axioms published_owner
#print axioms verifier_tail_calls
end AspisRR.Round98
end
