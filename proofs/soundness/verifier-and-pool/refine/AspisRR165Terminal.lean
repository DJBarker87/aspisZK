import AspisRR165Accepted

/-! Authorized event-definition revision (Round63 lead ruling). The original
label-window event is retained. The added branch charges proof-preimage queries
by the accepted terminal verifier; it has no probability bound here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round165
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57 Round58 Round59 Round50 Round61
open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
open Round64
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
attribute [local instance] Classical.propDecidable

/-- Every authenticated accepted opening is either in the historical union
or charged by the revised event. No first-definer type is excluded. -/
theorem information_or_terminal (H : Bytes → State) (G : Trace SRun Outcome)
    (D : LiteralByteProtocol.Decoder) (p : Parsed) (q : Fin 22 → Fin 262144)
    (kind k : Nat) (v : Invocation SRun) (id : CommitmentId) (t : Tree)
    (j pos : Nat) (l : Leaf)
    (candidate : Round56.Candidate D (VisitTrace.run H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)) p q kind k v)
    (built : Round56.Instance v id t (committedRoot p kind))
    (accepted : (eval H (VisitTrace.erase (VisitTrace.experiment D AspisR33.dV_aspisR33 G))).2.2 = true)
    (bound : pos < 22)
    (read : Round56.LeafRead (VisitTrace.run H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)) v j t l)
    (hi : l.instanceId = id) (hr : l.root = committedRoot p kind)
    (addr : l.address = leaf p kind pos) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    (∃ root, l.label ∈ labels (scan H T) (scan H T).length id root) ∨
      Round164.TerminalArm D (VisitTrace.run H T) := by
  intro T
  let z := VisitTrace.run H T
  by_cases known : KnownLabel z.2.2.2 id l.label
  · left; exact (known_label_exact H T id l.label).mp known
  right
  refine ⟨p,q,kind,k,v,id,t,candidate,built,?_⟩
  obtain ⟨actual,ok⟩ := Round64.terminal_accept H G D accepted
  refine ⟨actual,ok,pos,j,l,bound,read,hi,hr,addr,?_,?_⟩
  · obtain ⟨p',q',parsed,paths⟩ := Round51.accepted_paths D (.done z.2.1.1) (Round56.oracle z) ok
    have same : p' = p := Option.some.inj (parsed.symm.trans candidate.1)
    subst p'
    obtain ⟨path,_,reads⟩ := paths kind candidate.2.2.1 pos bound
    have mem := reads (leaf p kind pos) (by simp [BinMerkle32Leaf.fullTrace])
    have logged := List.mem_of_getElem? read.choose_spec.choose_spec.choose_spec.choose_spec.2.2
    have consistent : ∀ av ∈ z.1, av.2 = H av.1 := by
      rw [congrArg Prod.fst (run_projection H T)]
      exact FS.eval_consistent H _
    have answer : Round56.oracle z l.address = l.label :=
      (OracleProgramReplay.oracleOf_eq H z.1 consistent l.address
        (List.mem_map.mpr ⟨(l.address,l.label),logged,rfl⟩)).trans (consistent _ logged).symm
    rw [addr] at answer
    simpa only [terminal,answer] using mem
  · simpa only [hi] using known

/-- The reused-accept opening decomposition uses the terminal arm alone.
This local coverage statement includes every first-definer case and introduces
no condition on the adversary. It does not change the downstream residual. -/
theorem accepted_first_definer_terminal_cases (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round54.HonestCodeWellFormed2 code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v ∧
      (Round56.Collision iv Q z ∨
        ∃ (id : CommitmentId) (t : Tree) (done rootEvent : Nat) (b : TreeBuild 18),
          v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
          b.event = rootEvent ∧ b.root = committedRoot p kind ∧
          b.valid v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
          (∀ pos, pos < 22 → ∃ j l, l.instanceId = id ∧ l.root = committedRoot p kind ∧
            l.address = leaf p kind pos ∧ (j,l) ∈ b.leaves ∧
            Round56.LeafRead z v j t l ∧
            ClassifiedLeaf x0 (scan H T) z v id t (leaf p kind pos) ∧
            (Round56.ReuseAt z id (leaf p kind pos) ∨
              Round56.OutsideAt z v id t (leaf p kind pos) ∨
              (∃ root, l.label ∈ labels (scan H T) (scan H T).length id root) ∨
              Round164.TerminalArm D z)) ∧
          (∀ pos, pos < 22 → Round56.ReuseAt z id (leaf p kind pos) → Round56.Reuse D z) ∧
          (∀ pos, pos < 22 → Round56.OutsideAt z v id t (leaf p kind pos) → Round56.Outside D z)) := by
  intro G T z budget accepted
  obtain ⟨p,q,kind,k,v,candidate,result⟩ :=
    accepted_witness_composition H x0 iv n c Q sample runs code honest provider law
      nc pc adv D coins budget accepted
  refine ⟨p,q,kind,k,v,candidate,?_⟩
  rcases result with collision | ⟨id,t,done,rootEvent,b,marker,eventEq,rootEq,valid,leaves,reuse,outside⟩
  · exact Or.inl collision
  right
  refine ⟨id,t,done,rootEvent,b,marker,eventEq,rootEq,valid,?_,reuse,outside⟩
  intro pos bound
  obtain ⟨j,l,hi,hr,addr,mem,read,classified⟩ := leaves pos bound
  refine ⟨j,l,hi,hr,addr,mem,read,classified,?_⟩
  exact Or.inr (Or.inr (information_or_terminal H G D p q kind k v id t j pos l
    candidate ⟨done,18,rootEvent,marker⟩ accepted.1 bound read hi hr addr))


#print axioms information_or_terminal
#print axioms accepted_first_definer_terminal_cases
end AspisRR.Round165
end
