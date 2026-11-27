import AspisRR111PrefixScanner
import AspisRR111IndexedEvent

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round111
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace Round102 Round110
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- A start is certified solely by the chain producers in the strict prefix. -/
def ChainStart (log : List (Bytes × State)) (address : Bytes) (d : Nat)
    (start : State) : Prop :=
  ∃ (x : Public) (a : Bytes) (k : Round84.Kind) (s : Nat → State),
    Round84.Frame x k a ∧ k ≠ .advance ∧ (a,s 0) ∈ log ∧
    (∀ n, n < d → (Fixed.advanceInput (s n),s (n+1)) ∈ log) ∧
    address = Fixed.challengeInput (s d) ∧ s 0 = start

/-- Prefix-only choice, with no scanner result, oracle, or coverage input. -/
def selectedStart (f : Round105.Prefix) (s : Round105.Selection) : State :=
  if h : ∃ start, ChainStart f.log f.address s.block.val start then Classical.choose h
  else default

theorem selectedStart_spec (f : Round105.Prefix) (s : Round105.Selection)
    (eligible : Eligible' f s) : ChainStart f.log f.address s.block.val (selectedStart f s) := by
  obtain ⟨x,a,k,states,frame,nonAdvance,start,steps,address⟩ := eligible.2
  have existsStart : ∃ start, ChainStart f.log f.address s.block.val start :=
    ⟨states 0,x,a,k,states,frame,nonAdvance,start,steps,address,rfl⟩
  simp only [selectedStart,dif_pos existsStart]
  exact Classical.choose_spec existsStart

/-- Off the existing collision event, prefix certificates at the selected
address and block have the same absorb and hence the same starting answer. -/
theorem chainStart_unique {O : Type} (H : Bytes → State) (iv : State) (Q : Nat)
    (v : View Bytes State O) (log : List (Bytes × State))
    (sub : ∀ av ∈ log, av ∈ v.1) (consistent : ∀ av ∈ v.1, av.2 = H av.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (noColl : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (address : Bytes) (d : Fin 8) (leftStart rightStart : State)
    (left : ChainStart log address d.val leftStart)
    (right : ChainStart log address d.val rightStart) : leftStart = rightStart := by
  obtain ⟨x,a,ka,s,fa,na,ra,sa,aa,leftEq⟩ := left
  obtain ⟨y,b,kb,t,fb,nb,rb,sb,ab,rightEq⟩ := right
  have cp : ∀ av ∈ log, av.2 = H av.1 := fun av mem => consistent av (sub av mem)
  have es := prefixChain_states H log cp a s d.val ra sa
  have et := prefixChain_states H log cp b t d.val rb sb
  have read (a : Bytes) (s : State) (h : (a,s) ∈ log) : Read v.1 a :=
    List.mem_map.mpr ⟨_,sub _ h,rfl⟩
  have eq := chain_overlap_prefix H iv Q v consistent budget noColl x y a b ka kb fa fb na nb
    (read _ _ ra) (read _ _ rb) d.val d.val d.isLt d.isLt
    (fun n hn => by rw [← es n (by omega)]; exact read _ _ (sa n hn))
    (fun n hn => by rw [← et n (by omega)]; exact read _ _ (sb n hn))
    (by rw [← es _ (le_refl _),← et _ (le_refl _),← aa,← ab])
  exact leftEq.symm.trans ((cp _ ra).trans ((congrArg H eq.1).trans ((cp _ rb).symm.trans rightEq)))

theorem selected_scanner_inside {O : Type} (H : Bytes → State) (iv : State) (Q : Nat)
    (v : View Bytes State O) (f : Round72.QueryCut) (s : Round105.Selection)
    (sub : ∀ av ∈ f.beforeLog, av ∈ v.1) (consistent : ∀ av ∈ v.1, av.2 = H av.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (noColl : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (eligible : Eligible' (Round105.prefixOfCut f) s)
    (inside : ChainInside H f.beforeLog f.address s.block.val
      (Round73.opened f (s.owner.2.1,s.kind.val))) :
    ScannerInside H (selectedStart (Round105.prefixOfCut f) s)
      (Round73.opened f (s.owner.2.1,s.kind.val)) := by
  obtain ⟨x,a,k,states,frame,nonAdvance,start,steps,address,scanned⟩ := inside
  have eq := chainStart_unique H iv Q v f.beforeLog sub consistent budget noColl f.address
    s.block (states 0) (selectedStart (Round105.prefixOfCut f) s)
    ⟨x,a,k,states,frame,nonAdvance,start,steps,address,rfl⟩
    (selectedStart_spec (Round105.prefixOfCut f) s eligible)
  rwa [← eq]

/-- E_i on the same execution: deterministic slot and prefix selector, its
Eligible', and its selected chain's actual bounded scanner output inside S.
No candidate proof, accepted vector, or post-selected branch is an input. -/
def E_i (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (T : Trace SRun (Outcome × Bool)) (i : Nat) : Prop :=
  ∃ f s, slotCut D H T i = some f ∧
    Round110.selector (Round105.prefixOfCut f) = some s ∧
    Eligible' (Round105.prefixOfCut f) s ∧
    ScannerInside (Round56.oracle (run H T)) (selectedStart (Round105.prefixOfCut f) s)
      (Round73.opened f (s.owner.2.1,s.kind.val))

#print axioms selectedStart_spec
#print axioms chainStart_unique
#print axioms selected_scanner_inside
end AspisRR.Round111
end
