import AspisRR110PrefixOverlap
import AspisRR107ChosenResidual

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round110
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open Round102 AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Logged producers through d only. Every answer is in the supplied prefix;
there is no oracle, current answer, or future suffix parameter. -/
def PrefixChain (log : List (Bytes × State)) (address : Bytes) (d : Nat) : Prop :=
  ∃ (x : Public) (a : Bytes) (k : Round84.Kind) (s : Nat → State),
    Round84.Frame x k a ∧ k ≠ .advance ∧ (a,s 0) ∈ log ∧
    (∀ n, n < d → (Fixed.advanceInput (s n),s (n+1)) ∈ log) ∧
    address = Fixed.challengeInput (s d)

/-- Genuine prefix strengthening; no agreement or coverage field. -/
def Eligible' (f : Round105.Prefix) (s : Round105.Selection) : Prop :=
  Round105.Eligible f s ∧ PrefixChain f.log f.address s.block.val

def selector (f : Round105.Prefix) : Option Round105.Selection :=
  if h : ∃ s, Eligible' f s then some (Classical.choose h) else none

theorem selector_spec (f : Round105.Prefix) (s : Round105.Selection)
    (selected : selector f = some s) : Eligible' f s := by
  unfold selector at selected
  split at selected
  · rename_i h
    rw [← Option.some.inj selected]
    exact Classical.choose_spec h
  · contradiction

theorem selector_exists (f : Round105.Prefix) (h : ∃ s, Eligible' f s) :
    ∃ s, selector f = some s ∧ Eligible' f s :=
  ⟨Classical.choose h,by simp only [selector,dif_pos h],Classical.choose_spec h⟩

def selectProgram {O : Type} (i : Nat) (T : VisitTrace.Trace SRun O) :
    Program Bytes State (Option Round105.Selection) :=
  bind (Round105.prefixProgram i T [] []) (fun f => .done (f.bind selector))

theorem selectProgram_eval {O : Type} (H : Bytes → State)
    (T : VisitTrace.Trace SRun O) (i : Nat) :
    (eval H (selectProgram i T)).2 =
      (((Round72.cuts H T [] [])[i]?).map Round105.prefixOfCut).bind selector := by
  simp only [selectProgram,eval_bind,eval]
  rw [show (eval H (Round105.prefixProgram i T [] [])).2 =
    ((Round72.cuts H T [] [])[i]?).map Round105.prefixOfCut from
      Round105.prefixProgram_eval H T i [] []]

/-- Replay the logged chain using any oracle consistent with this log. -/
theorem prefixChain_states (H : Bytes → State) (log : List (Bytes × State))
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (a : Bytes) (s : Nat → State) (d : Nat)
    (start : (a,s 0) ∈ log)
    (steps : ∀ n, n < d → (Fixed.advanceInput (s n),s (n+1)) ∈ log) :
    ∀ n, n ≤ d → s n = chainState H a n := by
  intro n
  induction n with
  | zero => intro _; exact consistent _ start
  | succ n ih =>
    intro bound
    have step := consistent _ (steps n (by omega))
    change s (n+1) = H (Fixed.advanceInput (s n)) at step
    rw [step,ih (by omega)]
    rfl

/-- Both chains are in the strict prefix. The containing log supplies only
consistency, its existing budget and the existing collision exclusion. -/
theorem prefixChain_unique {O : Type} (H : Bytes → State) (iv : State) (Q : Nat)
    (v : View Bytes State O) (log : List (Bytes × State))
    (sub : ∀ av ∈ log, av ∈ v.1)
    (consistent : ∀ av ∈ v.1, av.2 = H av.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (noColl : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (address : Bytes) (i j : Fin 8)
    (left : PrefixChain log address i.val) (right : PrefixChain log address j.val) : i = j := by
  obtain ⟨x,a,ka,s,fa,na,ra,sa,aa⟩ := left
  obtain ⟨y,b,kb,t,fb,nb,rb,sb,ab⟩ := right
  have cp : ∀ av ∈ log, av.2 = H av.1 := fun av mem => consistent av (sub av mem)
  have es := prefixChain_states H log cp a s i.val ra sa
  have et := prefixChain_states H log cp b t j.val rb sb
  have read (a : Bytes) (s : State) (h : (a,s) ∈ log) : Read v.1 a :=
    List.mem_map.mpr ⟨_,sub _ h,rfl⟩
  have eq := chain_overlap_prefix H iv Q v consistent budget noColl x y a b ka kb fa fb na nb
    (read _ _ ra) (read _ _ rb) i.val j.val i.isLt j.isLt
    (fun n hn => by rw [← es n (by omega)]; exact read _ _ (sa n hn))
    (fun n hn => by rw [← et n (by omega)]; exact read _ _ (sb n hn))
    (by rw [← es _ (le_refl _),← et _ (le_refl _),← aa,← ab])
  exact Fin.ext eq.2

#print axioms selector_spec
#print axioms selector_exists
#print axioms selectProgram_eval
#print axioms prefixChain_states
#print axioms prefixChain_unique
end AspisRR.Round110
end
