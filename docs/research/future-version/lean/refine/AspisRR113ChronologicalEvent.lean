import AspisRR113ChainReceipt

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round113
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.VisitTrace Round102 Round110 Round111
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Prefix-only absorb selection. The witness contains only logged producers,
frames and the current address; no current answer or scanner result. -/
def AbsorbAt (f : Round105.Prefix) (s : Round105.Selection) (a : Bytes) : Prop :=
  ∃ (x : Public) (k : Round84.Kind) (states : Nat → State),
    Round84.Frame x k a ∧ k ≠ .advance ∧ (a,states 0) ∈ f.log ∧
    (∀ n, n < s.block.val → (Fixed.advanceInput (states n),states (n+1)) ∈ f.log) ∧
    f.address = Fixed.challengeInput (states s.block.val)

def selectedAbsorb (f : Round105.Prefix) (s : Round105.Selection) : Bytes :=
  if h : ∃ a, AbsorbAt f s a then Classical.choose h else []

theorem selectedAbsorb_spec (f : Round105.Prefix) (s : Round105.Selection)
    (eligible : Eligible' f s) : AbsorbAt f s (selectedAbsorb f s) := by
  obtain ⟨x,a,k,states,frame,na,start,steps,address⟩ := eligible.2
  have existsA : ∃ a, AbsorbAt f s a := ⟨a,x,k,states,frame,na,start,steps,address⟩
  simp only [selectedAbsorb,dif_pos existsA]
  exact Classical.choose_spec existsA

/-- Cache obtained by the actual chronological prefix, including repeated reads. -/
def prefixTable (log : List (Bytes × State)) : Table Bytes State :=
  log.foldl (fun t av => put t av.1 av.2) emptyTable

theorem prefixTable_absent (log : List (Bytes × State)) (a : Bytes)
    (absent : ∀ value, (a,value) ∉ log) : prefixTable log a = none := by
  have fold : ∀ (xs : List (Bytes × State)) (t : Table Bytes State),
      (∀ value, (a,value) ∉ xs) → t a = none →
      xs.foldl (fun t av => put t av.1 av.2) t a = none := by
    intro xs
    induction xs with
    | nil => intro t _ ht; exact ht
    | cons av xs ih =>
      intro t no ht
      apply ih (put t av.1 av.2) (fun v h => no v (List.mem_cons_of_mem _ h))
      have ne : a ≠ av.1 := by
        intro eq
        exact no av.2 (by rw [eq]; exact List.mem_cons_self)
      simp only [put,if_neg ne,ht]
  exact fold log emptyTable absent rfl

/-- Paid origins, or the ONE existing final slot at its exact chronological
index. This definition does not assert a stopping-time or probability law. -/
def PaidOrFinal (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (T : Trace SRun (Outcome × Bool)) (j : Nat) (f : Round72.QueryCut) : Prop :=
  (f.origin = .adversary ∨ f.origin = .sampler) ∨
    (j = finalIndex D (run H T) ∧ f.origin = .verifier ∧ f.beforeCalls = (run H T).2.2.2)

/-- E'_j at the chronological query j. The full logged-chain, all-eight
initial absence, read budget and no-Collision conditions remain INSIDE the
Round102 event, together with the selected owner's raw scanner containment. -/
def E'_j (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (H : Bytes → State) (T : Trace SRun (Outcome × Bool)) (j : Nat) : Prop :=
  ∃ (f : Round72.QueryCut) (s : Round105.Selection),
    (Round72.cuts H T [] [])[j]? = some f ∧ f.beforeLog.length = j ∧
    selector (Round105.prefixOfCut f) = some s ∧
    Eligible' (Round105.prefixOfCut f) s ∧ PaidOrFinal D H T j f ∧
    ChainScannerEvent iv Q f.beforeLog (prefixTable f.beforeLog)
      (selectedAbsorb (Round105.prefixOfCut f) s)
      (RawScannerInside (Round73.opened f (s.owner.2.1,s.kind.val)))
      ((run H T).1.drop j,())

/-- The prefix-selected absorb equals any clean logged chain at its selected
coordinate. All parameters here are deterministic receipts, not new game premises. -/
theorem selectedAbsorb_eq (H : Bytes → State) (iv : State) (Q : Nat)
    (log : List (Bytes × State)) (f : Round72.QueryCut) (s : Round105.Selection)
    (sub : ∀ av ∈ f.beforeLog, av ∈ log)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (budget : firstReads emptyTable log ≤ Q)
    (noColl : ¬ BinCombinedMerkleCollision.Coll iv Q (log,()))
    (eligible : Eligible' (Round105.prefixOfCut f) s)
    (x : Public) (a : Bytes) (frame : Round84.Frame x .opening a)
    (receipt : ChainReceipt a (fun i => chainState H a i.val)
      (fun i => H (Fixed.challengeInput (chainState H a i.val))) (log,()))
    (address : f.address = Fixed.challengeInput (chainState H a s.block.val)) :
    selectedAbsorb (Round105.prefixOfCut f) s = a ∧
      selectedStart (Round105.prefixOfCut f) s = H a := by
  obtain ⟨y,k,states,fr,na,start,steps,addr⟩ :=
    selectedAbsorb_spec (Round105.prefixOfCut f) s eligible
  have cp : ∀ av ∈ f.beforeLog, av.2 = H av.1 := fun av mem => consistent av (sub av mem)
  have eq := prefixChain_states H f.beforeLog cp _ states s.block.val start steps
  have read (b : Bytes) (v : State) (mem : (b,v) ∈ log) : Read log b :=
    List.mem_map.mpr ⟨_,mem,rfl⟩
  have ab := (chain_overlap_prefix H iv Q (log,()) consistent budget noColl y x _ a k .opening
    fr frame na (by intro h; cases h) (read _ _ (sub _ start)) (read _ _ receipt.1)
    s.block.val s.block.val s.block.isLt s.block.isLt
    (fun n hn => by rw [← eq n (by omega)]; exact read _ _ (sub _ (steps n hn)))
    (fun n hn => read _ _ (receipt.2.1 ⟨n,by omega⟩))
    (by rw [← eq _ (le_refl _),← addr]; exact address)).1
  have canonical : ChainStart log f.address s.block.val (H a) :=
    ⟨x,a,.opening,chainState H a,frame,(by intro h; cases h),receipt.1,
      (fun n hn => receipt.2.1 ⟨n,by omega⟩),address,rfl⟩
  obtain ⟨xx,aa,kk,ss,ff,nn,rr,st,ad,se⟩ := selectedStart_spec (Round105.prefixOfCut f) s eligible
  have picked : ChainStart log f.address s.block.val (selectedStart (Round105.prefixOfCut f) s) :=
    ⟨xx,aa,kk,ss,ff,nn,sub _ rr,(fun n hn => sub _ (st n hn)),ad,se⟩
  exact ⟨ab,chainStart_unique H iv Q (log,()) log (fun _ h => h) consistent budget noColl
    f.address s.block _ _ picked canonical⟩

#print axioms selectedAbsorb_spec
#print axioms prefixTable_absent
#print axioms selectedAbsorb_eq
end AspisRR.Round113
end
