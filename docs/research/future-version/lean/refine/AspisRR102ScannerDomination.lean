import AspisRR102Q22Distinct
import AspisRR102BackgroundSampling

/-! Unnormalised scanner domination under the actual lazy continuation.
The finite advance-address background is integrated out symbolically. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round102
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable

/-- Full logged chain linkage, including squeeze answers. -/
def ChainReceipt {O : Type} (absorb : Bytes) (states blocks : Fin 8 → State)
    (r : View Bytes State O) : Prop :=
  (absorb,states 0) ∈ r.1 ∧
  (∀ i : Fin 7, (Fixed.advanceInput (states i.castSucc),states i.succ) ∈ r.1) ∧
  (∀ i, (Fixed.challengeInput (states i),blocks i) ∈ r.1)

def ChainScannerEvent {O : Type} (iv : State) (Q : Nat)
    (before : List (Bytes × State)) (t : Table Bytes State)
    (absorb : Bytes) (P : (Fin 8 → State) → Prop) (r : View Bytes State O) : Prop :=
  let full : View Bytes State O := (before ++ r.1,r.2)
  ∃ states blocks, ChainReceipt absorb states blocks full ∧
    (∀ i, t (Fixed.challengeInput (states i)) = none) ∧
    firstReads emptyTable full.1 ≤ Q ∧
    ¬ BinCombinedMerkleCollision.Coll iv Q full ∧ P blocks

private theorem receipt_states {O : Type} (H : Bytes → State)
    (absorb : Bytes) (states blocks : Fin 8 → State) (r : View Bytes State O)
    (consistent : ∀ av ∈ r.1, av.2 = H av.1)
    (receipt : ChainReceipt absorb states blocks r) :
    ∀ i, states i = chainState H absorb i.val := by
  have step : ∀ n (h : n < 8), states ⟨n,h⟩ = chainState H absorb n := by
    intro n
    induction n with
    | zero => intro h; exact consistent _ receipt.1
    | succ n ih =>
      intro h
      have e := consistent _ (receipt.2.1 ⟨n,by omega⟩)
      change states ⟨n+1,h⟩ = H (Fixed.advanceInput (chainState H absorb n))
      rw [e,ih (by omega)]
  intro i
  exact step i.val i.isLt

private theorem receipt_distinct {O : Type} (H : Bytes → State)
    (iv : State) (Q : Nat) (x : AspisRR.Public) (absorb : Bytes)
    (kind : Round84.Kind) (frame : Round84.Frame x kind absorb)
    (different : kind ≠ .advance) (states blocks : Fin 8 → State)
    (r : View Bytes State O) (consistent : ∀ av ∈ r.1, av.2 = H av.1)
    (receipt : ChainReceipt absorb states blocks r)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q r) :
    Round101.DistinctReservedCoordinates (fun i => Fixed.challengeInput (states i)) := by
  have eq := receipt_states H absorb states blocks r consistent receipt
  have derived := q22_distinct_off_Coll H iv Q r consistent budget clean
    x absorb kind frame different
    (List.mem_map.mpr ⟨_,receipt.1,rfl⟩)
    (fun n hn => List.mem_map.mpr ⟨_,receipt.2.1 ⟨n,hn⟩,by rw [eq]; rfl⟩)
  intro i j same
  apply derived
  simpa only [eq] using same

private theorem complete_same (u : Table Bytes State) (H K : Bytes → State)
    (a : Bytes) (present : ∃ value, u a = some value) :
    complete u H a = complete u K a := by
  obtain ⟨value,hit⟩ := present
  rw [complete_cached u H a value hit,complete_cached u K a value hit]

private theorem states_fixed (u : Table Bytes State) (H K : Bytes → State)
    (absorb : Bytes) (base : ∃ value, u absorb = some value)
    (background : ∀ s, ∃ value, u (Fixed.advanceInput s) = some value) :
    ∀ n, chainState (complete u H) absorb n = chainState (complete u K) absorb n := by
  intro n
  induction n with
  | zero => exact complete_same u H K absorb base
  | succ n ih =>
    simp only [chainState,ih]
    exact complete_same u H K _ (background _)

private theorem full_consistent {O : Type} (before : List (Bytes × State))
    (u : Table Bytes State) (H : Bytes → State) (p : Program Bytes State O)
    (cached : ∀ av ∈ before, u av.1 = some av.2) :
    ∀ av ∈ before ++ (eval (complete u H) p).1, av.2 = complete u H av.1 := by
  intro av mem
  rcases List.mem_append.mp mem with earlier | later
  · exact (complete_cached u H av.1 av.2 (cached av earlier)).symm
  · exact eval_entry _ p av later

/-- The background is cached only for the internal presampling proof. It
will be integrated out, not imposed as a protocol premise. -/
private theorem cached_background_domination {O : Type}
    (iv : State) (Q : Nat) (x : AspisRR.Public) (absorb : Bytes)
    (kind : Round84.Kind) (frame : Round84.Frame x kind absorb)
    (notAdvance : kind ≠ .advance) (notSqueeze : kind ≠ .squeeze)
    (before : List (Bytes × State)) (original u : Table Bytes State)
    (cached : ∀ av ∈ before, u av.1 = some av.2)
    (base : ∃ value, u absorb = some value)
    (background : ∀ s, ∃ value, u (Fixed.advanceInput s) = some value)
    (unchanged : ∀ s, u (Fixed.challengeInput s) = original (Fixed.challengeInput s))
    (p : Program Bytes State O) (P : (Fin 8 → State) → Prop) :
    lazyMean p u (fun r => if ChainScannerEvent iv Q before original absorb P r then 1 else 0) ≤
      mean (fun blocks => if P blocks then (1 : ℚ) else 0) := by
  let K : Bytes → State := fun _ => Classical.choice inferInstance
  let states : Fin 8 → State := fun i => chainState (complete u K) absorb i.val
  let address : Fin 8 → Bytes := fun i => Fixed.challengeInput (states i)
  have matchStates : ∀ H ss bs,
      ChainReceipt absorb ss bs (before ++ (eval (complete u H) p).1,(eval (complete u H) p).2) →
      ss = states := by
    intro H ss bs receipt
    funext i
    exact (receipt_states _ _ ss bs _ (full_consistent before u H p cached) receipt i).trans
      (states_fixed u H K absorb base background i.val)
  by_cases possible : ∃ H, ChainScannerEvent iv Q before original absorb P (eval (complete u H) p)
  · obtain ⟨H,ss,bs,receipt,fresh,budget,clean,ok⟩ := possible
    have eq := matchStates H ss bs receipt
    subst ss
    have distinct : Round101.DistinctReservedCoordinates address :=
      receipt_distinct _ iv Q x absorb kind frame notAdvance states bs _
        (full_consistent before u H p cached) receipt budget clean
    have freshU : ∀ i, u (address i) = none := by
      intro i; exact (unchanged _).trans (fresh i)
    apply domination_from_linkage address distinct p u freshU P
    intro values J event
    have outsideBase : ∀ i, address i ≠ absorb := by
      intro i
      exact (Round84.frames_separate frame (Round84.Frame.squeeze (states i)) notSqueeze).symm
    have outsideAdvance : ∀ s i, address i ≠ Fixed.advanceInput s := by
      intro s i
      exact cross_disjoint _ _
    have extends : ∀ a value, u a = some value → install address values u a = some value := by
      intro a value hit
      rw [install_outside address values u a]
      · exact hit
      · intro i eq
        have impossible := freshU i
        rw [eq,hit] at impossible
        cases impossible
    have newCached : ∀ av ∈ before, install address values u av.1 = some av.2 := by
      intro av mem; exact extends _ _ (cached av mem)
    obtain ⟨ss,bs,rcpt,_,_,_,ok⟩ := event
    have newCons := full_consistent before (install address values u) J p newCached
    have seq : ss = states := by
      funext i
      rw [receipt_states _ _ ss bs _ newCons rcpt i]
      have hbg : ∀ a, (∃ value, u a = some value) →
          complete (install address values u) J a = complete u K a := by
        intro a present
        obtain ⟨value,hit⟩ := present
        rw [complete_cached _ J a value (extends a value hit),complete_cached u K a value hit]
      have same : ∀ n, chainState (complete (install address values u) J) absorb n =
          chainState (complete u K) absorb n := by
        intro n
        induction n with
        | zero => exact hbg absorb base
        | succ n ih => simp only [chainState,ih]; exact hbg _ (background _)
      exact same i.val
    subst ss
    have beq : bs = values := by
      funext i
      have entry := newCons _ (rcpt.2.2 i)
      exact entry.trans (complete_cached _ J (address i) (values i)
        (install_at address distinct values u i))
    simpa only [beq] using ok
  · have zero : lazyMean p u
        (fun r => if ChainScannerEvent iv Q before original absorb P r then 1 else 0) ≤ 0 := by
      apply lazyMean_bound
      intro H
      have absent : ¬ ChainScannerEvent iv Q before original absorb P (eval (complete u H) p) :=
        fun hit => possible ⟨H,hit⟩
      simp only [if_neg absent,le_refl]
    apply le_trans zero
    apply FS.mean_nonneg
    intro blocks
    split <;> norm_num

/-- Symbolic finite list of background addresses; its enormous cardinality
is never evaluated. Squeeze addresses are disjoint from every member. -/
def backgroundAddresses (absorb : Bytes) : List Bytes :=
  absorb :: (Finset.univ.toList.map Fixed.advanceInput)

/-- Every adaptive continuation is dominated by the independent scanner
mass, retaining the no-Coll and linkage event as a subevent. The absorb,
set/scanner and strict prefix are fixed before continuation answers. -/
theorem EarliestQ22ScannerDomination {O : Type}
    (iv : State) (Q : Nat) (x : AspisRR.Public) (absorb : Bytes)
    (kind : Round84.Kind) (frame : Round84.Frame x kind absorb)
    (notAdvance : kind ≠ .advance) (notSqueeze : kind ≠ .squeeze)
    (before : List (Bytes × State)) (t : Table Bytes State)
    (cached : ∀ av ∈ before, t av.1 = some av.2)
    (p : Program Bytes State O) (P : (Fin 8 → State) → Prop) :
    lazyMean p t (fun r => if ChainScannerEvent iv Q before t absorb P r then 1 else 0) ≤
      mean (fun blocks => if P blocks then (1 : ℚ) else 0) := by
  rw [prefill_law (backgroundAddresses absorb) p t]
  apply lazyMean_bound
  intro H
  let u := (eval (complete t H) (prefill (backgroundAddresses absorb) t)).2
  apply cached_background_domination iv Q x absorb kind frame notAdvance notSqueeze before t u
  · intro av mem
    exact prefill_extension _ t H _ _ (cached av mem)
  · exact ⟨complete t H absorb,prefill_present _ t (complete t H) absorb (by simp [backgroundAddresses])⟩
  · intro s
    exact ⟨complete t H (Fixed.advanceInput s),prefill_present _ t (complete t H) _
      (by simp [backgroundAddresses])⟩
  · intro s
    apply prefill_outside
    simp only [backgroundAddresses,List.mem_cons,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,not_or,not_exists]
    constructor
    · exact (Round84.frames_separate frame (Round84.Frame.squeeze s) notSqueeze).symm
    · intro y
      exact Ne.symm (cross_disjoint s y)

#print axioms EarliestQ22ScannerDomination
end AspisRR.Round102
end
