import AspisRRProgrammedReadback

/-! S2+ is a named simulator conformance hypothesis, not a simulator
construction. The observer is chronological DATA; identifying its events with
an execution (including root production) is part of this hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1 BinMerkle32Leaf

/-- Saved labels are keyed by commitment root and leaf position. -/
inductive CompletionEvent where
  | save (root : State) (position : Nat) (label : State)
  | install (root : State) (position : Nat) (address : Bytes) (label : State)
  | read (address : Bytes) (label : State)

abbrev CompletionTrace := List CompletionEvent
abbrev CompletionObserver := Public → History → CallRecord → CompletionTrace
abbrev OpenedObserver := Public → History → CallRecord → Finset Bytes

def installed (tr : CompletionTrace) : List (Bytes × State) :=
  tr.filterMap fun e => match e with
    | .install _ _ a v => some (a,v)
    | _ => none

/-- Complete only a missing entry. A conflicting attempted installation
retains the cached answer and is reported by CallRecord.conflict. -/
def completeEntry (tab : (Bytes → Option State)) (a : Bytes) (v : State) : (Bytes → Option State) :=
  fun b => if b = a then (tab a).or (some v) else tab b

def completionStep (tab : (Bytes → Option State)) : CompletionEvent → (Bytes → Option State)
  | .save _ _ _ => tab
  | .install _ _ a v => completeEntry tab a v
  | .read a v => completeEntry tab a v

/-- (a) Only this call's opened salted-leaf addresses can be programmed;
parents, roots and transcript derivations remain ordinary reads. Retains the
original exact list/joint-law spec; an arbitrary spec is not a uniform law. -/
def LeafOnlyProgramming (S : Simulator)
    (spec : Public → History → Law (List (Bytes × State)))
    (opened : OpenedObserver) (trace : CompletionObserver) : Prop :=
  S2 S spec ∧ ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
    installed (trace x h ow.1) = ow.1.programmed ∧
    ∀ av ∈ ow.1.programmed,
      av.1 ∈ opened x h ow.1 ∧
      ∃ (tag : BinMerkle32Path.Byte) (payload salt : Bytes),
        salt.length = 32 ∧ av.1 = leafInput tag payload salt

/-- (b) Per-call opened-address bound. Root-specific index pullback, notably
u/4 for the folded tree, must also be tracked before applying coverage. -/
def OpenedSetBound (S : Simulator) (opened : OpenedObserver)
    (q leavesPerQuery : Nat) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
    (opened x h ow.1).card ≤ q * leavesPerQuery

/-- (c) Labels fixed at commitment, installed once at opening, never
 overwritten. Incoming table entries are preserved by the S2 conjunct above.
Conflicting calls are charged, rather than asserted to install over a cache. -/
def ImmutableCompletion (S : Simulator) (trace : CompletionObserver) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
    (∀ pre post root pos a v,
      trace x h ow.1 = pre ++ .install root pos a v :: post →
      .save root pos v ∈ pre) ∧
    (∀ root pos v w, .save root pos v ∈ trace x h ow.1 →
      .save root pos w ∈ trace x h ow.1 → v = w) ∧
    ((installed (trace x h ow.1)).map Prod.fst).Nodup ∧
    (∀ av ∈ ow.1.programmed, ow.1.conflict = false →
      ow.1.table av.1 = some av.2) ∧
    ow.1.table = (trace x h ow.1).foldl completionStep h.table

/-- S2+ (exactly three conjuncts): leaf-only programming; |O_j| ≤ q times
leaves per query; immutable completion and saved-label chronology.
This remains OPEN on the privacy/source side. It contains no KS or acceptance
bound and no coupling to the ordinary ROM. -/
def S2Plus (S : Simulator)
    (spec : Public → History → Law (List (Bytes × State)))
    (opened : OpenedObserver) (trace : CompletionObserver)
    (q leavesPerQuery : Nat) : Prop :=
  LeafOnlyProgramming S spec opened trace ∧
  OpenedSetBound S opened q leavesPerQuery ∧
  ImmutableCompletion S trace

theorem S2Plus_implies_S2 (S : Simulator)
    (spec : Public → History → Law (List (Bytes × State)))
    (opened : OpenedObserver) (trace : CompletionObserver) (q l : Nat)
    (hs : S2Plus S spec opened trace q l) : S2 S spec := hs.1.1

/-- Unlike old S2, S2+ really requires the nonconflicting installed value. -/
theorem S2Plus_installs (S : Simulator)
    (spec : Public → History → Law (List (Bytes × State)))
    (opened : OpenedObserver) (trace : CompletionObserver) (q l : Nat)
    (hs : S2Plus S spec opened trace q l)
    (x : Public) (h : History) (ow : CallRecord × ℚ)
    (hm : ow ∈ S x h) (hp : 0 < ow.2) (av : Bytes × State)
    (ha : av ∈ ow.1.programmed) (hc : ow.1.conflict = false) :
    ow.1.table av.1 = some av.2 :=
  (hs.2.2 x h ow hm hp).2.2.2.1 av ha hc

/-- The existing read-back split now takes S2+, rather than the inadequate
S2 interface. This still concerns the complete log, not a commitment cut. -/
theorem S2Plus_combined_readback (S : Simulator)
    (spec : Public → History → Law (List (Bytes × State)))
    (opened : OpenedObserver) (trace : CompletionObserver) (q l : Nat)
    (hs2 : S2Plus S spec opened trace q l)
    (x : Public) (h : History) (ow : CallRecord × ℚ)
    (hm : ow ∈ S x h) (hp : 0 < ow.2)
    (tag : BinMerkle32Path.Byte) (width : Nat) (packed salt : Bytes) (label : State)
    (hw : packed.length = width) (hs : salt.length = 32)
    (programmed : (leafInput tag packed salt,label) ∈ ow.1.programmed)
    (suffix : List (Bytes × State)) :
    BinMerkleLeafRecovery.lookupLeaf
      (BinMerkleRecordedLog.leaves tag width (h.log ++ ow.1.log ++ suffix)) label =
        some (packed,salt) ∨
      ProgrammedReadback.LabelCollision (h.log ++ ow.1.log ++ suffix) :=
  ProgrammedReadback.S2_combined_readback S spec hs2.1.1 x h ow hm hp
    tag width packed salt label hw hs programmed suffix

#check @S2Plus_implies_S2
#print axioms S2Plus_implies_S2
#check @S2Plus_combined_readback
#print axioms S2Plus_combined_readback
#check @S2Plus_installs
#print axioms S2Plus_installs
end AspisRR
end
