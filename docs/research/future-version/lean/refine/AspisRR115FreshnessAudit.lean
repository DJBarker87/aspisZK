import AspisRR115OriginGate

/-! Audit of current-address freshness versus whole-chain freshness.
This is a local prefix-model witness, not an accepted-game counterexample. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round115.FreshnessAudit
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

def val (n : Fin 256) : State := fun _ => n

theorem val_injective : Function.Injective val := by
  intro a b h
  exact congrFun h 0

def rootFrame : Bytes := RawTranscriptFrameBytes.absorb (val 0) 30
  (RawTranscriptFrameBytes.lengthBytes 256 ++ bytes (val 0) ++ List.replicate 224 0)
def opening : Bytes := Fixed.openingAbsorbAddress (val 2) 31 (List.replicate 2048 0)
def log0 : List (Bytes × State) :=
  [(rootFrame,val 1),(Fixed.advanceInput (val 1),val 2),(opening,val 3)]
def log1 : List (Bytes × State) := log0 ++
  [(Fixed.challengeInput (val 3),val 9),(Fixed.advanceInput (val 3),val 4)]

private theorem producer0 (n : Fin 256) (log : List (Bytes × State))
    (casesN : (n = 1 ∧ log = log0) ∨ (n = 2 ∧ log = log0) ∨ (n = 3 ∧ log = log0) ∨
      (n = 1 ∧ log = log1) ∨ (n = 2 ∧ log = log1) ∨
      (n = 3 ∧ log = log1) ∨ (n = 4 ∧ log = log1)) :
    Round98.producer log (val n) = some
      (if n = 1 then rootFrame else if n = 2 then Fixed.advanceInput (val 1)
       else if n = 3 then opening else Fixed.advanceInput (val 3)) := by
  rcases casesN with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    apply Round98.producer_exact
    · simp [log0,log1]
    · intro a ha
      simp only [log0,log1,List.mem_append,List.mem_cons,List.not_mem_nil,
        or_false,Prod.mk.injEq] at ha
      rcases ha with h | h | h | h | h <;>
        simp_all [val_injective.eq_iff]

private theorem fixed_prefix (s : State) (tail : Bytes) :
    BinRawByteCollisionTargets.fixed 0 (bytes s ++ tail) = some s := by
  apply BinRawByteCollisionTargets.prefix_of_take
  simp [bytes_length]

private theorem decoded :
    Round103.decodeRootAt log0 (Fixed.challengeInput (val 3)) 0 2 = some (val 0) ∧
    Round103.decodeRootAt log1 (Fixed.challengeInput (val 4)) 1 2 = some (val 0) := by
  have p01 := producer0 1 log0 (Or.inl ⟨rfl,rfl⟩)
  have p02 := producer0 2 log0 (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have p03 := producer0 3 log0 (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  have p11 := producer0 1 log1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
  have p12 := producer0 2 log1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
  have p13 := producer0 3 log1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))
  have p14 := producer0 4 log1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))))
  norm_num only [Fin.reduceEq,ite_true,ite_false] at p01 p02 p03 p11 p12 p13 p14
  have op (n : Nat) (hn : n ≠ 55) : Round98.predecessor n opening = some (val 2) := by
    rw [Round98.predecessor,if_neg hn]
    exact fixed_prefix _ _
  have ad (n : Nat) (hn : n ≠ 55) (s : State) :
      Round98.predecessor n (Fixed.advanceInput s) = some s := by
    rw [Round98.predecessor,if_neg hn]
    exact fixed_prefix _ _
  have step (log : List (Bytes × State)) (fuel n : Nat) (s t : State) (a : Bytes)
      (hp : Round98.producer log s = some a)
      (ht : Round98.predecessor n a = some t) :
      Round98.traceBack log (fuel+1) n s = Round98.traceBack log fuel (n-1) t := by
    change (Round98.producer log s).bind (fun a =>
      (Round98.predecessor n a).bind (fun t => Round98.traceBack log fuel (n-1) t)) = _
    rw [hp]
    change (Round98.predecessor n a).bind (fun t => Round98.traceBack log fuel (n-1) t) = _
    rw [ht]
    rfl
  have t0 : Round98.traceBack log0 2 64 (val 3) = some rootFrame := by
    rw [step log0 1 64 _ _ _ p03 (op 64 (by omega)),
      step log0 0 63 _ _ _ p02 (ad 63 (by omega) _)]
    exact p01
  have t1 : Round98.traceBack log1 3 65 (val 4) = some rootFrame := by
    rw [step log1 2 65 _ _ _ p14 (ad 65 (by omega) _),
      step log1 1 64 _ _ _ p13 (op 64 (by omega)),
      step log1 0 63 _ _ _ p12 (ad 63 (by omega) _)]
    exact p11
  have root : Round98.inputRoot rootFrame = some (val 0,2) :=
    Round98.row30_root (val 0) (val 0) (List.replicate 224 0)
  constructor
  · rw [Round103.decodeRootAt,show BinRawByteCollisionTargets.fixed 0
        (Fixed.challengeInput (val 3)) = some (val 3) from fixed_prefix _ _]
    change (Round98.traceBack log0 2 64 (val 3)).bind _ = _
    rw [t0]
    change (Round98.inputRoot rootFrame).bind _ = _
    exact congrArg (fun v : Option (State × Nat) => v.bind
      (fun rk => if rk.2 = 2 then some rk.1 else none)) root
  · rw [Round103.decodeRootAt,show BinRawByteCollisionTargets.fixed 0
        (Fixed.challengeInput (val 4)) = some (val 4) from fixed_prefix _ _]
    change (Round98.traceBack log1 3 65 (val 4)).bind _ = _
    rw [t1]
    change (Round98.inputRoot rootFrame).bind _ = _
    exact congrArg (fun v : Option (State × Nat) => v.bind
      (fun rk => if rk.2 = 2 then some rk.1 else none)) root

/-- Both exact Eligible' prefixes lie on one chain. The second prefix already
contains the first squeeze, yet still passes Eligible'. No premises. x and
base provide only data for a completed depth-zero publication. -/
theorem two_eligible_prefixes (x : Public) (base : Leaf) :
    ∃ (past : Round96.Past) (s0 s1 : Round105.Selection),
      let f0 : Round105.Prefix := ⟨.verifier,Fixed.challengeInput (val 3),log0,past⟩
      let f1 : Round105.Prefix := ⟨.verifier,Fixed.challengeInput (val 4),log1,past⟩
      s0.block = 0 ∧ s1.block = 1 ∧
      Round110.Eligible' f0 s0 ∧ Round110.Eligible' f1 s1 ∧
      (Fixed.challengeInput (val 3),val 9) ∈ f1.log := by
  let l : Leaf := { base with label := val 0, root := val 0 }
  let call := Round47.replay x Provenance.empty.history (Round50.completedSingle .C1 l)
  let past : Round96.Past := [(x,Provenance.empty.history,call)]
  have own : Round96.OwnerAt past (val 0) (0,l.instanceId,.C1) := by
    refine ⟨x,Provenance.empty.history,call,rfl,?_,1,0,0,rfl⟩
    simp [call,Round47.drawn,Round47.eraseCall,Round47.replay,PVSim.Round23.replay,
      PVSim.Round23.drawn,drawData,receivedRoots,Round50.completedSingle,
      SRun.erase,SEvent.erase,Provenance.empty,l]
  obtain ⟨owner,selected,_⟩ := Round96.selectOwner_exists past (val 0) ⟨_,own⟩
  let s0 : Round105.Selection := ⟨0,2,val 0,owner⟩
  let s1 : Round105.Selection := ⟨1,2,val 0,owner⟩
  have frame : Round84.Frame x .opening opening :=
    Round84.Frame.opening (val 2) 31 2048 (List.replicate 2048 0) rfl (List.length_replicate ..)
  have fresh0 : ∀ v, (Fixed.challengeInput (val 3),v) ∉ log0 := by
    intro v h
    simp only [log0,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
    · have := congrArg List.length h
      simp only [rootFrame,Fixed.challengeInput,RawTranscriptFrameBytes.absorb,
        List.length_append,bytes_length,List.length_cons,List.length_nil,List.length_replicate,
        show (RawTranscriptFrameBytes.lengthBytes 256).length = 4 from rfl] at this
      omega
    · have := congrArg (fun a : Bytes => a.drop 32) h
      simp [Fixed.challengeInput,Fixed.advanceInput,bytes_length,List.drop_append] at this
    · have := congrArg List.length h
      simp only [opening,Fixed.challengeInput,Fixed.openingAbsorbAddress,
        RawTranscriptFrameBytes.absorb,List.length_append,bytes_length,List.length_cons,
        List.length_nil,List.length_replicate] at this
      omega
  have fresh1 : ∀ v, (Fixed.challengeInput (val 4),v) ∉ log1 := by
    intro v h
    simp only [log1,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      Prod.mk.injEq] at h
    rcases h with h | ⟨h,_⟩ | ⟨h,_⟩
    · have h' : ∀ v, (Fixed.challengeInput (val 4),v) ∉ log0 := by
        intro v h
        simp only [log0,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
        rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
        · have := congrArg List.length h
          simp only [rootFrame,Fixed.challengeInput,RawTranscriptFrameBytes.absorb,
            List.length_append,bytes_length,List.length_cons,List.length_nil,List.length_replicate,
            show (RawTranscriptFrameBytes.lengthBytes 256).length = 4 from rfl] at this
          omega
        · have := congrArg (fun a : Bytes => a.drop 32) h
          simp [Fixed.challengeInput,Fixed.advanceInput,bytes_length,List.drop_append] at this
        · have := congrArg List.length h
          simp only [opening,Fixed.challengeInput,Fixed.openingAbsorbAddress,
            RawTranscriptFrameBytes.absorb,List.length_append,bytes_length,List.length_cons,
            List.length_nil,List.length_replicate] at this
          omega
      exact h' v h
    · have := congrArg (fun a : Bytes => a.head?) h
      norm_num [Fixed.challengeInput,bytes,val] at this
    · have := congrArg (fun a : Bytes => a.drop 32) h
      simp [Fixed.challengeInput,Fixed.advanceInput,bytes_length,List.drop_append] at this
  refine ⟨past,s0,s1,rfl,rfl,⟨⟨fresh0,decoded.1,selected⟩,?_⟩,
    ⟨⟨fresh1,decoded.2,selected⟩,?_⟩,by simp [log1]⟩
  · exact ⟨x,opening,.opening,(fun _ => val 3),frame,(by intro h; cases h),
      by simp [log0],by intro n hn; change n < 0 at hn; omega,rfl⟩
  · refine ⟨x,opening,.opening,(fun n => if n = 0 then val 3 else val 4),frame,
      (by intro h; cases h),by simp [log1,log0],?_,rfl⟩
    intro n hn
    change n < 1 at hn
    have : n = 0 := by omega
    subst n
    simp [log1]

#print axioms val_injective
#print axioms two_eligible_prefixes
end AspisRR.Round115.FreshnessAudit
end
