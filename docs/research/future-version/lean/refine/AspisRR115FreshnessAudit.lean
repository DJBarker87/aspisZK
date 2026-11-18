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
  have p01 := producer0 1 log0 (by tauto)
  have p02 := producer0 2 log0 (by tauto)
  have p03 := producer0 3 log0 (by tauto)
  have p11 := producer0 1 log1 (by tauto)
  have p12 := producer0 2 log1 (by tauto)
  have p13 := producer0 3 log1 (by tauto)
  have p14 := producer0 4 log1 (by tauto)
  simp only [show (1:Fin 256) ≠ 2 by decide,show (2:Fin 256) ≠ 1 by decide,
    show (3:Fin 256) ≠ 1 by decide,show (3:Fin 256) ≠ 2 by decide,
    show (4:Fin 256) ≠ 1 by decide,show (4:Fin 256) ≠ 2 by decide,
    show (4:Fin 256) ≠ 3 by decide,if_pos,if_neg] at p01 p02 p03 p11 p12 p13 p14
  have root := Round98.row30_root (val 0) (val 0) (List.replicate 224 0)
  constructor <;>
    simp only [Round103.decodeRootAt,Fixed.challengeInput,fixed_prefix,
      Option.bind_some,Round98.rootPhase,show ¬ (2:Nat) = 0 by omega,
      show ¬ (2:Nat) = 1 by omega,if_false,Round98.traceBack,
      p01,p02,p03,p11,p12,p13,p14,Round98.predecessor,
      show ¬ (64:Nat) = 55 by omega,show ¬ (63:Nat) = 55 by omega,
      show ¬ (65:Nat) = 55 by omega,Fixed.advanceInput,opening,
      Fixed.openingAbsorbAddress,RawTranscriptFrameBytes.absorb,
      fixed_prefix,← root,rootFrame,if_pos,Option.bind_some]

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
    have len := congrArg List.length
    simp only [log0,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
    · have := len h
      simp [rootFrame,Fixed.challengeInput,RawTranscriptFrameBytes.absorb,bytes_length,
        RawTranscriptFrameBytes.lengthBytes] at this
    · have := congrArg (fun a : Bytes => a.drop 32) h
      simp [Fixed.challengeInput,Fixed.advanceInput,bytes_length,List.drop_append] at this
    · have := len h
      simp [opening,Fixed.challengeInput,Fixed.openingAbsorbAddress,
        RawTranscriptFrameBytes.absorb,bytes_length] at this
  have fresh1 : ∀ v, (Fixed.challengeInput (val 4),v) ∉ log1 := by
    intro v h
    simp only [log1,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      Prod.mk.injEq] at h
    rcases h with h | ⟨h,_⟩ | ⟨h,_⟩
    · have h' : ∀ v, (Fixed.challengeInput (val 4),v) ∉ log0 := by
        intro v h
        have len := congrArg List.length
        simp only [log0,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
        rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
        · have := len h
          simp [rootFrame,Fixed.challengeInput,RawTranscriptFrameBytes.absorb,
            bytes_length,RawTranscriptFrameBytes.lengthBytes] at this
        · have := congrArg (fun a : Bytes => a.drop 32) h
          simp [Fixed.challengeInput,Fixed.advanceInput,bytes_length,List.drop_append] at this
        · have := len h
          simp [opening,Fixed.challengeInput,Fixed.openingAbsorbAddress,
            RawTranscriptFrameBytes.absorb,bytes_length] at this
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
