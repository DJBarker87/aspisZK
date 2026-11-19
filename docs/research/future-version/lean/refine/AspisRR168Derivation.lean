import AspisRR163Satisfier

import AspisRR163Shape
import AspisRR158End
import AspisRR162End

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round168.Fixed
open Round163 (counter trace_owner_bound)
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

abbrev L : Nat := 262144
abbrev N : Nat := 524288
/-- Private tape input, fixed pool binding, and call/leaf coordinate in the 138-byte frame. -/
def poolBinding : State := 0

def derive (seedTape : Nat → State) (a i : Nat) : Bytes :=
  Round84.privateTag 6 ++ bytes (seedTape a) ++ bytes poolBinding ++
    bytes (Round157.salt (Round156.base a) i) ++
    List.replicate (138 - (Round84.privateTag 6).length - 96) 0

def address (seedTape : Nat → State) (i : Fin N) : Bytes := (derive seedTape) (i.val / L) (i.val % L)
def coord (i : Fin N) : CommitmentId × Tree × Nat :=
  ((Round156.base (i.val / L)).instanceId,.C1,i.val % L)

theorem derive_frame (seedTape : Nat → State) (x : Public) (a i : Nat) : Round84.Frame x .tagged ((derive seedTape) a i) := by
  apply Round84.Frame.tagged 6
  norm_num [Round84.privateTag,Round84.privateTotal,bytes_length]

theorem derive_injective (seedTape : Nat → State) (a b i j : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (hi : i < L) (hj : j < L) (eq : (derive seedTape) a i = (derive seedTape) b j) : a = b ∧ i = j := by
  have suffix := congrArg (fun x : Bytes => (x.drop ((Round84.privateTag 6).length + 64)).take 32) eq
  have same : Round157.salt (Round156.base a) i = Round157.salt (Round156.base b) j := by
    apply ReadScope.bytes_injective
    have take32 (s : State) : (bytes s).take 32 = bytes s := by
      rw [← bytes_length s,List.take_length]
    simpa only [derive,List.append_assoc,List.drop_append,bytes_length,
      List.length_append,List.length_cons,List.length_nil,List.length_replicate,
      List.drop_drop,Nat.add_sub_cancel_left,Nat.add_sub_cancel_right,
      Nat.sub_self,List.drop_length,List.take_append,List.take_zero,
      List.nil_append,List.append_nil,take32] using suffix
  exact ⟨Round157.salt_call a b i j ha hb same,
    Round157.salt_position _ _ i j (by dsimp [L] at hi; omega) (by dsimp [L] at hj; omega) same⟩

theorem address_injective (seedTape : Nat → State) : Function.Injective (address seedTape) := by
  intro i j eq
  have pair := (derive_injective seedTape) (i.val/L) (j.val/L) (i.val%L) (j.val%L)
    (by have := i.isLt; dsimp [L,N] at *; omega)
    (by have := j.isLt; dsimp [L,N] at *; omega)
    (Nat.mod_lt _ (by decide : 0 < L)) (Nat.mod_lt _ (by decide : 0 < L)) eq
  apply Fin.ext
  have a := Nat.mod_add_div i.val L
  have b := Nat.mod_add_div j.val L
  rw [pair.1,pair.2] at a
  exact a.symm.trans b

def readAll : List Bytes → Program Bytes State Unit
  | [] => .done ()
  | a::rest => .ask a fun _ => readAll rest

def inputs (seedTape : Nat → State) (a : Nat) : List Bytes := List.ofFn (fun i : Fin L => (derive seedTape) a i.val)
def sample (seedTape : Nat → State) (a : Nat) (_ : Fin 1) : Program Bytes State Public :=
  bind (readAll ((inputs seedTape) a)) fun _ => Round155.sample Round155.fixedPublic a 0

theorem readAll_eval (H : Bytes → State) (rest : List Bytes) :
    eval H (readAll rest) = (rest.map (fun a => (a,H a)),()) := by
  induction rest with
  | nil => rfl
  | cons a rest ih => simp only [readAll,eval,ih,List.map_cons]

theorem sample_eval (seedTape : Nat → State) (H : Bytes → State) (a : Nat) :
    eval H ((sample seedTape) a 0) = (((inputs seedTape) a).map (fun z => (z,H z)) ++ [([],H [])],Round155.fixedPublic) := by
  simp only [(sample seedTape),eval_bind,readAll_eval,Round155.sample,eval,List.append_nil]

theorem sample_length (seedTape : Nat → State) (H : Bytes → State) (a : Nat) : (eval H ((sample seedTape) a 0)).1.length = L+1 := by
  rw [(sample_eval seedTape)]
  simp only [List.length_append,List.length_map,(inputs seedTape),List.length_ofFn,List.length_singleton]

/-- Salts are read from the shared table filled by the sampler, without rejection. -/
def salts (seedTape : Nat → State) (h : History) (b : Leaf) (i : Nat) : State :=
  (h.table ((derive seedTape) b.instanceId.attempt i)).getD 0

def callCode (seedTape : Nat → State) (seed : Fin 1) (x : Public) (h : History) :=
  Round163Core.publishedCode ((salts seedTape) h) (Round156.base h.replies.length) seed x h

def callRuns (seedTape : Nat → State) (x : Public) (h : History) :=
  Round163Core.publishedRuns ((salts seedTape) h) (Round156.base h.replies.length) x h

theorem call_provider (seedTape : Nat → State) : ChronologicalProviderFixed 1 (Round89.cellCount 18+75) (callCode seedTape) :=
  ⟨by omega,fun seed x h H => (Round163Core.published_provider ((salts seedTape) h) (Round156.base h.replies.length)).2 seed x h H⟩

theorem call_law (seedTape : Nat → State) : ConditionalTableLawFixed (Round47.simulator (callRuns seedTape)) 1 (callCode seedTape) := by
  refine ⟨by omega,?_,?_⟩
  · intro x h
    simpa only [Round47.simulator,(callRuns seedTape)] using
      (Round163Core.published_law ((salts seedTape) h) (Round156.base h.replies.length)).2.1 x h
  · intro x h f
    simpa only [Round47.simulator,(callRuns seedTape),(callCode seedTape)] using
      (Round163Core.published_law ((salts seedTape) h) (Round156.base h.replies.length)).2.2 x h f

theorem call_sourceBudget (seedTape : Nat → State) : Round71.SourceOpeningBudget (callCode seedTape) :=
  fun seed x h H => Round163Core.published_sourceBudget ((salts seedTape) h) (Round156.base h.replies.length) seed x h H

theorem call_classified (seedTape : Nat → State) : Round89.HonestRunsClassified (callCode seedTape) := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro seed x h H
    exact (Round163Core.published_classified ((salts seedTape) h) (Round156.base h.replies.length)).1.1.1.1 seed x h H
  · intro seed x h H
    exact (Round163Core.published_classified ((salts seedTape) h) (Round156.base h.replies.length)).1.1.1.2 seed x h H
  · intro seed x h H
    exact (Round163Core.published_classified ((salts seedTape) h) (Round156.base h.replies.length)).1.1.2 seed x h H
  · intro seed x h H
    exact (Round163Core.published_classified ((salts seedTape) h) (Round156.base h.replies.length)).1.2 seed x h H
  · intro seed x h H i a v
    exact (Round163Core.published_classified ((salts seedTape) h) (Round156.base h.replies.length)).2 seed x h H i a v

#print axioms derive_frame
#print axioms derive_injective
#print axioms address_injective
#print axioms readAll_eval
#print axioms sample_eval
#print axioms sample_length
#print axioms call_provider
#print axioms call_law
#print axioms call_sourceBudget
#print axioms call_classified
end AspisRR.Round168.Fixed
end
