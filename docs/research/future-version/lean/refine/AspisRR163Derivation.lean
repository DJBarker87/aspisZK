import AspisRR163Shape
import AspisRR158End
import AspisRR162End

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

abbrev L : Nat := 262144
abbrev N : Nat := 524288
/-- A per-call seed and a three-byte leaf position inside the private salt frame. -/
def derive (a i : Nat) : Bytes :=
  Round84.privateTag 6 ++ bytes (Round157.salt (Round156.base a) i) ++
    List.replicate (138 - (Round84.privateTag 6).length - 32) 0

def address (i : Fin N) : Bytes := derive (i.val / L) (i.val % L)
def coord (i : Fin N) : CommitmentId × Tree × Nat :=
  ((Round156.base (i.val / L)).instanceId,.C1,i.val % L)

theorem derive_frame (x : Public) (a i : Nat) : Round84.Frame x .tagged (derive a i) := by
  apply Round84.Frame.tagged 6
  norm_num [Round84.privateTag,Round84.privateTotal,bytes_length]

theorem derive_injective (a b i j : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (hi : i < L) (hj : j < L) (eq : derive a i = derive b j) : a = b ∧ i = j := by
  have suffix := congrArg (fun x : Bytes => (x.drop (Round84.privateTag 6).length).take 32) eq
  have same : Round157.salt (Round156.base a) i = Round157.salt (Round156.base b) j := by
    apply ReadScope.bytes_injective
    simpa only [derive,List.append_assoc,List.drop_left,List.take_append,bytes_length,
      Nat.sub_self,List.take_zero,List.append_nil,← bytes_length (Round157.salt (Round156.base a) i),
      ← bytes_length (Round157.salt (Round156.base b) j),List.take_length] using suffix
  exact ⟨Round157.salt_call a b i j ha hb same,
    Round157.salt_position _ _ i j (by dsimp [L] at hi; omega) (by dsimp [L] at hj; omega) same⟩

theorem address_injective : Function.Injective address := by
  intro i j eq
  have pair := derive_injective (i.val/L) (j.val/L) (i.val%L) (j.val%L)
    (by have := i.isLt; dsimp [L,N] at *; omega)
    (by have := j.isLt; dsimp [L,N] at *; omega)
    (Nat.mod_lt _ (by decide : 0 < L)) (Nat.mod_lt _ (by decide : 0 < L)) eq
  apply Fin.ext
  have a := Nat.mod_add_div i.val L
  have b := Nat.mod_add_div j.val L
  rw [pair.1,pair.2] at a
  exact a.trans b.symm

def readAll : List Bytes → Program Bytes State Unit
  | [] => .done ()
  | a::rest => .ask a fun _ => readAll rest

def inputs (a : Nat) : List Bytes := List.ofFn (fun i : Fin L => derive a i.val)
def sample (a : Nat) (_ : Fin 1) : Program Bytes State Public :=
  bind (readAll (inputs a)) fun _ => Round155.sample Round155.fixedPublic a 0

theorem readAll_eval (H : Bytes → State) (rest : List Bytes) :
    eval H (readAll rest) = (rest.map (fun a => (a,H a)),()) := by
  induction rest with
  | nil => rfl
  | cons a rest ih => simp only [readAll,eval,ih,List.map_cons]

theorem sample_eval (H : Bytes → State) (a : Nat) :
    eval H (sample a 0) = ((inputs a).map (fun z => (z,H z)) ++ [([],H [])],Round155.fixedPublic) := by
  simp only [sample,eval_bind,readAll_eval,Round155.sample,eval,List.append_nil]

theorem sample_length (H : Bytes → State) (a : Nat) : (eval H (sample a 0)).1.length = L+1 := by
  rw [sample_eval]
  simp only [List.length_append,List.length_map,inputs,List.length_ofFn,List.length_singleton]

/-- Salts are read from the shared table filled by the sampler, without rejection. -/
def salts (h : History) (b : Leaf) (i : Nat) : State :=
  (h.table (derive b.instanceId.attempt i)).getD 0

def callCode (seed : Fin 1) (x : Public) (h : History) :=
  Round163Core.publishedCode (salts h) (Round156.base h.replies.length) seed x h

def callRuns (x : Public) (h : History) :=
  Round163Core.publishedRuns (salts h) (Round156.base h.replies.length) x h

theorem call_provider : ChronologicalProviderFixed 1 (Round89.cellCount 18+75) callCode :=
  ⟨by omega,fun seed x h H => (Round163Core.published_provider (salts h) (Round156.base h.replies.length)).2 seed x h H⟩

theorem call_law : ConditionalTableLawFixed (Round47.simulator callRuns) 1 callCode := by
  refine ⟨by omega,?_,?_⟩
  · intro x h
    simpa only [Round47.simulator,callRuns] using
      (Round163Core.published_law (salts h) (Round156.base h.replies.length)).2.1 x h
  · intro x h f
    simpa only [Round47.simulator,callRuns,callCode] using
      (Round163Core.published_law (salts h) (Round156.base h.replies.length)).2.2 x h f

theorem call_sourceBudget : Round71.SourceOpeningBudget callCode :=
  fun seed x h H => Round163Core.published_sourceBudget (salts h) (Round156.base h.replies.length) seed x h H

theorem call_classified : Round89.HonestRunsClassified callCode := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro seed x h H
    exact (Round163Core.published_classified (salts h) (Round156.base h.replies.length)).1.1.1.1 seed x h H
  · intro seed x h H
    exact (Round163Core.published_classified (salts h) (Round156.base h.replies.length)).1.1.1.2 seed x h H
  · intro seed x h H
    exact (Round163Core.published_classified (salts h) (Round156.base h.replies.length)).1.1.2 seed x h H
  · intro seed x h H
    exact (Round163Core.published_classified (salts h) (Round156.base h.replies.length)).1.2 seed x h H
  · intro seed x h H i a v
    exact (Round163Core.published_classified (salts h) (Round156.base h.replies.length)).2 seed x h H i a v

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
end AspisRR.Round163
end
