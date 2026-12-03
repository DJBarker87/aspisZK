import AspisAdaptiveHit

noncomputable section
open Classical
namespace ManySpend2.HitFindings
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate62
open AspisRR.Fixed
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Concrete stable-cell Rest: the entire table is outside the fresh draw.
No independence is asserted by this definition; the cell law proves it. -/
def CellRest {A J V L : Type} [Fintype J] [DecidableEq J]
    (ext : (A → V) → L → (J → V) → Finset J) (l : L) :=
  (x : A → V) × AspisRR.Round151.Cells (ext x l)

def cellRest {A J V L : Type} [Fintype J] [DecidableEq J]
    (ext : (A → V) → L → (J → V) → Finset J) (l : L)
    (x : A → V) (u : J → V) : CellRest ext l :=
  ⟨x, Quotient.mk (AspisRR.Round151.cellSetoid (ext x l)) u⟩

theorem oracle_rest {A J V L : Type} [Fintype J] [DecidableEq J]
    (ext : (A → V) → L → (J → V) → Finset J) (l : L)
    (x : A → V) (u : J → V) : (cellRest ext l x u).1 = x := rfl

/-- Even with H, statement and transcript answers fixed, replay depends
injectively on the published nonce. This is a reconstruction-domain fact. -/
theorem head_nonce_injective (H : Hash) (x : AspisRR.Public)
    (variant : PVSim.Prelude.Byte) (pv : State) :
    Function.Injective (fun nonce => headReads51 H x variant pv nonce) := by
  intro n m eq
  have front := congrArg (fun es : List (Bytes × State) => es.head?.map Prod.fst) eq
  simp only [headReads_eq51, List.head?_cons, Option.map_some, Option.some.injEq] at front
  have enc : bytes n = bytes m := by
    simpa only [precommitFrame51, ExtraFrame.address, contextBytes,
      List.append_assoc, List.append_cancel_left_eq, List.append_cancel_right_eq] using front
  exact List.ofFn_injective enc

theorem reconstruct_nonce_injective (H : Hash) (x : AspisRR.Public) (p : Publication)
    (variant : PVSim.Prelude.Byte) (pv : State) (answers : List State) :
    Function.Injective (fun n => reconstructReads62 H x p variant pv n answers) := by
  intro n m eq
  apply head_nonce_injective H x variant pv
  simpa only [reconstructReads62, List.append_cancel_left_eq] using eq

/-- No universal decoder from the native Publication alone reconstructs the
extended replay. This does not assert two accepting native runs with that p. -/
theorem no_publication_only_replay (H : Hash) (x : AspisRR.Public)
    (variant : PVSim.Prelude.Byte) (pv : State) (answers : List State) :
    ¬ ∃ decode : Publication → List (Bytes × State),
      ∀ p n, decode p = reconstructReads62 H x p variant pv n answers := by
  rintro ⟨decode, hd⟩
  let p : Publication := ⟨(zero,zero,zero),[],[],[]⟩
  let n : State := fun _ => 0
  let m : State := fun _ => 1
  have equal : n = m := reconstruct_nonce_injective H x p variant pv answers
    ((hd p n).symm.trans (hd p m))
  have impossible := congrFun equal 0
  change (0 : Fin 256) = 1 at impossible
  exact (by decide : (0 : Fin 256) ≠ 1) impossible

/-- Whole-vector equality misses one cross-attempt equality. All constants
are tiny witnesses; the vector length is the selected call's existing K. -/
theorem key_vector_counterexample :
    ∃ a b : Fin PTOP.CallLawPivot.K → Nat,
      (∃ i j, a i = b j) ∧ a ≠ b := by
  let a : Fin PTOP.CallLawPivot.K → Nat := fun _ => 0
  let b : Fin PTOP.CallLawPivot.K → Nat := fun j => if j.val = 0 then 0 else 1
  let i0 : Fin PTOP.CallLawPivot.K := ⟨0, by simp [PTOP.CallLawPivot.K]⟩
  let i1 : Fin PTOP.CallLawPivot.K := ⟨1, by simp [PTOP.CallLawPivot.K]⟩
  refine ⟨a,b,⟨i0,i0,rfl⟩,?_⟩
  intro eq
  have h := congrFun eq i1
  exact (by decide : (0 : Nat) ≠ 1) h

/-- Overlap is not transitive, so no equality-valued projection can represent
it exactly. A relation-valued charge is required for arbitrary key batches. -/
def Overlap (a b : Fin 2 → Nat) : Prop := ∃ i j, a i = b j

theorem overlap_not_equality :
    ¬ ∃ (K : Type) (keyOf : (Fin 2 → Nat) → K),
      ∀ a b, Overlap a b ↔ keyOf a = keyOf b := by
  rintro ⟨K,keyOf,law⟩
  let a : Fin 2 → Nat := fun _ => 0
  let b : Fin 2 → Nat := fun i => i.val
  let c : Fin 2 → Nat := fun _ => 1
  have ab := (law a b).mp ⟨0,0,rfl⟩
  have bc := (law b c).mp ⟨1,0,rfl⟩
  obtain ⟨i,j,h⟩ := (law a c).mpr (ab.trans bc)
  exact (by decide : (0 : Nat) ≠ 1) h

#print axioms oracle_rest
#print axioms head_nonce_injective
#print axioms reconstruct_nonce_injective
#print axioms no_publication_only_replay
#print axioms key_vector_counterexample
#print axioms overlap_not_equality
end ManySpend2.HitFindings
