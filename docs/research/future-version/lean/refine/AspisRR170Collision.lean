import AspisRR160Duplicate
import AspisRR167BlindnessObstruction

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round170
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Any two distinct issued inputs with equal answers. Origins are unrestricted. -/
def HashedInputCollision (H : Bytes → State) (tr : List (Bytes × State)) : Prop :=
  ∃ a b, Read tr a ∧ Read tr b ∧ a ≠ b ∧ H a = H b

/-- The existing event covers all equal-answer pairs, including honest reads. -/
theorem hashed_input_collision_included (T : Trace SRun (Outcome × Bool))
    (iv : State) (Q : Nat) (H : Bytes → State)
    (budget : firstReads emptyTable (eval H (erase T)).1 ≤ Q)
    (hit : HashedInputCollision H (run H T).1) :
    Round56.Collision iv Q (run H T) := by
  obtain ⟨a,b,ha,hb,ne,eq⟩ := hit
  have projection : (run H T).1 = (eval H (erase T)).1 := congrArg Prod.fst (run_projection H T)
  rw [projection] at ha hb
  rw [Round56.collision_actual]
  by_contra clean
  exact AllAddressCollisionTrace.outputs_injective iv BinRawByteCollisionTargets.pred H
    (eval H (erase T)).1 Q (FS.eval_consistent H (erase T)) budget clean a b ha hb ne eq

/-- A noninjective vector of answers at distinct issued derivation addresses
is already charged to Collision. No sampling-law premise is needed. -/
theorem noninjective_answers_included (T : Trace SRun (Outcome × Bool))
    (iv : State) (Q N : Nat) (H : Bytes → State) (address : Fin N → Bytes)
    (distinct : Function.Injective address)
    (issued : ∀ i, (address i,H (address i)) ∈ (run H T).1)
    (budget : firstReads emptyTable (eval H (erase T)).1 ≤ Q)
    (hit : ¬ Function.Injective (fun i => H (address i))) :
    Round56.Collision iv Q (run H T) := by
  apply hashed_input_collision_included T iv Q H budget
  have pair : ∃ i j, H (address i) = H (address j) ∧ i ≠ j := by
    by_contra absent
    apply hit
    intro i j eq
    by_contra ne
    exact absent ⟨i,j,eq,ne⟩
  obtain ⟨i,j,eq,ne⟩ := pair
  exact ⟨address i,address j,List.mem_map.mpr ⟨_,issued i,rfl⟩,
    List.mem_map.mpr ⟨_,issued j,rfl⟩,fun e => ne (distinct e),eq⟩

/-- Duplicate saved leaf inputs force equal salts at distinct derivation
coordinates. The original FreshSaltInventory suffices. -/
theorem duplicate_included_collision (T : Trace SRun (Outcome × Bool))
    (iv : State) (Q N : Nat) (address : Fin N → Bytes)
    (coord : Fin N → CommitmentId × Tree × Nat)
    (source : Round160.FreshSaltInventory T N address coord)
    (H : Bytes → State)
    (budget : firstReads emptyTable (eval H (erase T)).1 ≤ Q)
    (hit : Round67.DuplicateHonestLeaf (run H T)) :
    Round56.Collision iv Q (run H T) := by
  obtain ⟨t,u,l,m,sl,sm,diff,eq⟩ := hit
  obtain ⟨i,ci,si,ri⟩ := source.2 H t l sl
  obtain ⟨j,cj,sj,rj⟩ := source.2 H u m sm
  have ne : i ≠ j := by
    intro same
    subst j
    exact diff (ci.trans cj.symm)
  apply hashed_input_collision_included T iv Q H budget
  refine ⟨address i,address j,List.mem_map.mpr ⟨_,ri,rfl⟩,
    List.mem_map.mpr ⟨_,rj,rfl⟩,fun e => ne (source.1 e),?_⟩
  rw [← si,← sj]
  exact Round124.address_salt l m eq

/-- Direct mass consequence on the END experiment. A new birthday allowance
for distinct honest hashed inputs is unnecessary. -/
theorem duplicate_mass_one_collision (T : Trace SRun (Outcome × Bool))
    (iv : State) (Q N : Nat) (address : Fin N → Bytes)
    (coord : Fin N → CommitmentId × Tree × Nat)
    (source : Round160.FreshSaltInventory T N address coord)
    (budget : ∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) :
    Round154.mass T Round67.DuplicateHonestLeaf ≤ Round159.collisionEps Q := by
  have domination : Round154.mass T Round67.DuplicateHonestLeaf ≤
      Round154.mass T (Round56.Collision iv Q) := by
    unfold Round154.mass
    apply OracleProgramLawExt.lazyMean_le_of_eval
    intro H
    rw [Round104.materialize_eval]
    by_cases hit : Round67.DuplicateHonestLeaf (run H T)
    · rw [if_pos hit,if_pos (duplicate_included_collision T iv Q N address coord source H (budget H) hit)]
    · rw [if_neg hit]; split <;> norm_num
  exact domination.trans (Round159.collision_target T iv Q budget)

/-- An answer-alias leading to equal parents is charged at the child reads;
equal parent inputs themselves are repeated queries, not distinct inputs. -/
theorem parent_alias_included (T : Trace SRun (Outcome × Bool))
    (iv : State) (Q : Nat) (H : Bytes → State) (a b : Bytes)
    (ha : Read (run H T).1 a) (hb : Read (run H T).1 b) (different : a ≠ b)
    (budget : firstReads emptyTable (eval H (erase T)).1 ≤ Q)
    (same : Fixed.nodeAddress (H a) 0 = Fixed.nodeAddress (H b) 0) :
    Round56.Collision iv Q (run H T) := by
  apply hashed_input_collision_included T iv Q H budget
  exact ⟨a,b,ha,hb,different,Round167.parent_address_injective same⟩

#print axioms hashed_input_collision_included
#print axioms noninjective_answers_included
#print axioms duplicate_included_collision
#print axioms duplicate_mass_one_collision
#print axioms parent_alias_included
end AspisRR.Round170
end
