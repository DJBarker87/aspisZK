import CausalStep3

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR (Public)
open AspisRR.Repaired
open PVSim.Prelude PVSim.PreludeJoin

/-- Legal at the existing EncodeC2 type; it inspects the first salt index
outside the prelude's retained range. This is a boundary witness, not an encoder
proposed for the source implementation. -/
def boundaryEncoder3 (n : Nat) : Semantic.EncodeC2 :=
  fun r _ _ => bytes (r.c2Salt n)

theorem boundary_first_address3 (x : Public) (a n : Nat) (r : Ready)
    (hs : List Semantic.Q) :
    frameAddress x (.leaf 0xf1
      ((Semantic.c2Input a r hs (boundaryEncoder3 n)).payload 0)
      ((Semantic.c2Input a r hs (boundaryEncoder3 n)).salt 0)) =
    frameAddress x (.leaf 0xf1 (bytes (r.c2Salt n)) (r.c2Salt 0)) := rfl

/-- The actual direct-style material result exposes an unbounded oracle
lookup, even though saltTrace lists only indices below 2^18. -/
theorem material_salt_boundary3 (H : Hash) (enc : Encoder) (w : Witness)
    (c : Context) (s : Secrets) (store : Store) (r : Ready)
    (accepted : (material H enc w c s store).outcome = .Accepted r) (n : Nat) :
    r.c2Salt n = answer H (saltFrame H c s.saltSeed 0xf1 n) := by
  unfold material at accepted
  dsimp only at accepted
  split at accepted
  · contradiction
  · split at accepted
    · contradiction
    · cases accepted
      rfl

theorem first_c2_hidden_answer3 (x : Public) (H : Hash) (enc : Encoder)
    (w : Witness) (c : Context) (s : Secrets) (store : Store) (r : Ready)
    (accepted : (material H enc w c s store).outcome = .Accepted r)
    (a : Nat) (hs : List Semantic.Q) :
    frameAddress x (.leaf 0xf1
      ((Semantic.c2Input a r hs (boundaryEncoder3 (2^18))).payload 0) (r.c2Salt 0)) =
    frameAddress x (.leaf 0xf1
      (bytes (H (saltFrame H c s.saltSeed 0xf1 (2^18)).address)) (r.c2Salt 0)) := by
  simp only [Semantic.c2Input,boundaryEncoder3]
  rw [material_salt_boundary3 H enc w c s store r accepted (2^18)]
  rfl

theorem boundary_index_not_enumerated3 : ¬ (2^18 : Nat) ∈ List.range (2^18) := by
  simp

theorem finiteSalts_outside3 (f : Nat → State) (n i : Nat) (hi : n ≤ i) :
    finiteSalts f n i = zero := by
  simp [finiteSalts,answerAt,show ¬ i < n by omega]

/-- Thus the finiteReady substitution already used for C1 cannot simply
be passed through the existing arbitrary EncodeC2 interface. -/
theorem boundary_encoder_not_preserved3 (n : Nat) (r : Ready)
    (different : bytes (r.c2Salt n) ≠ bytes zero) :
    boundaryEncoder3 n r [] 0 ≠ boundaryEncoder3 n (finiteReady r n) [] 0 := by
  simpa only [boundaryEncoder3,finiteReady,finiteSalts_outside3 _ n n (Nat.le_refl n)]
    using different

def boundaryReady3 (n : Nat) (v : State) : Ready :=
  ⟨fun _ => [],fun _ => zero,fun i => if i = n then v else zero,[],[]⟩

theorem boundary_finite_input_same3 (n : Nat) (u v : State) :
    finiteReady (boundaryReady3 n u) n = finiteReady (boundaryReady3 n v) n := by
  have hm : (List.range n).map (fun i => if i = n then u else zero) =
      (List.range n).map (fun i => if i = n then v else zero) := by
    apply List.map_congr_left
    intro i hi
    have hn : i ≠ n := Nat.ne_of_lt (List.mem_range.mp hi)
    simp only [ite_eq_right hn]
  simp only [finiteReady,boundaryReady3,finiteSalts]
  rw [hm]

/-- A concrete pair indistinguishable through finiteReady but distinguishable
by a callback admitted by the unchanged EncodeC2 type. -/
theorem boundary_interface_witness3 (n : Nat) :
    ∃ r t : Ready, finiteReady r n = finiteReady t n ∧
      boundaryEncoder3 n r [] 0 ≠ boundaryEncoder3 n t [] 0 := by
  let one : State := fun _ => 1
  refine ⟨boundaryReady3 n zero,boundaryReady3 n one,
    boundary_finite_input_same3 n zero one,?_⟩
  simp only [boundaryEncoder3,boundaryReady3]
  intro he
  have hs := AspisRR.ReadScope.bytes_injective he
  have hz := congrFun hs (0 : Fin 32)
  norm_num [zero,one] at hz

#print axioms boundary_first_address3
#print axioms material_salt_boundary3
#print axioms first_c2_hidden_answer3
#print axioms boundary_index_not_enumerated3
#print axioms finiteSalts_outside3
#print axioms boundary_encoder_not_preserved3
#print axioms boundary_finite_input_same3
#print axioms boundary_interface_witness3
end PVSim.Causal
end
