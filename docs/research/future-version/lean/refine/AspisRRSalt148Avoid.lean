import AspisRRSalt148Prefix

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt148
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt8 AspisRR.RoundSalt46 AspisRR.RoundSalt143
open AspisRR.RoundSalt144 AspisRR.RoundSalt145 AspisRR.RoundSalt146 AspisRR.RoundSalt147

private theorem tree_log_avoids (H : Bytes → State) (addr : Nat → Bytes) (target : Leaf)
    (h start : Nat)
    (leaves : ∀ j, start*2^h ≤ j → j < (start+1)*2^h → addr j ≠ target.address) :
    ∀ av ∈ (eval H (program nodeC addr h start)).1, av.1 ≠ target.address := by
  induction h generalizing start with
  | zero =>
    intro av mem
    simp only [program, eval, List.mem_cons, List.not_mem_nil, or_false] at mem
    subst av
    exact leaves start (by simp) (by simp)
  | succ h ih =>
    have left := ih (2*start) (fun j lo hi => leaves j
      (by simp only [pow_succ] at *; nlinarith)
      (by simp only [pow_succ] at *; nlinarith))
    have right := ih (2*start+1) (fun j lo hi => leaves j
      (by simp only [pow_succ] at *; nlinarith)
      (by simp only [pow_succ] at *; nlinarith))
    intro av mem
    simp only [program, eval_bind, eval, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with mem | mem | eq
    · exact left av mem
    · exact right av mem
    · subst av
      exact Ne.symm (RoundSalt128.leaf_ne_nodeC target _ _)

/-- An earlier family cannot have read either selected leaf input: in each
world its salt is a different global product coordinate. Payloads are arbitrary. -/
theorem other_family_prefix_avoids {n : Nat} (v : Values n)
    (m : Fin n) (k : Fin 8) (f g : Fin 3) (i : Fin 262144) (r : State)
    (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (ne : g ≠ f) (pay targetPay : Nat → Bytes) (H : Bytes → State) :
    ∀ av ∈ (eval H (program nodeC (famAddr g.val pay (familySalt (saltsAt v m k g))) 18 0)).1,
      av.1 ≠ (familyLeaf f targetPay (saltsAt v m k f) i.val).address ∧
      av.1 ≠ (familyLeaf f targetPay (Function.update (saltsAt v m k f) i r) i.val).address := by
  have coords (j : Fin 262144) : coordinate m k g j ≠ coordinate m k f i := by
    intro eq
    have same := @coordinate_injective n (m,k,g,j) (m,k,f,i) eq
    exact ne (congrArg (fun x => x.2.2.1) same)
  have sep (j : Nat) (lo : 0*2^18 ≤ j) (hi : j < (0+1)*2^18) :
      (familyLeaf g pay (saltsAt v m k g) j).address ≠
        (familyLeaf f targetPay (saltsAt v m k f) i.val).address ∧
      (familyLeaf g pay (saltsAt v m k g) j).address ≠
        (familyLeaf f targetPay (Function.update (saltsAt v m k f) i r) i.val).address := by
    have hj : j < 262144 := by simpa using hi
    constructor
    · intro eq
      have hs := Round124.address_salt _ _ eq
      simp only [familyLeaf, familySalt, dite_eq_left hj, dite_eq_left i.isLt, saltsAt] at hs
      exact coords ⟨j,hj⟩ (old hs)
    · intro eq
      have hs := Round124.address_salt _ _ eq
      simp only [familyLeaf, familySalt, dite_eq_left hj, dite_eq_left i.isLt,
        Function.update_self, saltsAt] at hs
      apply coords ⟨j,hj⟩
      apply fresh
      simpa only [Function.update_of_ne (coords ⟨j,hj⟩), Function.update_self] using hs
  have a := tree_log_avoids H (fun j => (familyLeaf g pay (saltsAt v m k g) j).address)
    (familyLeaf f targetPay (saltsAt v m k f) i.val) 18 0 (fun j lo hi => (sep j lo hi).1)
  have b := tree_log_avoids H (fun j => (familyLeaf g pay (saltsAt v m k g) j).address)
    (familyLeaf f targetPay (Function.update (saltsAt v m k f) i r) i.val) 18 0
    (fun j lo hi => (sep j lo hi).2)
  rw [family_leaf_address] at a b
  exact fun av mem => ⟨a av mem,b av mem⟩

private theorem transcript_avoids (p : Program State State Unit) (H : Bytes → State)
    (l : Leaf) : ∀ av ∈ (eval H (receivedTranscript p)).1, av.1 ≠ l.address := by
  induction p with
  | done u => simp only [receivedTranscript, eval, List.not_mem_nil, forall_const]
  | ask st next ih =>
    intro av mem
    simp only [receivedTranscript, eval, eval_bind, List.append_nil,
      List.mem_cons] at mem
    rcases mem with eq | mem
    · subst av
      intro eq
      have h := congrArg List.length eq
      simp only [List.length_append, bytes_length, List.length_singleton,
        leaf_exact, List.length_cons, List.length_nil] at h
      omega
    · exact ih (H (bytes st ++ [1])) av mem

/-- The actual payload-selection prefix avoids both possible selected inputs.
The condition is on honest product coins only; the adversary is absent here. -/
theorem payload_prefix_avoids {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (targetPay : Nat → Bytes) :
    ∀ av ∈ (eval H (payloadPrefix D v m k f)).1,
      av.1 ≠ (familyLeaf f targetPay (saltsAt v m k f) i.val).address ∧
      av.1 ≠ (familyLeaf f targetPay (Function.update (saltsAt v m k f) i r) i.val).address := by
  by_cases h0 : f = 0
  · simp only [payloadPrefix, h0, ite_true, eval, List.not_mem_nil, forall_const]
  · have first := other_family_prefix_avoids v m k f 0 i r old fresh
      (Ne.symm h0) (D.pay m.val k.val (D.privateInput m.val k.val) 0 []) targetPay H
    by_cases h1 : f = 1
    · simp only [payloadPrefix, ite_eq_right h0, ite_eq_left h1, eval_bind, eval,
        List.append_nil]
      exact first
    · intro av mem
      simp only [payloadPrefix, ite_eq_right h0, ite_eq_right h1, eval_bind, eval,
        List.append_nil, List.mem_append] at mem
      rcases mem with firstMem | secondMem | transcriptMem
      · exact first av firstMem
      · exact other_family_prefix_avoids v m k f 1 i r old fresh (Ne.symm h1)
          _ targetPay H av secondMem
      · exact ⟨transcript_avoids _ H _ av transcriptMem,
          transcript_avoids _ H _ av transcriptMem⟩

#print axioms other_family_prefix_avoids
#print axioms payload_prefix_avoids
end AspisRR.RoundSalt148
end
