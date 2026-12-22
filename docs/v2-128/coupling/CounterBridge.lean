import Derivation

noncomputable section
namespace V2.Coupling
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine3 ZK3.Hybrid.Lazy MultiRho3
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

open Lean in
run_cmd do
  let nm := mkPrivateNameCore `TraceNoise `V2.ProverRefine2.limbs32_val
  let info ← getConstInfo nm
  Lean.Elab.Command.liftCoreM do
    addDecl (.thmDecl ⟨⟨`V2.Coupling.limbs,[],info.type⟩,mkConst nm,[`V2.Coupling.limbs]⟩)

theorem sameScan (n : ℕ) (x : Fin n → Fin (2^31)) :
    ZK.Hybrid.Lazy.PrivateDraws.first (ZK.draw ZK.Hybrid.Lazy.PrivateDraws.baseEquiv) n x =
      PrivateDraws.first (ZK3.draw PrivateDraws.baseEquiv) n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ZK.Hybrid.Lazy.PrivateDraws.first,PrivateDraws.first,ih]
    rfl

theorem lowRead (d : Digest) :
    firstBlockDraw (fun _ => block d) (block d) 0 = Stopping3.first8Digest d := by
  have h : blockLowWords (block d) = fun j : Fin 8 =>
      (⟨((PrivateDraws.limbs32 d) j).val % 2^31, Nat.mod_lt _ (by decide)⟩ : Fin (2^31)) := by
    funext j
    apply Fin.ext
    simp only [blockLowWords]
    rw [← limbs,roundtrip]; rfl
  simp only [firstBlockDraw,h]
  exact sameScan _ _

variable (H : MultiRho3.Hash) (a : Block)

def tape (k : ℕ) {L : ℕ} (j : Fin L) := H (traceNoiseKey a (k+j.val))

theorem counterLaw (n L : ℕ) (hl : 2*n ≤ L) (k : ℕ) :
    (rustRunningSeq (block ∘ H) a n k).map Prod.fst =
      (Stopping3.rustRunningTape n L hl (tape H a k)).map List.ofFn := by
  have atK (u : ℕ) : firstBlockDraw (block ∘ H) a u =
      Stopping3.first8Digest (H (traceNoiseKey a u)) := by
    exact lowRead (H (traceNoiseKey a u))
  induction n generalizing k L with
  | zero => rfl
  | succ n ih =>
    have shift (b : ℕ) (j : Fin (L-b)) :
        tape H a k (⟨j.val+b,by omega⟩ : Fin L) = tape H a (k+b) j := by
      unfold tape
      rw [show k + (j.val+b) = k+b+j.val by omega]
    rw [rustRunningSeq, rustRunningStep, atK, atK, Stopping3.rustRunningTape]
    simp only [shift,show tape H a k (⟨0,by omega⟩ : Fin L) = H (traceNoiseKey a k) from rfl,
      show tape H a k (⟨1,by omega⟩ : Fin L) = H (traceNoiseKey a (k+1)) from rfl]
    have prepend (m : M) (b : ℕ) (hb : 2*n ≤ L-b) :
        (match rustRunningSeq (block ∘ H) a n (k+b) with
        | none => none
        | some (ms,c) => some (m::ms,c)).map Prod.fst =
        ((Stopping3.rustRunningTape n (L-b) hb (tape H a (k+b))).map
          (Fin.cons (α := fun _ => M) m)).map List.ofFn := by
      have h := ih (L-b) hb (k+b)
      cases hr : rustRunningSeq (block ∘ H) a n (k+b) <;>
        cases ht : Stopping3.rustRunningTape n (L-b) hb (tape H a (k+b)) <;>
        simp only [hr,ht,Option.map_none,Option.map_some,Option.some.injEq] at h ⊢
      all_goals first | contradiction | simp [List.ofFn_succ,h]
    cases Stopping3.first8Digest (H (traceNoiseKey a k)) with
    | some m => exact prepend m 1 (by omega)
    | none =>
      cases Stopping3.first8Digest (H (traceNoiseKey a (k+1))) with
      | none => rfl
      | some m => exact prepend m 2 (by omega)

#print axioms lowRead
#print axioms counterLaw
end V2.Coupling
