import AspisRRKS28Level
import AspisRRKS23Auth

/-! Path construction by induction over executed levels. Reads belong to the
actual breadth-first log; no recursive execution trace is substituted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS28
open AspisR1 AspisR1.OraclePortFrozenOrder AspisRR.RoundKS14
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OracleDecisionMultiTree BinMerkle32Path AspisRR.RoundKS23
attribute [local instance] Classical.propDecidable

def fold (node : (Fin 2 → State) → Bytes) : {slots : List (Fin 2)} → Path slots → State → (Bytes → State) → State
  | _, .nil, x, _ => x
  | slot :: _, .cons s p, x, H => fold node p (H (node (fillChild slot s x))) H

def trace (node : (Fin 2 → State) → Bytes) : {slots : List (Fin 2)} → Path slots → State → (Bytes → State) → List Bytes
  | _, .nil, _, _ => []
  | slot :: _, .cons s p, x, H => let a := node (fillChild slot s x); a :: trace node p (H a) H

theorem levels_path (node : (Fin 2 → State) → Bytes) (H : Bytes → State) (h : Nat) (live : Live) (nodes : Bytes)
    (next : Live) (remaining : Bytes)
    (success : (eval H (levels node h live nodes)).2 = some (next,remaining))
    (i : Nat) (v : State) (member : (i,v) ∈ live) :
    ∃ path : Path (BinMultiproof.slots h i),
      (i / 2^h,fold node path v H) ∈ next ∧
      ∀ a ∈ trace node path v H, Read (eval H (levels node h live nodes)).1 a := by
  induction h generalizing live nodes next remaining i v with
  | zero =>
    simp only [BinMultiproof.slots]
    simp only [levels,eval,Option.some.injEq,Prod.mk.injEq] at success
    rcases success with ⟨rfl,rfl⟩
    exact ⟨.nil,by simpa only [fold,pow_zero,Nat.div_one] using member,by simp [trace]⟩
  | succ h ih =>
    simp only [BinMultiproof.slots]
    simp only [levels,eval_bind] at success ⊢
    cases out : (eval H (level node live.length live nodes)).2 with
    | none => simp [out,eval] at success
    | some pair =>
      rcases pair with ⟨mid,bytes⟩
      simp only [out] at success ⊢
      obtain ⟨cs,child,parent,read⟩ := level_lift node H live.length live nodes mid bytes
        (Nat.le_refl _) out i v member
      obtain ⟨path,root,reads⟩ := ih mid bytes next remaining success (i/2)
        (H (node cs)) parent
      have filled : fillChild (BinMultiproof.slot i) cs v = cs := by
        rw [← child]; exact Function.update_eq_self _ _
      refine ⟨.cons cs path, ?_, ?_⟩
      · simp only [fold,filled]
        have div : i / 2^(h+1) = (i/2) / 2^h := by
          rw [Nat.div_div_eq_div_mul,pow_succ]; congr 1; omega
        rw [div]; exact root
      · intro a ha
        simp only [trace,filled,List.mem_cons] at ha
        simp only [Read,List.map_append,List.mem_append]
        rcases ha with rfl | ha
        · exact Or.inl read
        · exact Or.inr (reads a ha)

#print axioms levels_path
end AspisRR.RoundKS28
end
