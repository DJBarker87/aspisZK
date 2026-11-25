import CausalClassify6

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Prelude PVSim.PreludeJoin

def Result6.addedSlots (o : Result6) : Nat :=
  (o.opening.map (fun v => addedSlots6 v.cut)).getD 0

theorem afterPrefix6_exact_slots {C : Type} (a : Arith5 C) (d : AttemptData) (x : Public)
    (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (p : List (Bytes × State) × Result4) :
    let t := eval H (afterPrefix6 a d x helper padding enc mask p)
    t.1.length = t.2.addedSlots := by
  unfold afterPrefix6
  split
  · rfl
  · simp only [eval_bind,eval,List.append_nil,Result6.addedSlots,Option.map_some,Option.getD_some]
    exact openingCode_exact_slots ..

theorem honestCode6_exact_added {Seed C D : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D) :
    let t := eval H (honestCode6 data seed x h helper padding enc mask a4 a5)
    t.1.length = (eval H (honestCode4 data seed x h helper padding enc mask a4)).1.length +
      t.2.addedSlots := by
  simp only [honestCode6,eval_bind,record_eval,List.length_append]
  rw [afterPrefix6_exact_slots]

/-- One unrestricted all-path closed-form theorem. The total SumPath4
certificate is supplied by the existing code theorem, never as a caller premise.
The prefix is slice3's causal trace; both subsequent suffixes are nonrecursive
answer-indexed expressions. Histories and evaluator oracles are unrestricted. -/
theorem honestCode6_full_closed {Seed C D : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D) :
    let p := eval H (honestCode3 data seed x h helper padding enc mask)
    match prefixMaterial4 (data seed) x p.1 helper padding enc mask with
    | none =>
        let u : List (Bytes × State) × Result4 := (p.1,⟨p.2,none,none,.prefix⟩)
        let t := closedAfter6 a5 (data seed) x H helper padding enc mask u
        eval H (honestCode6 data seed x h helper padding enc mask a4 a5) = (u.1 ++ t.1,t.2)
    | some m => ∃ o,
        SumPath4 a4 (a4.columns (restrictMaterial4 m)) m.semantic x H 10 0
          (initialCursor4 a4 (a4.columns (restrictMaterial4 m)) m.semantic) o ∧
        let t4 := closedSuffix4 a4 (a4.columns (restrictMaterial4 m)) x H p.2 o
        let u := (p.1 ++ t4.1,t4.2)
        let t6 := closedAfter6 a5 (data seed) x H helper padding enc mask u
        eval H (honestCode6 data seed x h helper padding enc mask a4 a5) = (u.1 ++ t6.1,t6.2) := by
  have hc := honestCode4_closed data seed x h H helper padding enc mask a4
  dsimp only at hc ⊢
  generalize hp : eval H (honestCode3 data seed x h helper padding enc mask) = p at hc ⊢
  cases hm : prefixMaterial4 (data seed) x p.1 helper padding enc mask with
  | none =>
      simp only [hm] at hc ⊢
      rw [honestCode6_closed,hc]
  | some m =>
      simp only [hm] at hc ⊢
      obtain ⟨o,ho,he⟩ := hc
      refine ⟨o,ho,?_⟩
      rw [honestCode6_closed,he]

#print axioms afterPrefix6_exact_slots
#print axioms honestCode6_exact_added
#print axioms honestCode6_full_closed
end PVSim.Causal
end
