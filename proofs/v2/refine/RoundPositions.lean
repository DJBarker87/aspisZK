import OrdinaryPosition
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict

open scoped Classical

theorem round_positions (H : Bytes → Block) (x claims : Bytes) (stops : Stops)
    (keys post : List Bytes) (script : Script keys.reverse.length)
    (n i : ℕ) (hi : i+n = 6) (t : State) (v : G) (pre : List Bytes)
    (good : ∀ j < 6, WellFormed (certPart x j))
    (order : keys = pre ++ (readFinal H (slice x 64472 480) n i t v).calls ++ post)
    (pos : ∀ j < n, (script .finalRounds (i+j)).pos.val = pre.length+3*j) :
    (List.range' (50+i) n).foldlM (step (history H keys) script x claims stops) (value t.state) =
      some (value (readFinal H (slice x 64472 480) n i t v).state.state) := by
  induction n generalizing i t v pre with
  | zero => rfl
  | succ n ih =>
    have lt : i < 6 := by omega
    have ok := good i lt
    have stage : stageOf (50+i) = (.finalRounds,i) := by
      simp only [stageOf]
      split_ifs <;> first | omega | simp
    let f := [0,(210+i).toUInt8] ++ le32 80 ++ certPart x i
    let k := octets (value t.state) ++ f
    let d := H k
    let t' := {t with state := H (suffix d 2)}
    let v' := evaluate (certPart x i) v (ordinaryCoin H d)
    let tail := readFinal H (slice x 64472 480) n (i+1) t' v'
    let head := [k,suffix d 1,suffix d 2]
    have eq : keys = pre ++ head ++ tail.calls ++ post := by
      unfold certPart at ok
      simp only [readFinal,ok,↓reduceIte] at order
      rw [List.append_assoc pre head]
      exact order
    have curr := ordinary_position H x claims stops keys pre (tail.calls ++ post) script
      (50+i) (by omega) t f (certificate_frame x claims i lt ok) (by rw [stage]; simpa using pos 0 (by omega))
      (by rw [List.append_assoc (pre ++ head) tail.calls post] at eq; exact eq)
    have rest := ih (i+1) (by omega) t' v' (pre ++ head) eq (by
      intro j hj
      have e := pos (j+1) (by omega)
      rw [show i+(j+1) = i+1+j by omega] at e
      rw [e,List.length_append,show head.length = 3 by rfl]; omega)
    unfold certPart at ok
    rw [List.range'_succ,List.foldlM_cons,curr]
    simp only [readFinal,ok,↓reduceIte,Option.bind_eq_bind,Option.bind_some]
    rw [show 50+i+1 = 50+(i+1) by omega]
    exact rest

#print axioms round_positions
end
end V2.Refine
