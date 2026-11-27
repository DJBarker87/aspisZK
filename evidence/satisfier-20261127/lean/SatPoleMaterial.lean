import SatTerminalCube
import SatCall

noncomputable section
namespace PTOP.Satisfier.NativePole
open I3 Polynomial PTOP.EarlyRows PTOP.MaskValidity2
open PVSim.Causal PVSim.Prelude PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.Satisfier PTOP.Satisfier.Payment
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
attribute [local irreducible] pre semanticPublic columnsAt23

private theorem getD_left {A : Type} (l r : List A) (i : Nat) (d : A) (h : i < l.length) :
    (l ++ r).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h]

private theorem getD_right {A : Type} (l r : List A) (i : Nat) (d : A) (h : l.length ≤ i) :
    (l ++ r).getD i d = r.getD (i-l.length) d := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right h]

private theorem getD_map_at {A B : Type} (f : A → B) (l : List A) (i : Nat)
    (a : A) (b : B) (h : i < l.length) :
    (l.map f).getD i b = f (l.getD i a) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem h,
    Option.map_some,Option.getD_some]

/-- Empty decoded source lists select the specified parse default. The payment
public input and original witness bytes are retained. Salts are irrelevant here. -/
def poleMaterial (t : F) : Material4 where
  publicInput := publicInput
  variant := 2
  witness := witnessBytes
  ready := ⟨fun _ => [], fun _ => (fun _ => 1), fun _ => (fun _ => 1), [], []⟩
  semantic := ⟨rep.symm 0, rep.symm ((1124073481 : Nat) : F),
    [rep.symm t] ++ point44.map rep.symm ++ [rep.symm 0, rep.symm 1],
    [], (fun _ => 1), (fun _ => 1), 0⟩

def poleColumns (t : F) : ArithmeticColumns23 F :=
  arithmeticColumns23 Native.pivot Native.g base paymentLayout words tower rep
    pre 0 .privateTransfer (restrictMaterial21 (poleMaterial t))

theorem point44_length : point44.length = 10 := by
  simp only [point44,point,List.length_ofFn]

theorem pole_columns_fixed (t : F) : (poleColumns t).1 = (poleColumns 0).1 := rfl

theorem pole_challenges (t : F) :
    semanticChallenges22 rep (poleColumns t).2 = challenge44 t := by
  change SemanticChallenges22.mk _ _ _ _ _ = SemanticChallenges22.mk _ _ _ _ _
  congr 1
  · exact rep.apply_symm_apply _
  · exact rep.apply_symm_apply _
  · exact rep.apply_symm_apply _
  · funext i
    change rep (([rep.symm t] ++ point44.map rep.symm ++ [rep.symm 0,rep.symm 1]).getD
      (i.val+1) PVSim.Semantic.zero) = point44.getD i.val 0
    simp only [List.append_assoc,List.singleton_append,List.cons_append,List.getD_cons_succ]
    rw [getD_left _ _ _ _ (by simpa only [List.length_map,point44_length] using i.isLt)]
    rw [getD_map_at rep.symm point44 i.val 0 _ (by simpa only [point44_length] using i.isLt)]
    exact rep.apply_symm_apply _
  · change rep (([rep.symm t] ++ point44.map rep.symm ++ [rep.symm 0,rep.symm 1]).getD
      11 PVSim.Semantic.zero) = 0
    simp only [List.append_assoc,List.singleton_append,List.cons_append,List.getD_cons_succ]
    rw [getD_right _ _ _ _ (by simp only [List.length_map,point44_length]; omega)]
    simp only [List.length_map,point44_length,Nat.sub_self,List.getD_cons_zero]
    exact rep.apply_symm_apply _

theorem pole_eta (t : F) :
    rep ((poleColumns t).2.later.getD 12 PVSim.Semantic.zero) = 1 := by
  change rep (([rep.symm t] ++ point44.map rep.symm ++ [rep.symm 0,rep.symm 1]).getD
    12 PVSim.Semantic.zero) = 1
  simp only [List.append_assoc,List.singleton_append,List.cons_append,List.getD_cons_succ]
  rw [getD_right _ _ _ _ (by simp only [List.length_map,point44_length]; omega)]
  simp only [List.length_map,point44_length,show 11-10=1 from rfl,List.getD_cons_succ,List.getD_cons_zero]
  exact rep.apply_symm_apply _

/-- The full all-material target equation, at exactly this payment. -/
def MaterialCube : Prop := ∀ mat : Material4,
  let z := arithmeticColumns23 Native.pivot Native.g base paymentLayout words tower rep
    pre 0 .privateTransfer (restrictMaterial21 mat)
  row14 Native.g.w (PTOP.LateRowsPivot.extraCoefficients Native.g.order Native.g.first) z.1 =
    cube 10 (oracle23 Native.g rep terminal z)

/-- Exact counterexample family: only theta varies among 29 small nodes.
The native active-selector premise is retained, never silently supplied. -/
theorem material_cube_false_if_active (ha : active44 ≠ 0) :
    ∃ i : Fin 29,
      let z := poleColumns (i.val : F)
      row14 Native.g.w (PTOP.LateRowsPivot.extraCoefficients Native.g.order Native.g.first) z.1 ≠
        cube 10 (oracle23 Native.g rep terminal z) := by
  let C := (poleColumns 0).1
  let q := fun x => (traceClaims (row25
    (PTOP.LateRowsPivot.extraCoefficients Native.g.order Native.g.first) Native.g.shift x C)).1
  obtain ⟨i,hi⟩ := terminal44_nonzero (q point44) ha
  refine ⟨i,?_⟩
  dsimp only
  intro he
  have hc : cube 10 (fun x => terminal (q x) x (challenge44 (i.val : F))) = 0 := by
    have hpoint : ∀ x, oracle23 Native.g rep terminal (poleColumns (i.val : F)) x =
        (mask Native.g.w C x + extraL
          (PTOP.LateRowsPivot.extraCoefficients Native.g.order Native.g.first)
          (x.getD 8 0) (x.getD 9 0) (C 28)) +
          terminal (q x) x (challenge44 (i.val : F)) := by
      intro x
      unfold oracle23 oracle
      rw [pole_challenges,pole_eta,pole_columns_fixed]
      change _ = _
      ring
    change row14 Native.g.w (PTOP.LateRowsPivot.extraCoefficients Native.g.order Native.g.first)
      (poleColumns (i.val : F)).1 = cube 10 (oracle23 Native.g rep terminal
        (poleColumns (i.val : F))) at he
    rw [show oracle23 Native.g rep terminal (poleColumns (i.val : F)) =
      (fun x => (mask Native.g.w C x + extraL
        (PTOP.LateRowsPivot.extraCoefficients Native.g.order Native.g.first)
        (x.getD 8 0) (x.getD 9 0) (C 28)) +
        terminal (q x) x (challenge44 (i.val : F))) from funext hpoint] at he
    rw [cube_add] at he
    change row14 _ _ C = row14 _ _ C + _ at he
    exact (add_left_cancel (he.symm.trans (add_zero _).symm))
  rw [terminal_cube] at hc
  exact hi hc

theorem not_material_cube_if_active (ha : active44 ≠ 0) : ¬ MaterialCube := by
  obtain ⟨i,hi⟩ := material_cube_false_if_active ha
  intro h
  exact hi (h (poleMaterial (i.val : F)))

#print axioms pole_challenges
#print axioms pole_eta
#print axioms material_cube_false_if_active
#print axioms not_material_cube_if_active
end PTOP.Satisfier.NativePole
end
