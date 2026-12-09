import AspisHonestTerminalW7
import AspisSemanticMaskModel

/-! W8, part 2 (1 December 2026): Refines (ii), `state_only_selected_mask_value` against
`R0P.Mask.maskValue`.

The oracle closure of host_semantic.rs `build_with_helper_mode` (ca8ecf2f3c4) calls
`aspis_core::state_only_hiding::state_only_selected_mask_value(c1, mask_only, g, point)`.

Source check (recorded in RECORD-W8.md). R0P's `maskValue` copy names d2b7413259a.
`git diff d2b7413259a ca8ecf2f3c4 -- crates/aspis-core/src/state_only_hiding.rs` has four hunks:
- the two loops `for variable in (0..ROUNDS).rev()` (`selected_mask_linears`) and
  `for exponent in (0..DEGREE).rev()` (the Horner loop of `state_only_selected_mask_value`)
  are rewritten as `while` loops that count down; same order, same body;
- three pinned fingerprint constants change (relation-free mask cells, the ordinary H/G layout
  factors, the hiding layout factors): they concern which cells are masked, not this function;
- a new `#[cfg(feature = "r0")] pub mod r0` is appended.
No change to the arithmetic of the function. The function the prover calls is also in the AspisX1
emission of e029f5d5622, and `git diff --stat e029f5d5622 ca8ecf2f3c4 -- crates/aspis-core
crates/aspis-statement` is empty, so the emitted function (with the `while` loops) is the one the
prover at ca8ecf2f3c4 runs. Its refinement against `maskValue` is the verifier lane's
`AspisRefine.Semantic.state_only_selected_mask_value_refines`, which also proves that the call
returns `Ok` at every canonical input.

`MaskDef r`: the run's `maskFn` is that Rust function on canonical representatives (true by
construction of a `RustSem` from the run). From it, Refines (ii) follows with no further premise;
unlike `terminal_qm31`, the non-abort of this call is proved, not carried. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.MaskRefinesW8
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase AspisWideTower
open AspisRefine.IdentifyW6 AspisRefine.TerminalW7

/-- The run's `maskFn` is `state_only_selected_mask_value` on canonical representatives. -/
def MaskDef (r : RustSem) : Prop :=
  ∀ (a : Array aspis_core.field.QM31 16#usize) (m : Array aspis_core.field.QM31 10#usize)
    (g : aspis_core.field.QM31) (point : Array aspis_core.field.QM31 10#usize) out,
    (∀ j, CanonQM31 (Semantic.arrayAt a j)) → (∀ j, CanonQM31 (Semantic.arrayAt m j)) →
    CanonQM31 g → (∀ j, CanonQM31 (Semantic.arrayAt point j)) →
    aspis_core.state_only_hiding.state_only_selected_mask_value a m g point = .ok out →
    r.maskFn (fun c => absQM31 (Semantic.arrayAt a ⟨c.val, by have := c.isLt; scalar_tac⟩))
      (fun c => absQM31 (Semantic.arrayAt m ⟨c.val, by have := c.isLt; scalar_tac⟩)) (absQM31 g)
      (fun j => absQM31 (Semantic.arrayAt point ⟨j.val, by have := j.isLt; scalar_tac⟩)) =
      absQM31 out

/-- Refines (ii). -/
theorem refines_ii (r : RustSem) (hdef : MaskDef r) (c1 : Fin 16 → QM31Exact)
    (mo : Fin 10 → QM31Exact) (g : QM31Exact) (v : Fin 10 → QM31Exact) :
    IdentifyW6.lift (r.maskFn c1 mo g v) = R0P.Mask.maskValue AspisR1.ConcretePackBasis.basis
      (fun c => IdentifyW6.lift (c1 c)) (fun c => IdentifyW6.lift (mo c)) (IdentifyW6.lift g)
      (fun k => IdentifyW6.lift (v k)) := by
  let aA : Array aspis_core.field.QM31 16#usize :=
    arrOf (fun j => rep (c1 ⟨j.val, by have := j.isLt; scalar_tac⟩))
  let mA : Array aspis_core.field.QM31 10#usize :=
    arrOf (fun j => rep (mo ⟨j.val, by have := j.isLt; scalar_tac⟩))
  let pA : Array aspis_core.field.QM31 10#usize :=
    arrOf (fun j => rep (v ⟨j.val, by have := j.isLt; scalar_tac⟩))
  have ca : ∀ j, CanonQM31 (Semantic.arrayAt aA j) := by
    intro j; simp only [aA, arrayAt_arrOf]; exact rep_canon _
  have cm : ∀ j, CanonQM31 (Semantic.arrayAt mA j) := by
    intro j; simp only [mA, arrayAt_arrOf]; exact rep_canon _
  have cp : ∀ j, CanonQM31 (Semantic.arrayAt pA j) := by
    intro j; simp only [pA, arrayAt_arrOf]; exact rep_canon _
  obtain ⟨out, hout, -, heq⟩ :=
    Semantic.state_only_selected_mask_value_refines aA mA (rep g) pA ca cm (rep_canon g) cp
  have hm := hdef aA mA (rep g) pA out ca cm (rep_canon g) cp hout
  have e1 : (fun c : Fin 16 => absQM31 (Semantic.arrayAt aA ⟨c.val, by have := c.isLt; scalar_tac⟩)) = c1 := by
    funext c; simp only [aA, arrayAt_arrOf, abs_rep]
  have e2 : (fun c : Fin 10 => absQM31 (Semantic.arrayAt mA ⟨c.val, by have := c.isLt; scalar_tac⟩)) = mo := by
    funext c; simp only [mA, arrayAt_arrOf, abs_rep]
  have e3 : (fun j : Fin 10 => absQM31 (Semantic.arrayAt pA ⟨j.val, by have := j.isLt; scalar_tac⟩)) = v := by
    funext j; simp only [pA, arrayAt_arrOf, abs_rep]
  rw [e1, e2, e3, abs_rep] at hm
  rw [hm]
  refine heq.trans ?_
  congr 1
  all_goals first
    | (funext c; exact congrArg Semantic.maskEmbed (congrFun e1 c))
    | (funext c; exact congrArg Semantic.maskEmbed (congrFun e2 c))
    | (funext c; exact congrArg Semantic.maskEmbed (congrFun e3 c))
    | exact congrArg Semantic.maskEmbed (abs_rep g)

#print axioms refines_ii
end AspisRefine.MaskRefinesW8
