import GuardSufficiencyFoldSource
import EndRecord

/-! Selected-PQ coefficient equation. Its smallest complete two-fold carrier
is sixteen E coefficients (one final coefficient); tests keep all seven raw
parts and fourteen round cells. No source/GD/field/Rust refinement is claimed. -/
noncomputable section
set_option maxHeartbeats 800000
namespace PTOP.GuardSufficiencyPQBlock
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord
open scoped BigOperators
variable {E : Type*} [Field E]

abbrev Prefix (E : Type*) (n nq : ℕ) :=
  (Fin n → E) × ((Fin 3 → Fin nq → E) × (Fin 3 → Fin nq → E))

def selectedPQ {n nq : ℕ} (cx cy lx ly : Fin nq → E)
    (v : FoldSlots E n nq) : Prefix E n nq × (Fin 21 → E) :=
  ((v.2.2.2.1,
    (fun ch i => phi (cx i) (cy i) (v.2.2.2.2.1 i) ⟨ch.val+1,by omega⟩,
     fun ch i => psi (lx i) (ly i) (cheb (lx i)) (v.2.2.2.2.2 i) ⟨ch.val+1,by omega⟩)),
   fun k => if h : k.val<7 then v.1 ⟨k.val,h⟩
     else if h : k.val<14 then v.2.1 ⟨k.val-7,by omega⟩
     else v.2.2.1 ⟨k.val-14,by omega⟩)

/-- Coefficient formula matching the native final/free-query/tail layout.
The native raw and line-basis dictionary is still a separate attachment. -/
def coefficientPQ {n nq : ℕ} (a0 a1 : E) (q weights : Vec E (4*(4*n)))
    (parts : Fin 7 → E) (cx lx : Fin nq → E) : Prefix E n nq × (Fin 21 → E) :=
  ((fold a1 (fold a0 q),
    (fun ch i => lineEval (fun d : Fin (4*n) => q (wire d ⟨ch.val+1,by omega⟩)) (cheb (cx i)),
     fun ch i => lineEval (fun d : Fin n => fold a0 q (wire d ⟨ch.val+1,by omega⟩)) (cheb (cheb (lx i))))),
   fun k => if h : k.val<7 then parts ⟨k.val,h⟩
     else if h : k.val<14 then round weights q ⟨k.val-7,by omega⟩
     else round (dual a0 weights) (fold a0 q) ⟨k.val-14,by omega⟩)

/-- ONE exact selected-PQ equation, before changing source carriers. For one
coefficient column set q=Pi.single j z: the variable carrier is a single E.
The sixteen-scalar block below tests every such column simultaneously. -/
def SelectedPQEquation {n nq : ℕ} (a0 a1 : E) (q weights : Vec E (4*(4*n)))
    (parts : Fin 7 → E) (cx cy lx ly : Fin nq → E)
    (node : ℕ → E) (queries : Fin nq → ℕ) : Prop :=
  selectedPQ cx cy lx ly (honestSlots q weights a0 a1 parts cx cy node queries) =
    coefficientPQ a0 a1 q weights parts cx lx

/-- Pure circle-coordinate core, isolated from the product layout. -/
theorem circle_channels {n : ℕ} (q : Vec E (4*n)) (x y : E)
    (hx : x ≠ 0) (hy : y ≠ 0) (h4 : (4:E) ≠ 0) :
    phi x y (circleFibre q x y)=circleChannels q x := by
  exact phi_inverse_identity x y _ hx hy h4

/-- Symbolic preflight on the minimal block; no large numeral/recurrence.
All geometry premises are NAMED and retained, not inferred for native data. -/
theorem selected_PQ_block_test {nq : ℕ} (a0 a1 : E) (q weights : Vec E 16)
    (parts : Fin 7 → E) (cx cy lx ly : Fin nq → E)
    (node : ℕ → E) (queries : Fin nq → ℕ)
    (AddedGeometry : ∀ i s, node (4*(queries i/4)+s.val) =
      (![lx i,-lx i,-ly i,ly i] : Vec E 4) s)
    (AddedLineCircle : ∀ i, lx i*lx i+ly i*ly i=1)
    (AddedCircleX : ∀ i, cx i ≠ 0) (AddedCircleY : ∀ i, cy i ≠ 0)
    (AddedLineX : ∀ i, lx i ≠ 0) (AddedLineY : ∀ i, ly i ≠ 0)
    (AddedLineZ : ∀ i, cheb (lx i) ≠ 0)
    (AddedTwo : (2:E) ≠ 0) (AddedFour : (4:E) ≠ 0) :
    SelectedPQEquation (n:=1) a0 a1 q weights parts cx cy lx ly node queries := by
  have hf (i : Fin nq) : foldedOpenings node queries (fold (n:=4) a0 q) i =
      lineFibre (n:=1) (fold (n:=4) a0 q) (lx i) (ly i) := by
    funext s
    rw [foldedOpenings,AddedGeometry]
    fin_cases s <;> rfl
  unfold SelectedPQEquation selectedPQ coefficientPQ honestSlots
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext ch i
        dsimp only [Prod.fst,Prod.snd]
        rw [circle_channels (n:=4) q _ _ (AddedCircleX i) (AddedCircleY i) AddedFour]
        rfl
      · funext ch i
        dsimp only [Prod.fst,Prod.snd,q1]
        rw [hf,line_fibre_values (n:=1) _ _ _ (AddedLineCircle i),
          psi_inverse _ _ _ _ (AddedLineX i) (AddedLineY i) (AddedLineZ i) AddedTwo AddedFour]
  · rfl

#print axioms circle_channels
#print axioms selected_PQ_block_test
end PTOP.GuardSufficiencyPQBlock
