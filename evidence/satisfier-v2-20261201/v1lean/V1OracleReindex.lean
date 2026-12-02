import V1OracleMean
import CarrierTransport
import AspisPrivacyCertificate55dP

noncomputable section
open Classical
open scoped BigOperators
namespace V1Close
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Carrier
open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55dP
set_option autoImplicit false
set_option maxHeartbeats 400000

def tableEquiv {A U B : Type} (e : _root_.Equiv A U) : _root_.Equiv (A → B) (U → B) where
  toFun h := h ∘ e.symm
  invFun h := h ∘ e
  left_inv h := by funext a; simp only [Function.comp_apply, e.symm_apply_apply]
  right_inv h := by funext u; simp only [Function.comp_apply, e.apply_symm_apply]

theorem oracleMean_equiv {A U C : Type} [Fintype A] [Fintype U] [Fintype C]
    (e : _root_.Equiv A U) (mu : C → ℚ) (f : U × C → ℚ) :
    oracleMean (inferInstance : Fintype A) mu (fun pc => f (e pc.1,pc.2)) =
      oracleMean (inferInstance : Fintype U) mu f := by
  unfold oracleMean
  apply Fintype.sum_equiv (Equiv.prodCongr e (Equiv.refl C))
  intro pc
  simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map, uniform, Fintype.card_congr e]

variable {A U B Pi R C : Type} [Fintype A] [Fintype U] [Fintype B] [Nonempty B]

def reindexObserver (e : _root_.Equiv A U) {Q1 Q2 : Nat} (d : TwoPhase U B Pi R Q1 Q2) :
    TwoPhase A B Pi R Q1 Q2 :=
  ⟨Carrier.lift e.symm id d.before, fun o r => Carrier.lift e.symm id (d.after o r)⟩

theorem reindex_real (e : _root_.Equiv A U) {Q1 Q2 : Nat} (d : TwoPhase U B Pi R Q1 Q2)
    (h : A → B) (o : Pi) :
    real ((reindexObserver e d).after o (real (reindexObserver e d).before h)) h =
      real (d.after o (real d.before (tableEquiv e h))) (tableEquiv e h) := by
  simp only [reindexObserver, Carrier.real_lift, id_eq, tableEquiv, Equiv.coe_fn_mk]

theorem reindex_programmed (e : _root_.Equiv A U) (det : Pi → U → Option B) (o : Pi) (h : A → B) :
    tableEquiv e (programmed (fun o a => det o (e a)) o h) =
      programmed det o (tableEquiv e h) := by
  funext u
  simp only [tableEquiv, Equiv.coe_fn_mk, Function.comp_apply, programmed, e.apply_symm_apply]

theorem reindex_g4 (e : _root_.Equiv A U) (det : Pi → U → Option B) {Q1 Q2 : Nat}
    (d : TwoPhase U B Pi R Q1 Q2) (h : A → B) (o : Pi) :
    G4 (fun o a => det o (e a)) (reindexObserver e d) (h,o) =
      G4 det d (tableEquiv e h,o) := by
  simp only [G4,reindexObserver,Carrier.real_lift,id_eq]
  change real (d.after o (real d.before (tableEquiv e h)))
    (tableEquiv e (programmed (fun o a => det o (e a)) o h)) = _
  rw [reindex_programmed]

theorem mass_without_tape [Fintype C] [Nonempty C] (mu : C → ℚ) (n : Nat)
    (event : (A → B) × C → Prop) :
    mass (weightK51 (A:=A) (B:=B) (N:=n) mu) (fun x => event (x.1,x.2.1)) =
      oracleMean (inferInstance : Fintype (A → B)) mu (fun pc => if event pc then 1 else 0) := by
  rw [mass_spaceK55]
  unfold oracleMean
  apply Finset.sum_congr rfl
  intro pc _
  rw [mass_uniform_average]
  congr 1
  exact average_const (X := Fin n → B) (if event pc then 1 else 0)

#print axioms oracleMean_equiv
#print axioms reindex_real
#print axioms reindex_g4
#print axioms mass_without_tape
end V1Close
