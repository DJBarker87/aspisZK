import F2AverageLiveLaw

/-! Rebind the digest on the masked typed public row using only its
associated delivery. This concerns the public oracle and does not
reconstruct secret witness data or re-execute native sealing. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Live
open Classical F2Night F2Morning Native Aeneas.Std PTOP.R2L F2Fac
open ManySpend.Multi (CompiledPayment)
open WitnessHardnessN1 (Key)

variable (H : List U8 → DeliveryDigest)

def read (r : Receipt) : Option DeliveryDigest :=
  match r.1.map (publishSealedDelivery H) with
  | some (.ok out) => some out.2.2
  | _ => none

theorem issued_digest (es : List Entry) (c : CompiledPayment) (r : Receipt)
    (he : (c,r) ∈ issued H es) : read H r = some (digest c.payment) := by
  obtain ⟨_,_,x,_,_,ho⟩ := provenance H es c r he
  unfold emit at ho
  unfold read
  split at ho
  · rename_i out h
    rw [h]
    exact congrArg some (published x out _ ho).2.2.2.2.2.1.symm
  · contradiction

theorem bind_same (c : CompiledPayment) (index : Option Nat) :
    bindPublic (F2Fac.erase (typed c) index) (digest c.payment) =
      F2Fac.erase (typed c) index := by
  rw [← erase_bind,typed,← public_of_bound]
  have h (p : I3.Payment32) : bindPayment p (digest p) = p := by cases p <;> rfl
  rw [h]

variable (cs : List CompiledPayment) (hn : 0 < cs.length)
    (r : Fin cs.length → Receipt) (k : Key) (fb : PreparedWalletPlan)

def rebound : PreparedWalletPlan :=
  if h : ∀ j, (read H (r j)).isSome then
    let plan : Plan := ⟨cs.length,hn,fun j =>
      let index := traceMaskIndex cs k j
      (bindPublic (F2Fac.erase (typed cs[j]) index) ((read H (r j)).get (h j)),index)⟩
    ⟨traceMaskSalts cs,plan⟩
  else fb

theorem rebound_eq (es : List Entry) (hp : ∀ j, (cs[j],r j) ∈ issued H es) :
    rebound H cs hn r k fb =
      ⟨traceMaskSalts cs,mask cs hn (traceMaskIndex cs k)⟩ := by
  have he (j : Fin cs.length) := issued_digest H es cs[j] (r j) (hp j)
  have ha : ∀ j, (read H (r j)).isSome := fun j => by rw [he]; rfl
  rw [rebound,dite_eq_left ha]
  apply congrArg (PreparedWalletPlan.mk (traceMaskSalts cs))
  apply congrArg (Plan.mk cs.length hn)
  funext j
  dsimp only [mask]
  rw [Option.get_of_eq_some (ha j) (he j),bind_same]

theorem rebound_exact (es : List Entry) (hp : ∀ j, (cs[j],r j) ∈ issued H es)
    (hc : ∀ j : Fin cs.length, I3.CompileReturn32 cs[j].payment cs[j].compiled) :
    ¬ Routing.mismatch cs hn (rebound H cs hn r k fb) k := by
  rw [rebound_eq H cs hn r k fb es hp,Routing.mismatch_iff]
  exact fun h => h (congrArg answer (render_mask cs hn _ _ _ (traceMask_matches cs k hc)).symm)

#print axioms issued_digest
#print axioms bind_same
#print axioms rebound_eq
#print axioms rebound_exact
end AspisE2E.F2Average.Live
