import Priv.P11.Campaign
import Priv.P9.Retain

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online
open Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Derivation Extended Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

abbrev Event := (Tree × Vertex) ⊕ CallsAt
def slot : Event → Fin internal
  | .inl (t,v) => treeSlot (t,.inr v)
  | .inr i => hashAt i

theorem exactSlots (i : Fin internal) : savedSlot i ↔ ∃ j, slot j = i := by
  constructor
  · rintro (⟨t,v,rfl⟩|⟨j,rfl⟩)
    · exact ⟨.inl (t,v),rfl⟩
    · exact ⟨.inr j,rfl⟩
  · rintro ⟨⟨t,v⟩|j,rfl⟩
    · exact .inl ⟨t,v,rfl⟩
    · exact .inr ⟨j,rfl⟩

theorem distinct : Function.Injective slot := by
  rintro (⟨t,v⟩|i) (⟨u,w⟩|j) h <;>
    simp only [slot,treeSlot,Schedule.prior,out,hashAt,Equiv.apply_eq_iff_eq,Sum.inl.injEq,
      Sum.inr.injEq,Prod.mk.injEq,reduceCtorEq] at h ⊢ <;> tauto

/-- Number calls within one attempt. C2 follows four copy challenges.
The folded tree follows row 32. Vertices run from the leaves to the root. -/
def widthTree := 2*N-1
def widthAttempt := 3*widthTree+245
def tick : Event → Fin 8 × Fin widthAttempt
  | .inl ((i,t),v) =>
    (i,⟨t.val*widthTree + (if t = 0 then 0 else if t = 1 then 13 else 200) +
      (widthTree-1-v.val),by
      unfold widthAttempt widthTree; unfold N at *; split_ifs <;> omega⟩)
  | .inr (i,k) =>
    (i,⟨(if k.val < 13 then 1 else if k.val < 200 then 2 else 3)*widthTree+k.val,by
      unfold widthAttempt widthTree N; split_ifs <;> omega⟩)

theorem tickInj : Function.Injective tick := by
  rintro (⟨⟨i,t⟩,v⟩|⟨i,k⟩) (⟨⟨j,s⟩,w⟩|⟨j,l⟩) h <;>
    simp only [tick,Prod.mk.injEq,Fin.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,
      widthTree,N] at * <;>
    split_ifs at h <;> (try omega) <;> simp_all
  all_goals
    have hv : v.val < 4194303 := v.isLt
    have hw : w.val < 4194303 := w.isLt
    try constructor
    all_goals apply Fin.ext; omega

def order : Event ≃ Fin (8*widthAttempt) :=
  Equiv.ofBijective (finProdFinEquiv ∘ tick)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨finProdFinEquiv.injective.comp tickInj,by
        simp only [Event,Forest.Tree,Vertex,CallsAt,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
        decide⟩)

theorem count : 8*widthAttempt = 100665232 ∧
    1 + 8*widthAttempt + internal ≤ 2^28 := by decide

#print axioms exactSlots
#print axioms distinct
#print axioms tickInj
#print axioms order
#print axioms count
end V2.ZK.Campaign.Seeded.Online
