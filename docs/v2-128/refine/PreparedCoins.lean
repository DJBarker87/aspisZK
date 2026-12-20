import PrepPhases
import ScalarLog
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_verify
noncomputable section
variable {H : Bytes → Block}

theorem short_section {b data : Slice U8} {i j : Usize} (len : b.val.length = 65372)
    (le : i.val ≤ j.val) (bound : j.val ≤ 65372) (read : sectionAt b i j = Result.ok data) :
    data.val.length < 2^32 := by
  obtain ⟨s,e,l,_⟩ := region b i j (j.val-i.val) (by omega) (by omega)
  have eq : s = data := by rw [← Result.ok.injEq,← e]; exact read
  subst s
  omega

theorem short_pair (h : SHA H) (st : State) (row : U8) (data : Slice U8)
    (len : data.val.length < 2^32) {v next ks}
    (run : Returns H (Observed.TranscriptF5_scalar_g st row data false) (v,next) ks) :
    CanonG v := by
  have ev := run.1
  rw [Observed.back_TranscriptF5_scalar_g] at ev
  obtain ⟨z,eq,cz,_⟩ := fold_pair H h st row data len
  rw [ev,Result.ok.injEq,Prod.mk.injEq] at eq
  exact eq.1.symm ▸ cz

theorem short_single (h : SHA H) (st : State) (row : U8) (data : Slice U8)
    (len : data.val.length < 2^32) {v next ks}
    (run : Returns H (Observed.TranscriptF5_scalar_f st row data false) (v,next) ks) :
    CanonF v := by
  obtain ⟨z,⟨eq,_⟩,cz,_⟩ := scalar_log H h st row data len
  rw [run.1,Result.ok.injEq,Prod.mk.injEq] at eq
  exact eq.1.symm ▸ cz

def PreparedCoins (p : PreparedF5W24) (g : BatchValues) :=
  CanonF p.kappa ∧ CanonF p.rho ∧ (∀ a ∈ p.alpha.val, CanonG a) ∧
  (∀ a ∈ g.val, CanonG a)

theorem prepared_coins (h : SHA H) {b s p g ks} (phases : PrepPhases H b s p g ks)
    (len : b.val.length = 65372) : PreparedCoins p g := by
  obtain ⟨_,_,_,_,_,ood,inactive,first,second,_,st,t₁,t₂,t₃,_,t₅,_,u,v,_,eo,ed,ef,ec,_,ea,_,
    _,_,_,_,_,_,_,_,_,_,r30,r31,r32,r33,_,r35,_⟩ := phases
  have ca := short_pair h _ _ _ (short_section len (by decide) (by decide) ef) r32
  have cb := short_pair h _ _ _ (short_section len (by decide) (by decide) ec) r33
  refine ⟨short_single h _ _ _ (short_section len (by decide) (by decide) ed) r31,
    short_single h _ _ _ (by simp) r35,by simp [ea,ca,cb],?_⟩
  obtain ⟨out,eq,batch⟩ := affine H h st ood (short_section len (by decide) (by decide) eo)
  have ev := r30.1
  rw [Observed.back_TranscriptF5_sample_affine_g] at ev
  rw [ev,Result.ok.injEq,Prod.mk.injEq] at eq
  rw [← eq.1] at batch
  intro a ha
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
  have lt := (List.getElem?_eq_some_iff.mp hj).choose
  rw [g.property] at lt
  obtain ⟨z,e,c,_⟩ := batch j lt
  rw [hj,Option.some.injEq] at e
  exact e.symm ▸ c

#print axioms short_section
#print axioms short_pair
#print axioms short_single
#print axioms prepared_coins
end
end V2.Refine
