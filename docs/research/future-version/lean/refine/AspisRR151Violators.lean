import AspisRR151SwitchMass
import AspisRR150Reuse

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round151
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round150.StableSelection
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

namespace Switch

def witness (t : A) : Sample := (e.symm ((fun _ => 0),(fun _ => 0),![t,0,0,0,0])).2

theorem reachable_count (x : X) : (Round150.classes (g x)).card = 2 := by
  have yes : true ∈ Round150.classes (g x) := (@Finset.mem_image Sample Bool (fun a b => Classical.propDecidable (a = b)) (g x) Finset.univ true).mpr
    ⟨witness 0,Finset.mem_univ _,by norm_num [witness,e,g]⟩
  have no : false ∈ Round150.classes (g x) := (@Finset.mem_image Sample Bool (fun a b => Classical.propDecidable (a = b)) (g x) Finset.univ false).mpr
    ⟨witness 1,Finset.mem_univ _,by norm_num [witness,e,g]⟩
  have sub : ({true,false} : Finset Bool) ⊆ Round150.classes (g x) := by
    intro l hl; simp only [Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> assumption
  have low := Finset.card_le_card sub
  have high := count x
  norm_num at low
  omega

theorem underdeclared_rejected : ¬PathCertificate S (0:A) 5 1 pre honest post det e
    (fun x => x) g actual ext coins slots windows (widths 1 0) := by
  intro cert
  have bound := cert.2.2.2.2.1 (fun _ => 0)
  rw [reachable_count] at bound
  omega

theorem discarded (x : X) (u : Sample) :
    ((trace S x (ti x u) (honest (ci x u)) (fun _ => none) 0)[5]?).map Prod.snd = none := by
  by_cases h : u (.inl 0) = (0:A) <;>
    simp [trace,honest,ci,ti,Round141.extend,S,h]

theorem discarded_rejected : ¬AddressOnly coins (fun (_ : X) (_ : Sample) => ({5} : Set Nat))
    ci ti g S (fun x => x) honest := by
  intro ao
  have eq := ao.2 (fun _ => 0) (witness 1) 5 (by simp)
  rw [discarded] at eq
  contradiction

theorem discard_mass (x : X) : mean (fun u : Sample => if
    ((trace S x (ti x u) (honest (ci x u)) (fun _ => none) 0)[5]?).map Prod.snd ≠ some true
    then (1:ℚ) else 0) = 1 := by simp [discarded,mean_const]

def wrongExtension (x : X) (_ : Bool) : Sample → Finset J := ext x true

theorem wrong_stable (x : X) (l : Bool) : Stable (wrongExtension x l) := extension_stable x true

theorem disagreement (x : X) (u : Sample) :
    wrongExtension x (g x u) u ≠ actual x u ↔ u (.inl 0) ≠ (0:A) := by
  by_cases h : u (.inl 0) = (0:A) <;> cases hq : q (u (.inl 0)) <;>
    simp [wrongExtension,ext,actual,h,hq] <;> decide

theorem disagreement_mass (x : X) : mean (fun u : Sample =>
    if wrongExtension x (g x u) u ≠ actual x u then (1:ℚ) else 0) = 3/4 := by
  simp_rw [disagreement]
  rw [coordinate_mean (A := Alphabet A A (Fin 5) Unit) (.inl 0)
    (fun a : A => if a ≠ 0 then (1:ℚ) else 0)]
  norm_num [mean,Fin.sum_univ_succ]

theorem disagreement_rejected : ¬PathCertificate S (0:A) 5 2 pre honest post det e
    (fun x => x) g actual wrongExtension coins slots windows (widths 1 0) := by
  intro cert
  have ag := cert.2.2.2.2.2.2.1 (fun _ => 0) (witness 1)
  have ne := (disagreement (fun _ => 0) (witness 1)).mpr (by norm_num [witness,e])
  exact ne ag

/-- These are rejections of final structural premises, with their event
masses. The invalid count/extension declarations do not change the program. -/
theorem final_diagnostics :
    (∀ x, (Round150.classes (g x)).card = 2) ∧
    (∀ x, mean (fun u : Sample => if wrongExtension x (g x u) u ≠ actual x u then (1:ℚ) else 0) = 3/4) ∧
    (∀ x, mean (fun u : Sample => if
      ((trace S x (ti x u) (honest (ci x u)) (fun _ => none) 0)[5]?).map Prod.snd ≠ some true
      then (1:ℚ) else 0) = 1) ∧
    mean (fun c : Unit → A => mean (fun H : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual H pre (honest c) post))) = 3/16 :=
  ⟨reachable_count,disagreement_mass,discard_mass,actual_mass⟩
end Switch

namespace Publishing
open Round148.Violators
abbrev A := Round147.Violators.A

theorem rejected : ¬AddressOnly
    (fun (_ : Unit) (_ : Fin 1 → A) => (∅ : Set Unit))
    (fun (_ : Unit) (_ : Fin 1 → A) => ({0} : Set Nat))
    Round150.Publishing.ci Round150.Publishing.ti
    (fun (_ : Unit) (_ : Fin 1 → A) => ()) leakShared (fun _ => leakH) leafLeak :=
  Round150.Publishing.rejected

theorem actual_mass : mean (fun c : Unit → A => mean (fun H : Round148.Violators.J → A =>
    Round146.score (HiddenEvent leakShared leakDet)
      (Round146.actual H (.done ()) (leafLeak c) (fun pi _ => leakPost pi)))) = 1 := by
  have point (c : Unit → A) (H : Round148.Violators.J → A) :
      Round146.score (HiddenEvent leakShared leakDet)
        (Round146.actual H (.done ()) (leafLeak c) (fun pi _ => leakPost pi)) = 1 := by
    simp [Round146.score,Round146.Core.score,HiddenEvent,Round146.actual_plain,Round143.actual,
      Round146.erase,leafLeak,leakPost,eval,Round139.Hidden,leakShared,leakDet,
      Round139.freshCache,Round139.cache,put]
  simp only [point,mean_const]

#print axioms rejected
#print axioms actual_mass
#print axioms Round148.Violators.leaf_answer_mass
end Publishing

#print axioms Switch.reachable_count
#print axioms Switch.underdeclared_rejected
#print axioms Switch.discarded
#print axioms Switch.discarded_rejected
#print axioms Switch.discard_mass
#print axioms Switch.wrong_stable
#print axioms Switch.disagreement
#print axioms Switch.disagreement_mass
#print axioms Switch.disagreement_rejected
#print axioms Switch.final_diagnostics
end AspisRR.Round151
