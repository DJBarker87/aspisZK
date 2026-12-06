import I3CopyNativeState
import I3CopyAttachment
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def nativeCopyRow (state : CopyNativeState) : aspis_statement.pool_v1.pair_forest_copy_terminal.CopyRowExtension :=
  { producer_values:=state.1,producer_weights:=state.2.1,consumer_values:=state.2.2.1,consumer_weights:=state.2.2.2 }

def copyPolyRow (state : CopyPolyState) (s : Fin 4) (i : Fin 2) :=
  match s.val with
  | 0 => state.pv i.val
  | 1 => state.pw i.val
  | 2 => state.cv i.val
  | _ => state.cw i.val

theorem nativeCopyRow_canonical (actual : CopyNativeState) (hc : CopyNativeCanonical actual) :
    ∀ s : Fin 4, ∀ q ∈ (copyRowArray (nativeCopyRow actual) s).val, CanonQM31 q := by
  obtain ⟨cpv,cpw,ccv,ccw⟩ := hc
  intro s
  fin_cases s
  · exact cpv
  · exact cpw
  · exact ccv
  · exact ccw

theorem copyPolyRow_readback (actual : CopyNativeState) (model : CopyPolyState) (x : QM31Exact)
    (hr : CopyNativeReads actual model x) :
    ∀ s : Fin 4, ∀ i : Fin 2, (copyPolyRow model s i).eval x=absQM31 ((copyRowArray (nativeCopyRow actual) s)[i.val]!) := by
  obtain ⟨epv,epw,ecv,ecw⟩ := hr
  intro s i
  fin_cases s
  · exact epv i.val
  · exact epw i.val
  · exact ecv i.val
  · exact ecw i.val

theorem copyPolyRow_degree (state : CopyPolyState) (hc : CopyPolyDegree state) :
    (∀ i : Fin 2, (copyPolyRow state 0 i).natDegree≤2 ∧ (copyPolyRow state 2 i).natDegree≤2) ∧
    (∀ i : Fin 2, (copyPolyRow state 1 i).natDegree≤1 ∧ (copyPolyRow state 3 i).natDegree≤1) := by
  obtain ⟨hpv,hpw,hcv,hcw⟩ := hc
  exact ⟨fun i => ⟨hpv i.val,hcv i.val⟩,fun i => ⟨hpw i.val,hcw i.val⟩⟩

#print axioms nativeCopyRow_canonical
#print axioms copyPolyRow_readback
#print axioms copyPolyRow_degree
end I3
