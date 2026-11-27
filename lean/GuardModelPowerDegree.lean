import GuardModelPrefixDegree

/-! G1: symbolic degree for a power-weighted unit source on every prefix.
Only the generic exponent bound is used. No concrete 1024-cell evaluation. -/
noncomputable section
namespace PTOP.GuardModel
open Polynomial PTOP.EarlyRows PTOP.GuardBridgeEarlyDelta2
open PTOP.GuardBridgeEarlySuffix2 PTOP.GuardBridgeEarlySplit
open PTOP.GuardBridgeEarlyMGRound PTOP.GuardBridgeEarlyMGEncode2
open PTOP.GuardBridgeEarlyMGIndexed8

 theorem prefixDegree_power_delta {F : Type*} [Field F] {n : Nat}
    (row : Fin n → Bool) (w : Fin n → F) (tower constant v : F)
    (e : Nat) (he : e ≤ 26) (lane : Fin 29) :
    PrefixDegree n (fun x => mask (fun _ => weightPower w tower constant e)
      (Pi.single lane (Pi.single row v)) x) := by
  intro x q hx
  obtain rfl : n=x.length+(q+1) := hx.symm
  let left : Fin x.length → Bool := fun j => row (Fin.castAdd (q+1) j)
  let right : Fin q → Bool := fun j => row (Fin.natAdd x.length j.succ)
  let aw : Fin x.length → F := fun j => w (Fin.castAdd (q+1) j)
  let bw : Fin q → F := fun j => w (Fin.natAdd x.length j.succ)
  let bit := row (Fin.natAdd x.length 0)
  let b := w (Fin.natAdd x.length 0)
  have hr : Fin.append left (Fin.cons bit right)=row := append_restrict row
  have hw : Fin.append aw (Fin.cons b bw)=w := append_restrict w
  refine ⟨roundPolynomial (rowWeight left x*tower*v)
    (linearForm aw x+linearForm bw (booleanPoint right)) b constant e bit,?_,?_⟩
  · have hd := roundPolynomial_natDegree (rowWeight left x*tower*v)
      (linearForm aw x+linearForm bw (booleanPoint right)) b constant e bit
    omega
  · intro X
    have h := cube_round_weightPower left bit right aw bw b tower constant v e x X lane rfl
    rw [hr,hw] at h
    exact h.symm

 theorem power_delta_degree27 {F : Type*} [Field F] {n : Nat}
    (row : Fin n → Bool) (w : Fin n → F) (tower constant v : F)
    (e : Nat) (he : e ≤ 26) (lane : Fin 29) (alpha : Fin n → F) :
    Degree27 n alpha (fun x => mask (fun _ => weightPower w tower constant e)
      (Pi.single lane (Pi.single row v)) x) :=
  degree27_of_prefixDegree n alpha _
    (prefixDegree_power_delta row w tower constant v e he lane)

/-- One Boolean coordinate, three field values: tests the actual power/delta
consumer, not just the prefix interface. -/
 theorem smallest_power_delta_degree (alpha : Fin 1 → ZMod 3) :
    Degree27 1 alpha (fun x => mask
      (fun _ => weightPower (fun _ : Fin 1 => (1 : ZMod 3)) 1 1 2)
      (Pi.single (27 : Fin 29) (Pi.single (fun _ : Fin 1 => true) 1)) x) :=
  power_delta_degree27 _ _ _ _ _ 2 (by omega) 27 alpha

#print axioms prefixDegree_power_delta
#print axioms power_delta_degree27
#print axioms smallest_power_delta_degree
end PTOP.GuardModel
