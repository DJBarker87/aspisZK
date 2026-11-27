import GuardBridgeEarlyMGActual3

/-! All-index source-vector dictionary. Fin splitting is derived here;
no equality between a source weight and a split vector is a premise. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyMGIndexed8
open PTOP.EarlyRows PTOP.GuardBridgeEarlyDelta2
open PTOP.GuardBridgeEarlySuffix2 PTOP.GuardBridgeEarlySplit
open PTOP.GuardBridgeEarlyMGRound PTOP.GuardBridgeEarlyMGActual3
open PTOP.GuardBridgeEarlyPolynomialCore
variable {F : Type*} [Field F]

def before {n : Nat} {T : Type*} (v : Fin n → T) (i : Fin n) : Fin i.val → T :=
  fun j => v ⟨j.val,by omega⟩

def after {n : Nat} {T : Type*} (v : Fin n → T) (i : Fin n) : Fin (n-1-i.val) → T :=
  fun j => v ⟨i.val+1+j.val,by omega⟩

/-- Pure finite-vector split used to bind the actual scalar and row vectors. -/
theorem append_restrict {p q : Nat} {T : Type*} (v : Fin (p+(q+1)) → T) :
    Fin.append (fun j : Fin p => v (Fin.castAdd (q+1) j))
      (Fin.cons (v (Fin.natAdd p 0)) (fun j : Fin q => v (Fin.natAdd p j.succ))) = v := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp
  · refine Fin.cases ?_ (fun j => ?_) j <;> simp

/-- Scalar wrapper isolates the dependent Fin carrier from the wire algebra. -/
def suffixTerm {n : Nat} (row : Fin n → Bool) (w : Fin n → F)
    (p q : Nat) (AddedSuffixBound : p+q<n) : F :=
  linearForm (fun j : Fin q => w ⟨p+1+j.val,by omega⟩)
    (booleanPoint (fun j : Fin q => row ⟨p+1+j.val,by omega⟩))

theorem suffixTerm_congr {n : Nat} (row : Fin n → Bool) (w : Fin n → F)
    (p q r : Nat) (hq : p+q<n) (hr : p+r<n) (hlen : q=r) :
    suffixTerm row w p q hq=suffixTerm row w p r hr := by
  subst r
  rfl

/-- The same actual delta oracle at every index, with its prefix weight,
current bit and suffix linear form. Added conditions are structural lane
selection, the existing geometry, and the scalar degree bound. -/
theorem honestDelta_at {n : Nat} (row : Fin n → Bool) (w : Fin n → F)
    (tower constant v : F) (e : Nat) (alpha : Fin n → F) (i : Fin n)
    (lane : Fin 29) (dc : Column F n →ₗ[F] (Fin 56 → F))
    (nodes : Fin 28 → F) (AddedNodesInjective : Function.Injective nodes)
    (AddedLaneNonD : lane ≠ 28) (AddedExponentBound : e ≤ 26) :
    honestRounds (canonicalEncode nodes) n alpha
      (linearOracle (fun _ => weightPower w tower constant e) dc
        (Pi.single lane (Pi.single row v))) i =
      coeffWire (roundPolynomial
        (rowWeight (fun j : Fin i.val => row ⟨j.val,by omega⟩) ((List.ofFn alpha).take i.val)*tower*v)
        (linearForm (fun j : Fin i.val => w ⟨j.val,by omega⟩) ((List.ofFn alpha).take i.val)+
          linearForm (fun j : Fin (n-1-i.val) => w ⟨i.val+1+j.val,by omega⟩) (booleanPoint (fun j : Fin (n-1-i.val) => row ⟨i.val+1+j.val,by omega⟩)))
        (w i) constant e (row i)) := by
  rcases i with ⟨p,hp⟩
  obtain ⟨q,rfl⟩ : ∃ q, n=p+(q+1) := ⟨n-1-p,by omega⟩
  have hq : p+(q+1)-1-p=q := by omega
  let leftRow : Fin p → Bool := fun j => row (Fin.castAdd (q+1) j)
  let rightRow : Fin q → Bool := fun j => row (Fin.natAdd p j.succ)
  let leftW : Fin p → F := fun j => w (Fin.castAdd (q+1) j)
  let rightW : Fin q → F := fun j => w (Fin.natAdd p j.succ)
  have hr : Fin.append leftRow (Fin.cons (row (Fin.natAdd p 0)) rightRow)=row :=
    append_restrict row
  have hw : Fin.append leftW (Fin.cons (w (Fin.natAdd p 0)) rightW)=w :=
    append_restrict w
  have h := honestDelta_split leftRow (row (Fin.natAdd p 0)) rightRow
    leftW rightW (w (Fin.natAdd p 0)) tower constant v e alpha lane dc nodes
    AddedNodesInjective AddedLaneNonD AddedExponentBound
  rw [hr,hw] at h
  have hs := suffixTerm_congr row w p (p+(q+1)-1-p) q
    (by omega) (by omega) hq
  change _ = coeffWire (roundPolynomial
    (rowWeight (fun j : Fin p => row ⟨j.val,by omega⟩)
      ((List.ofFn alpha).take p)*tower*v)
    (linearForm (fun j : Fin p => w ⟨j.val,by omega⟩)
      ((List.ofFn alpha).take p)+
      suffixTerm row w p (p+(q+1)-1-p) (by omega))
    (w ⟨p,hp⟩) constant e (row ⟨p,hp⟩))
  rw [hs]
  simpa [suffixTerm,leftRow,rightRow,leftW,rightW,Fin.natAdd,Fin.castAdd,
    Fin.castLE,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

#print axioms suffixTerm_congr
#print axioms append_restrict
#print axioms honestDelta_at
end PTOP.GuardBridgeEarlyMGIndexed8
