import P5.Exchange
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
open scoped Classical V2.Sound.Concrete
namespace V2.Sound.RO.Exchange

variable {Q : ℕ} {A B C : Type}

def pair (A : Type) (B C : A → Type) :
    ((∀ i, B i) × (∀ i, C i)) ≃ (∀ i, B i × C i) :=
  (Equiv.arrowProdEquivProdArrow A B C).symm

def line : Line₁ ≃ Fin (2^21) := finProdFinEquiv

/-- The residue is the low 21 bits. The other eleven bits stay
available to an observer who reads a whole digest. -/
def word : (Line₁ × Fin 2048) ≃ Fin (2^32) :=
  (Equiv.prodComm _ _).trans ((Equiv.prodCongr (Equiv.refl _) line).trans finProdFinEquiv)

theorem low (v : Line₁ × Fin 2048) : (word v).val % 2^21 = (line v.1).val := by
  change ((line v.1).val + 2^21 * v.2.val) % 2^21 = _
  simp

def scanWords : ((Fin 64 → Line₁) × (Fin 64 → Fin 2048)) ≃ (Fin 8 → Digest) :=
  (pair _ _ _).trans <| (Equiv.piCongrRight (fun _ => word)).trans <|
    (Equiv.arrowCongr (finProdFinEquiv (m := 8) (n := 8)).symm (Equiv.refl _)).trans <|
      (Equiv.curry _ _ _).trans (Equiv.piCongrRight (fun _ => finFunctionFinEquiv))

def width : Test → ℕ
  | .queries => 8
  | .ood => 16
  | _ => 1

def spare (i : Test) := if i = .queries then 2048 else 1
abbrev Extra (i : Test) := Fin 64 → Fin (spare i)
instance (i : Test) : NeZero (spare i) := by unfold spare; split <;> infer_instance

variable (e : Fin orderF ≃ F)
abbrev Slot := Σ i, Fin (v2 e i).count × Fin (width i)
abbrev Pad := ∀ i, Fin (v2 e i).count → Extra i

def expand (i : Test) : ((v2 e i).X × Extra i) ≃ (Fin (width i) → Digest) := by
  cases i
  all_goals first
    | exact scanWords
    | exact (Equiv.prodUnique _ (Fin 64 → Fin 1))
    | exact (Equiv.prodUnique _ (Fin 64 → Fin 1)).trans (Equiv.funUnique (Fin 1) Digest).symm

def bundle : (Raw (v2 e) × Pad e) ≃ (Slot e → Digest) :=
  (pair _ _ _).trans <| (Equiv.piCongrRight fun i =>
    (pair _ _ _).trans <| (Equiv.piCongrRight fun _ => expand e i).trans
      (Equiv.curry _ _ _).symm).trans (Equiv.piCurry (fun _ _ => Digest)).symm

abbrev Reservoir (Q : ℕ) := Fin Q × Slot e

def supply (Q : ℕ) : ((Fin Q → Answer (Raw (v2 e))) × (Fin Q → Pad e)) ≃
    Supply Q (Reservoir e Q) :=
  ((Equiv.prodCongr (pair _ _ _).symm (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _)).trans <| Equiv.prodCongr (Equiv.refl _)
      ((pair _ _ _).trans <| (Equiv.piCongrRight fun _ => bundle e).trans
        (Equiv.curry _ _ _).symm)

abbrev Bytes := List UInt8
abbrev Trace := List (Bytes × Digest)
abbrev User := ℕ → Trace → Bytes

/-- Every call consumes a word. A repeated string gets the first answer. -/
def byteRun (user : User) : (n : ℕ) → Trace → Words n → Trace
  | 0, l, _ => l
  | n+1, l, w =>
    let k := user n l
    let y := (l.lookup k).getD (w 0)
    byteRun user n ((k,y)::l) (Fin.tail w)

def transcript (user : User) (route : Route Q (Reservoir e Q))
    (v : (Fin Q → Answer (Raw (v2 e))) × (Fin Q → Pad e)) :=
  byteRun user Q [] (answers route (supply e Q v))

attribute [local irreducible] supply bundle

theorem changeTape {J T : Type} [Fintype J] [Fintype T]
    (user : User) (route : Route Q J) (f : T ≃ Supply Q J) (E : Trace → Prop) :
    prob (event fun w => E (byteRun user Q [] w)) =
      prob (event fun v => E (byteRun user Q [] (answers route (f v)))) := by
  rw [← law route (fun w => E (byteRun user Q [] w))]
  exact (transport f (fun w => E (byteRun user Q [] (answers route w)))).symm

theorem bytes (user : User) (route : Route Q (Reservoir e Q)) (E : Trace → Prop) :
    prob (event fun w => E (byteRun user Q [] w)) =
      prob (event fun v => E (transcript e user route v)) := by
  exact changeTape user route (supply e Q) E

#print axioms low
#print axioms bytes
end V2.Sound.RO.Exchange
