import compose.Serial
import compose.Games
import compose.SoundPerProof

noncomputable section
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
namespace V2.Compose.Linked
open Aeneas Aeneas.Std V2.Sound.IOP V2.Redirect V2.Redirect2 V2Model Extract10
open V2.Prover7.Withdrawal

def address (a : Array U8 32#usize) : Payment.Address :=
  fun i => ⟨(a.val[i.val]'(by rw [a.property]; exact i.isLt)).val % 256, Nat.mod_lt _ (by decide)⟩

def pay : Payment.Public :=
  ⟨statement,address pool,address domain,address payout,address destination,
   address pool,address domain,1,2,digestM current⟩

def envelope : V2.Sound.RO.Exchange.Strict.Run.Envelope := ⟨1,address delivery,⟨0,by decide⟩⟩

private theorem before_empty (j : ℕ) (hj : j < 20) (ne : j ≠ 0) :
    pay.frontier j = Payment.emptyAt j := by
  funext i
  interval_cases j <;> first | contradiction | (fin_cases i <;> rfl)

private theorem after_empty (j : ℕ) (hj : j < 20) (ne : j ≠ 1) :
    pay.after j = Payment.emptyAt j := by
  funext i
  interval_cases j <;> first | contradiction | (fin_cases i <;> rfl)

theorem validated : Payment.validate pay = some statement := by
  apply (Payment.validated _ _).mpr
  refine ⟨⟨⟨?_,?_,by decide,⟨fun h => absurd h (by decide),?_⟩,
    fun _ => ⟨by decide,by decide,?_⟩⟩,
    ⟨rfl,rfl,rfl,by decide,rfl,fun j hj hne => ?_⟩,
    ⟨by decide,fun h => absurd h (by decide),fun j hj h => ?_⟩,
    ⟨by decide,fun h => absurd h (by decide),fun j hj h => ?_⟩⟩,rfl⟩
  all_goals try exact fun eq => absurd (congrFun eq 0) (by decide)
  · have ne : j ≠ 1 := hne
    rw [after_empty j hj ne]
    split
    · rfl
    · rename_i neg
      exact (before_empty j hj (fun e => neg (.inl (e ▸ (by decide : 0 < Payment.carry statement))))).symm
  · exact before_empty j hj (by rintro rfl; exact absurd h (by decide))
  · exact after_empty j hj (by rintro rfl; exact absurd h (by decide))

/-- A constant from the public test recording. No wallet port is read. -/
def literal (x : Key) : Code 1 := ⟨[⟨0,false,.lit x⟩],fun _ => 0⟩

theorem read_literal (x : Key) {h : ℕ} (p : Fin h → Port) (i : Fin 1) :
    read (literal x) p i = x := rfl

theorem charged_pair (p : Fin 1 → Port) :
    (run p (literal key).body (fun _ => 0)).cost.total +
      (run p (literal salt).body (fun _ => 0)).cost.total = 256 ∧
    256 + overhead 1 1 = 400 := by
  rw [charged,charged]
  exact ⟨rfl,rfl⟩

#print axioms validated
#print axioms read_literal
#print axioms charged_pair
end V2.Compose.Linked
