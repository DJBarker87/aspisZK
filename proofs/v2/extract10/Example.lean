import extract10.Campaign

noncomputable section
namespace V2Model.Extract10.Example
open V2.Redirect V2.Redirect2 V2Model.Redirect3 V2Model.FG
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Query both roles on the deposit. Use the change salt as the
second serial input, then repeat the first query. -/
def sequence (s : Key) : List Step :=
  [⟨1,false,.lit s⟩, ⟨2,false,.pk 0⟩, ⟨3,false,.query 0 1 none⟩,
   ⟨4,false,.query 0 1 (some false)⟩, ⟨5,false,.query 0 1 (some true)⟩,
   ⟨6,false,.query 0 4 none⟩, ⟨7,false,.query 0 1 none⟩]

theorem response (p : Extract9.Interface 1) (s : Key) :
    let v := (run (ports p) (sequence s) (fun _ => 0)).val
    v 2 = p.pk 0 ∧ v 3 = p.serial 0 s ∧ v 4 = p.output 0 s false ∧
      v 5 = p.output 0 s true ∧ v 6 = p.serial 0 (p.output 0 s false) ∧ v 7 = v 3 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem real (x : Keys 1) (s : Key) :
    (run (ports (Extract9.expose x)) (sequence s) (fun _ => 0)).val 6 =
      nf (joinInput (x 0) (d1 false (x 0) s)) :=
  (response (Extract9.expose x) s).2.2.2.2.1

theorem price (p : Extract9.Interface 1) (s : Key) :
    calls (sequence s) = 5 ∧
    (run (ports p) (sequence s) (fun _ => 0)).cost.total = 6029 := by
  rw [charged,← paidCalls]
  exact ⟨rfl,rfl⟩

/-- A zero instruction budget permits only the zero initial contents. -/
theorem empty {h k : ℕ} (p : Fin h → Port) (c : Code k)
    (free : bill c.body = 0) (i : Fin k) : read c p i = 0 := by
  have e := paidCalls c.body
  have len : c.body.length = 0 := by omega
  unfold read
  rw [List.length_eq_zero_iff.mp len]
  rfl

#print axioms response
#print axioms real
#print axioms price
#print axioms empty
end V2Model.Extract10.Example
