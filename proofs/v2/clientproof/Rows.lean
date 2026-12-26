import Link
noncomputable section
namespace V2.ClientProof
open Aeneas Aeneas.Std Coupling Coupling.Fifteen.Client Sound Sound.RO Sound.RO.Exchange
open ZK3 ZK3.Campaign.Seeded R3.Witness
open scoped V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

-- Use the natural representatives, before reduction modulo the field order.
def words (t : CTrace) (c : Fin 27) := (clientColumn t c).val.map UScalar.val

theorem shape (t : CTrace) (a : Rows) :
    (∀ c, (clientColumn t c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (clientColumn t c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : M) = a c r) ↔
    ∀ c, words t c = List.ofFn (fun r => (a c r).val) := by
  constructor
  · intro h c
    apply List.ext_getElem
    · rw [words,List.length_map,List.length_ofFn,(h c).1]
    intro i hi hj
    rw [List.length_ofFn] at hj
    obtain ⟨x,get,small,eq⟩ := (h c).2 ⟨i,hj⟩
    simp only [words,List.getElem_map,List.getElem_ofFn]
    rw [← eq]
    refine Eq.trans ?_ (ZMod.val_natCast_of_lt small).symm
    exact congrArg UScalar.val (Option.some.inj ((List.getElem?_eq_getElem (show i < (clientColumn t c).val.length by rw [(h c).1]; exact hj)).symm.trans get))
  · intro h c
    have len := congrArg List.length (h c)
    rw [words,List.length_map,List.length_ofFn] at len
    refine ⟨len,?_⟩
    intro r
    have lt : r.val < (clientColumn t c).val.length := by rw [len]; exact r.isLt
    have e := congrArg (fun l : List Nat => l[r.val]?) (h c)
    simp only [words,List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some,
      List.getElem?_eq_getElem (show r.val < (List.ofFn (fun i => (a c i).val)).length by
        rw [List.length_ofFn]; exact r.isLt),List.getElem_ofFn,Option.some.injEq] at e
    refine ⟨_,List.getElem?_eq_getElem lt,?_,?_⟩
    · rw [e]
      exact (a c r).val_lt
    · rw [e]
      exact ZMod.natCast_zmod_val (a c r)

def actual (t : CTrace) : Rows := fun c r => ((words t c)[r.val]?.getD 0 : Nat)

theorem actual_eq (t : CTrace) (a : Rows) (h : ∀ c, words t c = List.ofFn (fun r => (a c r).val)) :
    actual t = a := by
  funext c r
  rw [actual,h,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact r.isLt),List.getElem_ofFn]
  exact ZMod.natCast_zmod_val (a c r)

open Sound.IOP ZK3.Honest ZK3.Campaign.Seeded.Online Wire Wire.Joint MultiRho3
variable {I : Type} (args : I → Args) (pub : I → Wire.PublicPayment)
    (t : I → CTrace) (s : I → CPublic)
    (D : Geometry M F G)
    (v : ∀ i, ValidTrace (Payment.Pin3.relation (Wire.statement (pub i)).statement D))

def physical (i : I) : Rows := fun c r => (v i).1 c (Payment.number.symm r)

theorem payment_iff :
    build call args decode pub (fun j => ⟨statement (s j),trace (t j)⟩) (physical pub D v) ↔
    ∀ j, call (args j) = .ok (.Ok (t j,s j)) ∧
      (∃ b, (s j).encode_public_bytes = .ok (.Ok b) ∧
        ProverRefine2.bytes b.val = List.ofFn (Wire.statement (pub j)).bytes.bytes) ∧
      ∀ c, words (t j) c = List.ofFn (fun r => ((v j).1 c (Payment.number.symm r)).val) := by
  rw [build_iff]
  simp only [shape,physical]

theorem valid_rows (h :
    build call args decode pub (fun j => ⟨statement (s j),trace (t j)⟩) (physical pub D v)) (j : I) :
    logical (actual (t j)) = (v j).1 ∧
    IOP.Valid (Payment.Pin3.relation (Wire.statement (pub j)).statement D)
      (logical (clean (actual (t j)))) := by
  have he := actual_eq _ (physical pub D v j) (((payment_iff args pub t s D v).mp h j).2.2)
  have e : logical (actual (t j)) = (v j).1 := by
    funext c r
    simp only [he,logical,physical,Equiv.symm_apply_apply]
  exact ⟨e,(validity D _ _).mpr (by rw [e]; exact (v j).2)⟩

#print axioms payment_iff
#print axioms valid_rows
#print axioms shape
#print axioms actual_eq
end V2.ClientProof
