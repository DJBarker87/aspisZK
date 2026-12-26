import HostWindow
namespace V2.Refine
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
noncomputable section
open scoped Classical

variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

theorem found_label {i : Test} {k : ℕ} {a : SlotRecord Q}
    (found : findSlot t i k l = some a) :
    parse (input t a.pos) = .ask i k (input t a.pos) a.prev a.root := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rw [findSlot] at found
    split at found
    · rename_i j n data d root eq
      split at found
      · rename_i good
        obtain ⟨rfl,rfl,rfl⟩ := good
        obtain rfl := Option.some.inj found
        exact eq
      exact ih found
    exact ih found

theorem record_label (r : Recorded t e l) (i : Test) (k : ℕ) (lt : k < arity i) :
    let a := script r i k
    parse (input t a.pos) = .ask i k (input t a.pos) a.prev a.root := by
  obtain ⟨a,found⟩ := Option.isSome_iff_exists.mp (r.complete i k lt)
  rw [script,found]
  exact found_label found

theorem octets_slice (x : Bytes) (m : ℕ) (len : m+32 ≤ x.length) :
    octets (digest x m) = slice x m 32 := by
  rw [digest_drop]
  unfold slice octets digest
  simp only [Equiv.symm_apply_apply]
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_take,List.length_drop]; omega
  intro j hj ht
  rw [List.getElem_ofFn,List.getElem_take]
  change (((x.drop m)[0+j]?).getD 0).toNat.toUInt8 = _
  have lt : j < (x.drop m).length := by rw [List.length_take] at ht; omega
  rw [zero_add,List.getElem?_eq_getElem lt]
  simp

theorem parsed_row {d z : Digest} {rs : List ℕ} {j : Script Q} {x claims : Bytes} {s : Stops}
    (run : rs.foldlM (step t j x claims s) d = some z) {r : ℕ} (mem : r ∈ rs) :
    ∃ state f, frameBytes x claims r = some f ∧
      input t (j (stageOf r).1 (stageOf r).2).pos = octets state ++ f := by
  induction rs generalizing d with
  | nil => contradiction
  | cons a rs ih =>
    simp only [List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    obtain ⟨v,one,rest⟩ := run
    rcases List.mem_cons.mp mem with rfl|later
    · simp only [Sequential.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at one
      obtain ⟨f,fr,_,gu,_⟩ := one
      exact ⟨d,f,fr,by by_contra ne; simp [guard,ne] at gu⟩
    exact ih rest later

#print axioms found_label
#print axioms record_label
#print axioms octets_slice
#print axioms parsed_row
end
end V2.Refine
