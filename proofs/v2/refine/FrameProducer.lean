import ProducerKeys
namespace V2.Refine
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
noncomputable section
open scoped Classical

variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

theorem frame_sizes {r : ℕ} {tag : Bytes} {n : ℕ} (sh : shape r = some (tag,n)) :
    let m := 38 + tag.length + n
    m ≠ 66 ∧ m ≠ 194 ∧ m ≠ 546 ∧ m ≠ header.length + 2037 + 32 := by
  have hdr : header.length < 100 := by decide
  unfold shape at sh
  repeat' split at sh
  all_goals first | contradiction | (cases sh; simp only [List.length_cons,List.length_nil]; omega)

theorem frame_byte {r : ℕ} (hr : r ≤ 55) : (160+r).toUInt8.toNat - 160 = r := by
  have small : 160 + r < 256 := by omega
  simp [Nat.mod_eq_of_lt small]

theorem frame_row {data rest : Bytes} {r : ℕ} (hr : r ≤ 55)
    (drop : data.drop 32 = 0 :: (160+r).toUInt8 :: rest) : Exchange.row data = r := by
  have byte : data[33]? = some (160+r).toUInt8 := by
    have step : (data.drop 32)[1]? = data[32+1]? := List.getElem?_drop
    exact step.symm.trans (by rw [drop]; rfl)
  exact (congrArg (fun z : Option UInt8 => (z.getD 0).toNat - 160) byte).trans (frame_byte hr)

theorem parse_frame {x claims f : Bytes} {r : ℕ} (hr : r ≤ 55)
    (fr : frameBytes x claims r = some f) (d : Digest) :
    let data := octets d ++ f
    NoSlot data ∧ ∃ root, parse data = .ask (stageOf r).1 (stageOf r).2 data d root := by
  unfold frameBytes at fr
  cases sh : shape r with
  | none => simp [sh] at fr
  | some z =>
    obtain ⟨tag,n⟩ := z
    simp only [sh,Option.bind_eq_bind,Option.bind_some] at fr
    have take {P : Prop} [Decidable P] {v : Bytes} (h : (if P then some v else none) = some f) :
        P ∧ v = f := by split at h; exact ⟨by assumption,Option.some.inj h⟩; contradiction
    obtain ⟨good,rfl⟩ := take fr
    · intro data
      have sz : data.length = 38 + tag.length + n := by
        simp only [data,List.length_append,octets_size,le32,List.length_cons,List.length_nil,good.2.1]
        omega
      have drop : data.drop 32 = [0,(160+r).toUInt8] ++ (tag ++ le32 n) ++ pieces x claims r n := by
        unfold data
        rw [← octets_size d,List.drop_left]
      have rowEq : Exchange.row data = r := frame_row hr drop
      have framedEq : framed data r := by
        refine ⟨tag,n,sh,sz,?_⟩
        rw [drop,List.take_left' (by simp [le32]; omega),List.append_assoc]
      obtain ⟨a,b,c,l⟩ := frame_sizes sh
      have ne : data ≠ branch (digest data 2) (digest data 34) := by
        intro eq
        have same := congrArg List.length eq
        simp only [branch,List.length_append,octets_size,List.length_cons,List.length_nil] at same
        omega
      have nl : ¬leaf data := by unfold leaf; omega
      refine ⟨no_long (by omega),?_⟩
      rw [parse,ite_eq_right ne,ite_eq_right nl,ite_eq_right (by omega),ite_eq_right (by omega),
        rowEq,ite_eq_left framedEq]
      simp only [data,digest_prefix]
      exact ⟨_,rfl⟩

#print axioms frame_sizes
#print axioms frame_byte
#print axioms frame_row
#print axioms parse_frame
end
end V2.Refine
