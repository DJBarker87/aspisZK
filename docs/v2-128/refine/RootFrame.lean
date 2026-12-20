import RootRecord
namespace V2.Refine
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
noncomputable section
open scoped Classical

variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

theorem active_root {i : Test} {n : ℕ} {x : Bytes} {d v : Digest} (notCopy : i ≠ .copy)
    (read : parse x = .ask i n x d v) :
    v = if Exchange.row x = 4 then digest x 39 else
      if Exchange.row x = 33 then digest x 38 else 0 := by
  unfold parse at read
  split at read
  · cases read
  split at read
  · cases read
  split at read
  · cases read; contradiction
  split at read
  · cases read; contradiction
  split at read
  · exact (Key.ask.inj read).2.2.2.2.symm
  split at read <;> cases read
  contradiction

theorem prefix_root {pre body : Bytes} {n : ℕ} (sz : pre.length = n) (len : 32 ≤ body.length) :
    octets (digest (pre ++ body) n) = body.take 32 := by
  rw [octets_slice _ _ (by rw [List.length_append,sz]; omega),slice,← sz,List.drop_left]

theorem root_from_row {x claims : Bytes} {s : Stops} {d z : Digest} (recd : Recorded t e l)
    (run : rows.foldlM (step t (script recd) x claims s) d = some z)
    {r : ℕ} (mem : r ∈ rows) (hr : r = 4 ∨ r = 33)
    {tag : Bytes} {n : ℕ} (sh : shape r = some (tag,n))
    (len : 32 ≤ n) (size : tag.length = if r = 4 then 1 else 0) :
    octets (script recd (stageOf r).1 (stageOf r).2).root = (pieces x claims r n).take 32 := by
  obtain ⟨u,f,fr,inp⟩ := parsed_row run mem
  simp only [frameBytes,sh,Option.bind_eq_bind,Option.bind_some] at fr
  have take {P : Prop} [Decidable P] {v : Bytes} (h : (if P then some v else none) = some f) :
      P ∧ v = f := by split at h; exact ⟨by assumption,Option.some.inj h⟩; contradiction
  obtain ⟨good,rfl⟩ := take fr
  · have lab := record_label recd (stageOf r).1 (stageOf r).2 (by rcases hr with rfl|rfl <;> decide)
    dsimp only at lab
    rw [inp] at lab
    have root := active_root (by rcases hr with rfl|rfl <;> decide) lab
    rw [frame_row (r := r) (by omega) (by rw [← octets_size u,List.drop_left]; rfl)] at root
    rw [root,← List.append_assoc]
    rcases hr with rfl|rfl
    · rw [ite_eq_left rfl]
      exact prefix_root (by simp [octets_size,le32,size]) (good.2.1.symm ▸ len)
    rw [ite_eq_right (by decide),ite_eq_left rfl]
    exact prefix_root (by simp [octets_size,le32,size]) (good.2.1.symm ▸ len)

#print axioms active_root
#print axioms prefix_root
#print axioms root_from_row
end
end V2.Refine
