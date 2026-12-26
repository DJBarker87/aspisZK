import ClockState
namespace V2.Refine
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
noncomputable section
open scoped Classical

variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

variable {ks : List Bytes} {j : Script ks.reverse.length} {seen : List Coord}
    {c : ℕ} {d : Digest} {log : List (Fin ks.reverse.length)} {H : Bytes → Block}


def Visible (p : Coord) := p ≠ (.copy,5) ∧ p ≠ (.copy,6)

theorem clock_advance {x : Bytes} {y : Digest} {n : ℕ}
    (old : Progress e (history H ks) j seen c d log)
    (good : ∀ p ∈ seen, Visible p)
    (hit : (history H ks).lookup x = some y) (free : NoSlot x)
    (parsed : parse x = .ask .copy n x d 0) (aux : n = 5 ∨ n = 6) :
    ∃ l, Progress e (history H ks) j seen c y l ∧ l.length = log.length + 1 := by
  obtain ⟨a,prod,inp,out⟩ := original_producer (e := e) hit free
  have ke : key (history H ks) a = .ask .copy n x d 0 := by rw [key,inp,parsed]
  refine ⟨a::log,⟨.push a old.steps prod ?_ le_rfl ?_,by simp [out],?_⟩,rfl⟩
  · rw [ke,old.head]
    rcases aux with rfl|rfl <;> rfl
  · intro i k hk lab
    simp only [ke,label,decide_eq_true_eq] at lab
    rw [← lab.1,← lab.2] at hk
    change n < 1 at hk
    omega
  · intro p hp
    obtain ⟨le,v,found,eq⟩ := old.known p hp
    have ne : ¬(p.1 = .copy ∧ p.2 = n ∧ x = input (history H ks) a) := by
      intro h
      have same : p = (.copy,n) := Prod.ext h.1 h.2.1
      rcases aux with rfl|rfl
      · exact (good p hp).1 same
      · exact (good p hp).2 same
    exact ⟨le,v,by rw [findSlot,ke]; exact (ite_eq_right ne).trans found,eq⟩

theorem clock_scan (old : Progress e (history H ks) j seen c d log)
    (good : ∀ p ∈ seen, Visible p) {n : ℕ} {y : Digest}
    (hit : scanBlocks (history H ks) n d = some y) :
    ∃ l, Progress e (history H ks) j seen c y l ∧ l.length = log.length + n := by
  induction n generalizing d log with
  | zero =>
    exact ⟨log,Option.some.inj hit ▸ old,rfl⟩
  | succ n ih =>
    simp only [scanBlocks,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,v,hv,next⟩ := hit
    obtain ⟨free,parsed⟩ := parse_advance d [] (by decide)
    obtain ⟨u,st,sz⟩ := clock_advance old good hv free parsed (.inr rfl)
    obtain ⟨z,fin,len⟩ := ih st next
    exact ⟨z,fin,by omega⟩

def extra (r : ℕ) := if r = 34 then 8 else if r = 27 then 2 else 1

theorem clock_squeeze (old : Progress e (history H ks) j seen c d log)
    (good : ∀ p ∈ seen, Visible p) {r : ℕ} {s : Stops} {y : Digest}
    (hit : squeezeRow (history H ks) s r d = some y) :
    ∃ l, Progress e (history H ks) j seen c y l ∧ l.length ≤ log.length + extra r := by
  by_cases q : r = 34
  · simp only [squeezeRow,q,↓reduceIte] at hit
    obtain ⟨l,fin,len⟩ := clock_scan old good hit
    exact ⟨l,fin,by rw [extra,ite_eq_left q]; omega⟩
  by_cases o : r = 27
  · rw [squeezeRow,ite_eq_right q,ite_eq_left o] at hit
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,v,hv,seed⟩ := hit
    obtain ⟨free,parsed⟩ := parse_advance d (List.ofFn fun i => (s.outside i).val.toUInt8) (by simp)
    obtain ⟨u,st,sz⟩ := clock_advance old good hv free parsed (.inr rfl)
    obtain ⟨l,fin,len⟩ := clock_advance st good seed (parse_reseed v).1 (parse_reseed v).2 (.inl rfl)
    exact ⟨l,fin,by rw [extra,ite_eq_right q,ite_eq_left o]; omega⟩
  simp only [squeezeRow,q,o,↓reduceIte,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,h⟩ := hit
  obtain ⟨free,parsed⟩ := parse_advance d [] (by decide)
  obtain ⟨l,fin,len⟩ := clock_advance old good h free parsed (.inr rfl)
  exact ⟨l,fin,by rw [extra,ite_eq_right q,ite_eq_right o,len]⟩

#print axioms clock_advance
#print axioms clock_scan
#print axioms clock_squeeze
end
end V2.Refine
