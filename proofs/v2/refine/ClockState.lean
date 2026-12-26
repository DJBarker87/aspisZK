import FrameProducer
namespace V2.Refine
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
noncomputable section
open scoped Classical

variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

abbrev Coord := Test × ℕ

def mark (p : Coord) := tick p.1 p.2

def Located (t : Trace) (l : List (Fin Q)) (j : Script Q) (p : Coord) :=
  ∃ a, findSlot t p.1 p.2 l = some a ∧ input t a.pos = input t (j p.1 p.2).pos

structure Progress (e : Fin orderF ≃ F) (t : Trace) (j : Script Q)
    (seen : List Coord) (c : ℕ) (d : Digest) (l : List (Fin Q)) : Prop where
  steps : Steps e t c l
  head : l.head?.map (output t) = some d
  known : ∀ p ∈ seen, mark p ≤ c ∧ Located t l j p

variable {ks : List Bytes} {j : Script ks.reverse.length} {seen : List Coord}
    {c : ℕ} {d : Digest} {log : List (Fin ks.reverse.length)} {H : Bytes → Block}

theorem Progress.push {p : Coord} {x : Bytes} {y root : Digest}
    (old : Progress e (history H ks) j seen c d log)
    (later : c < mark p) (prev : p ≠ (.copy,0))
    (read : input (history H ks) (j p.1 p.2).pos = x)
    (hit : (history H ks).lookup x = some y) (free : NoSlot x)
    (parsed : parse x = .ask p.1 p.2 x d root) :
    ∃ l, Steps e (history H ks) (mark p) l ∧ l.head?.map (output (history H ks)) = some y ∧
      (∀ q ∈ p::seen, mark q ≤ mark p ∧ Located (history H ks) l j q) ∧
      l.length = log.length+1 := by
  obtain ⟨a,prod,inp,out⟩ := original_producer (e := e) hit free
  have keyEq : key (history H ks) a = .ask p.1 p.2 x d root := by rw [key,inp,parsed]
  refine ⟨a::log,.push a old.steps prod ?_ later.le ?_,by simp [out],?_,rfl⟩
  · rw [keyEq,old.head]
    rcases p with ⟨i,k⟩
    cases i <;> cases k <;> first | rfl | contradiction
  · intro i k _ labelEq
    simp only [keyEq,label,decide_eq_true_eq] at labelEq
    rw [← labelEq.1,← labelEq.2]
    exact ⟨later,le_rfl⟩
  · intro q mem
    rcases List.mem_cons.mp mem with rfl|hq
    · exact ⟨le_rfl,⟨a,d,root,log⟩,by rw [findSlot,keyEq,inp]; simp,inp.trans read.symm⟩
    obtain ⟨le,v,found,eq⟩ := old.known q hq
    have ne : ¬(q.1 = p.1 ∧ q.2 = p.2 ∧ x = input (history H ks) a) :=
      fun he => (not_lt_of_ge le) (by rw [Prod.ext he.1 he.2.1]; exact later)
    exact ⟨le.trans later.le,v,by rw [findSlot,keyEq]; exact (ite_eq_right ne).trans found,eq⟩

#print axioms Progress.push
end
end V2.Refine
