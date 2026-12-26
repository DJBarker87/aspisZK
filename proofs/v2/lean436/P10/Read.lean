import P10.Draws
import P10.Path
import P9.Binding

noncomputable section
namespace V2.Sound.RO.Exchange.Strict.Run
open IOP Sequential
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
variable {Q : ℕ} (e : Fin orderF ≃ F) (D : Geometry M F G)
  (packing : Packing (v2 e) (Game D Record.excluded)) (layout : Layout M F G Bytes)
  (t : Exchange.Trace) (a : Attempt D Q)
local notation "b" => a.script

theorem finalWords (x claims pub : Bytes) (stops : Stops) (z : Digest)
    (ok : parseProof t b x claims stops pub = some z) :
    Payload.parseFinal ((input t (b .queries 0).pos).drop 38) =
      some (Sequential.claim D layout t a).messages.final := by
  obtain ⟨pre,post,h⟩ := List.append_of_mem (show 34 ∈ rows by decide)
  obtain ⟨_,_,all⟩ := allFrames t b x claims stops pub z ok
  obtain ⟨d,f,_,_,_,hf,hi,_⟩ := all pre 34 post h
  have shape34 : shape 34 = some ([],2560) := rfl
  unfold frameBytes at hf
  simp only [shape34,if_neg (by decide : (34:ℕ) ≠ 33),Option.bind_eq_bind,Option.bind_some] at hf
  split at hf
  · rename_i cond
    obtain rfl := Option.some.inj hf
    have val : wordsOK (Sequential.pieces x claims 34 2560) 2560 := by
      exact cond.2.2 (by decide)
    have body : bodies t b .queries 0 = Sequential.pieces x claims 34 2560 :=
      boundBody t b x claims stops pub z ok 34 [] 2560 (by decide) shape34 (by decide)
    have eq : (input t (b .queries 0).pos).drop 38 = Sequential.pieces x claims 34 2560 := by
      change input t (b .queries 0).pos = _ at hi
      rw [hi]
      exact bodyRead 34 [] 2560 d _ (by decide) shape34
    have canon : Payload.canonical (Sequential.pieces x claims 34 2560) := by
      refine ⟨val.1,?_⟩
      intro i j k
      have off : Payload.offset i j k = 4*(10*i.val+5*j.val+k.val) := by
        unfold Payload.offset; omega
      rw [off]
      exact val.2 _ (by omega)
    change _ = some (Payload.decode (bodies t b .queries 0))
    rw [eq,body,Payload.parseFinal,if_pos canon]
  contradiction

structure Execution : Prop where
  producers : ∃ l, Ledger e t b l
  groups : ∀ i, i ≠ .masked → i ≠ .finalRounds →
    readStream e t (b i 0).pos i ((packing i).symm (a.w i))
  semanticWords : ∀ j : Fin 10, ∃ u, probe e t (b .masked j.val).pos .masked j (0 : Fin 1) = some u ∧
    reduce e u = (a.w .masked : Fin 10 → F) j
  finalWords : ∀ j : Fin 6, ∃ u, probe e t (b .finalRounds j.val).pos .finalRounds j (0 : Fin 1) = some u ∧
    reduce e u = (a.w .finalRounds : Fin 6 → F) j

theorem read (r : RoundOrder e D packing) (exec : Execution e D packing t a)
    (x claims pub : Bytes) (stops : Stops) (z : Digest)
    (ok : parseProof t b x claims stops pub = some z) :
    Read e D packing t (Sequential.claim D layout t a) ∧ ordered t b := by
  obtain ⟨l,log⟩ := exec.producers
  refine ⟨⟨?_,?_,?_,?_,precedesZero log _ _ (by decide),precedesZero log _ _ (by decide),
    ⟨precedesZero log _ _ (by decide),precedesZero log _ _ (by decide)⟩,
    finalWords D layout t a x claims pub stops z ok⟩,inOrder log⟩
  · intro i hi hj
    exact ⟨frame log i 0 (by cases i <;> decide),whole e D packing _ _ _ _ (exec.groups i hi hj)⟩
  · intro j
    obtain ⟨u,hu,hv⟩ := exec.semanticWords j
    refine ⟨frame log .masked j.val j.isLt,?_⟩
    have d := semantic e D packing t _ r j u hu
    rw [hv] at d
    exact d
  · intro j
    obtain ⟨u,hu,hv⟩ := exec.finalWords j
    refine ⟨frame log .finalRounds j.val j.isLt,?_⟩
    have d := finalRound e D packing t _ r j u hu
    rw [hv] at d
    exact d
  · intro i hi
    rcases hi with rfl|rfl|rfl|rfl <;>
      exact ⟨precedesZero log _ _ (by decide),precedesZero log _ _ (by decide)⟩

#print axioms finalWords
#print axioms read
end V2.Sound.RO.Exchange.Strict.Run
