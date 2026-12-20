import GroupOrigin

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

variable {x c pub : Bytes} {s : Stops} {z : Digest} {log : Recorded t e l}

def absorbPos (b : Script Q) (r : ℕ) := (b (stageOf r).1 (stageOf r).2).pos

theorem as_input (ord : OrderedStates t Q) (a : Fin Q) :
    entry t a = some (input t a,output t a) := by
  unfold input output
  cases eq : entry t a with
  | none =>
    have h := congrArg List.length (List.head?_eq_none_iff.mp eq)
    rw [List.length_drop,ord.size,List.length_nil] at h
    omega
  | some v => rfl

theorem at_row (ord : OrderedStates t Q) (log : Recorded t e l) {r : ℕ}
    {d u : Digest} (hr : r ≤ 55)
    (ok : step t (script log) x c s d r = some u) :
    let a := absorbPos (script log) r
    Fresh t a (input t a) (output t a) ∧ framed (input t a) r ∧
      Exchange.row (input t a) = r ∧ digest (input t a) 0 = d ∧
      squeezeRow t s r (output t a) = some u := by
  intro a
  obtain ⟨f,v,fr,read,hit,tail⟩ := absorbedBefore _ _ _ _ _ ok
  change input t a = _ at read
  obtain ⟨shape,rowEq⟩ := frame_shape hr fr d
  have fresh : Fresh t a (octets d ++ f) v := by
    obtain ⟨i,fi⟩ := ord.first hit
    have same : input t i = octets d ++ f := by rw [input,fi.1]; rfl
    have orig : (beforeRead t a).lookup (input t a) = none := by
      cases hv : findSlot t (stageOf r).1 (stageOf r).2 l with
      | none =>
        have deflt : a = (script log .copy 0).pos := by
          unfold a absorbPos script
          rw [hv]
          generalize_proofs h
          generalize findSlot t .copy 0 l = z at h ⊢
          cases z <;> rfl
        rw [deflt]
        exact (Run.frame (ledger log) .copy 0 (by decide)).1.2.1
      | some v =>
       have mem := (found _ _ _ hv).2
       obtain ⟨pre,eq⟩ := mem
       have replayed := (ledger log).run
       rw [eq] at replayed
       have original := (prefixReplay _ _ pre _ replayed).1
       unfold a absorbPos script
       rw [hv]
       exact original.2.1
    rcases lt_trichotomy i a with lt|eq|gt
    · exact False.elim (earlier_mem ord.size lt (same.trans read.symm) orig)
    · exact eq ▸ fi
    exact False.elim (earlier_mem ord.size gt read fi.2)
  have out := (Prod.mk.inj (Option.some.inj ((as_input ord a).symm.trans fresh.1))).2
  rw [read,out]
  exact ⟨fresh,shape,rowEq,digest_head _ _,tail⟩

theorem group_rows (ord : OrderedStates t Q) (log : Recorded t e l)
    (ok : parseProof t (script log) x c s pub = some z)
    {u n : ℕ} (hu : u = 0 ∨ u = 5) (hn : u+n ≤ if u = 0 then 3 else 14) :
    let a := absorbPos (script log) (u+n)
    let pos := if u = 0 then (script log .copy 0).pos else (script log .equality 0).pos
    Group t pos a u n (input t a) (output t a) := by
  simp only [parseProof,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,g,_,h,init,hit,run⟩ := ok
  have valid : pub.length = 2037 ∧ format x := by by_contra bad; simp [guard,bad] at g
  have read : input t (script log .copy 0).pos = header ++ pub ++ slice x 16 32 := by
    by_contra bad
    simp only [guard,bad,↓reduceIte] at h
    contradiction
  let act := step t (script log) x c s
  have getStep (r : ℕ) (hr : r ≤ 14) : ∃ d v, (List.range r).foldlM act init = some d ∧
      act d r = some v := by
    have split : rows = List.range r ++ r :: (List.range' (r+1) (27-r) ++
        (List.range' 30 6 ++ List.range' 49 7)) := by
      rw [rows,List.range_eq_range',List.range_eq_range',List.append_assoc,
        show 28 = r+(27-r+1) by omega,← List.range'_append,zero_add,one_mul,List.range'_succ,
        List.append_assoc,List.cons_append]
    rw [split] at run
    obtain ⟨d,v,he,hv,_⟩ := cutAt _ _ _ _ _ _ _ _ _ _ run
    exact ⟨d,v,he,hv⟩
  induction n with
  | zero =>
    obtain ⟨d,v,pre,hv⟩ := getStep u (by omega)
    obtain ⟨fresh,fr,_,prev,_⟩ := at_row ord log (r := u) (by omega) hv
    rcases hu with rfl|rfl
    · change some init = some d at pre
      obtain rfl := Option.some.inj pre
      obtain ⟨f,_,_,inp,_⟩ := absorbedBefore _ _ _ _ _ hv
      change input t (absorbPos (script log) 0) = _ at inp
      rw [inp] at fresh fr
      dsimp only
      rw [inp]
      exact group_copy ord log valid.1 (by simp [slice,valid.2.1]) read hit fresh fr
    · refine ⟨fresh,fr,le_rfl,?_⟩
      intro b _
      rw [back,ite_eq_right (not_not.mpr fr),ite_eq_right (by decide : ¬ (5:ℕ) = 0)]
      rfl
  | succ n ih =>
    have lt : u+n < 14 := by split at hn <;> omega
    obtain ⟨d,v,hp,hv⟩ := getStep (u+n) lt.le
    obtain ⟨d',w,hp',hw⟩ := getStep (u+n+1) lt
    rw [List.range_succ,List.foldlM_append,hp] at hp'
    simp only [List.foldlM_cons,List.foldlM_nil,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,hv] at hp'
    obtain rfl := Option.some.inj hp'
    obtain ⟨_,_,_,_,sq⟩ := at_row ord log (r := u+n) (by omega) hv
    obtain ⟨fresh,fr,_,prev,_⟩ := at_row ord log (r := u+n+1) (by omega) hw
    simp only [squeezeRow,show u+n ≠ 34 by omega,show u+n ≠ 27 by omega,↓reduceIte,
      Option.bind_eq_bind,Option.bind_eq_some_iff] at sq
    obtain ⟨_,_,adv⟩ := sq
    exact group_next ord (ih (by omega)) (by rw [← Nat.add_assoc,prev]; exact adv) fresh fr

#print axioms group_rows
#print axioms as_input
#print axioms at_row
end
end V2.Refine.OnlineProof
