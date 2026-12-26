import P7.Indices

noncomputable section
namespace V2.Sound.RO.Exchange.Strict
open IOP
open scoped Classical V2.Sound.Concrete

variable {Q : ℕ} {u : User} {e : Fin orderF ≃ F} {t : Exchange.Trace}
variable {l : Log Bytes (Raw (v2 e))} (v : Lift e u Q t l)

def bytesAt (t : Exchange.Trace) (r : Digest) (bs : List Bool) (zero : Bytes) :=
  if h : ∃ x, Checked t r bs x then h.choose else zero

local notation "L" => logAt (fun _ j => parse (keyAt u v.offers j)) v.calls

theorem logged (n : ℕ) (hn : n ≤ Q) (x : Bytes) {d : Digest}
    (a : (x,d) ∈ prefixLog u v.offers n hn) : ∃ y, (parse x,y) ∈ L n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [prefix_step] at a
    rw [logAt,dif_pos (show n < Q from hn),next]
    rcases List.mem_cons.mp a with eq|m
    · have ex := congrArg Prod.fst eq
      change x = keyAt u v.offers ⟨n,hn⟩ at ex
      rw [ex]
      split
      · assumption
      · exact ⟨_,List.mem_cons_self⟩
    · obtain ⟨y,hy⟩ := ih (by omega) m
      exact ⟨y,by split <;> simp [hy]⟩

theorem backwards (n : ℕ) (hn : n ≤ Q) {k : Key Bytes} {y : Answer (Raw (v2 e))}
    (a : (k,y) ∈ L n) :
    parse (serial k) = k ∧ (36 ≤ (serial k).length → (serial k,y.1) ∈ prefixLog u v.offers n hn) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [logAt,dif_pos (show n < Q from hn),next] at a
    rw [prefix_step]
    have old (mem : (k,y) ∈ L n) := ih (by omega) mem
    split at a
    · exact ⟨(old a).1,fun len => List.mem_cons_of_mem _ ((old a).2 len)⟩
    rename_i missing
    rcases List.mem_cons.mp a with eq|m
    · cases eq
      rw [roundtrip]
      refine ⟨rfl,fun len => ?_⟩
      let i : Fin Q := ⟨n,hn⟩
      have empty : (prefixLog u v.offers n (by omega)).lookup (keyAt u v.offers i) = none := by
        cases h : (prefixLog u v.offers n (by omega)).lookup (keyAt u v.offers i) with
        | none => rfl
        | some d =>
          obtain ⟨b,c,hb,_⟩ := List.lookup_eq_some_iff.mp h
          exact (missing (logged v n (by omega) _ (d := d) (by rw [hb]; simp [i]))).elim
      rw [empty,Option.getD_none,plain v i len]
      exact List.mem_cons_self
    · exact ⟨(old m).1,fun len => List.mem_cons_of_mem _ ((old m).2 len)⟩

include v in
theorem fromLog {k : Key Bytes} {y : Answer (Raw (v2 e))} (a : (k,y) ∈ l) :
    parse (serial k) = k ∧ (36 ≤ (serial k).length → (serial k,y.1) ∈ t) := by
  rw [← v.groupedLog] at a
  have h := backwards v Q le_rfl a
  have eq : prefixLog u v.offers Q le_rfl = t := by
    rw [prefixLog,Nat.sub_self]; simp only [Nat.zero_add]; exact v.byteLog
  rwa [eq] at h

include v in
theorem checked {r bs x} (a : Opens l r bs x) : Checked t r bs x := by
  induction bs generalizing r with
  | nil =>
    obtain ⟨y,hy⟩ := a
    obtain ⟨eq,mem⟩ := fromLog v hy
    have leafOK : leaf x := by
      change parse x = .leaf x at eq
      unfold parse at eq
      split_ifs at eq; first | contradiction | assumption
    exact ⟨leafOK,mem (leafParsed _ leafOK).2⟩
  | cons b bs ih =>
    obtain ⟨c,d,y,hy,op⟩ := a
    exact ⟨c,d,(fromLog v hy).2 (by simp [serial,branch,octets]),ih op⟩

include v in
theorem sameValue (ok : Clean (fun _ _ _ => False) l) {i : Test}
    {r : Root Bytes (Raw (v2 e))} (a : r.absorbed l i) (bs : List Bool) (zero : Bytes) :
    r.value bs zero = bytesAt t r.digest bs zero := by
  unfold bytesAt
  split
  · exact Root.correct ok r a (path v (Classical.choose_spec _)) zero
  · rename_i missing
    unfold Root.value read
    split
    · rename_i hit
      obtain ⟨x,hx⟩ := hit
      obtain ⟨newer,he⟩ := a
      have extend (b : List Bool) (d : Digest) (h : Opens r.pre d b x) : Opens l d b x := by
        induction b generalizing d with
        | nil =>
          obtain ⟨y,hy⟩ := h
          exact ⟨y,by rw [he]; simp [hy]⟩
        | cons j js ih =>
          obtain ⟨c,f,y,hy,op⟩ := h
          exact ⟨c,f,y,by rw [he]; simp [hy],ih _ op⟩
      exact (missing ⟨_,checked v (extend _ _ hx)⟩).elim
    · rfl

#print axioms logged
#print axioms backwards
#print axioms fromLog
#print axioms checked
#print axioms sameValue
end V2.Sound.RO.Exchange.Strict
