import P6.Payload

open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.Sound.RO.Exchange

variable {Q : ℕ} (u : User) (w : Words Q)

def takeWords (n : ℕ) (h : n ≤ Q) : Words n := fun i => w ⟨i.val,i.isLt.trans_le h⟩

def prefixLog (n : ℕ) (h : n ≤ Q) :=
  byteRun (fun k => u (Q-n+k)) n [] (takeWords w n h)

theorem lastRead (n : ℕ) (v : Words (n+1)) (l : Trace) :
    let old := byteRun (fun k => u (1+k)) n l (fun i => v i.castSucc)
    let k := u 0 old
    byteRun u (n+1) l v = (k,(old.lookup k).getD (v (Fin.last n)))::old := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    simp only [byteRun.eq_2 (n := n+1)]
    rw [ih]
    simp only [byteRun.eq_2 (n := n),Nat.add_comm 1]
    rfl

def keyAt (i : Fin Q) := request u i (past i w)

theorem prefix_step (n : ℕ) (h : n < Q) :
    let l := prefixLog u w n h.le
    let k := keyAt u w ⟨n,h⟩
    prefixLog u w (n+1) h = (k,(l.lookup k).getD (w ⟨n,h⟩))::l := by
  unfold prefixLog keyAt request history
  rw [lastRead]
  simp only [Nat.add_zero,show Q-(n+1) = Q-n-1 by omega]
  have e : (fun k => u (Q-n-1+(1+k))) = (fun k => u (Q-n+k)) :=
    funext fun k => congrArg u (by omega)
  rw [e]
  rfl

def Initial (i : Fin Q) := ∀ j, j < i → keyAt u w j ≠ keyAt u w i

theorem observed (n : ℕ) (h : n ≤ Q) (x : Bytes) (y : Digest)
    (hit : (x,y) ∈ prefixLog u w n h) :
    ∃ i : Fin Q, i.val < n ∧ Initial u w i ∧ keyAt u w i = x ∧ w i = y := by
  have occursAt (m : ℕ) (hm : m ≤ Q) (j : Fin Q) (lt : j.val < m) :
      ∃ z, (keyAt u w j,z) ∈ prefixLog u w m hm := by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [prefix_step u w m hm]
      by_cases e : j.val = m
      · rw [show j = ⟨m,hm⟩ from Fin.ext e]
        exact ⟨_,List.mem_cons_self⟩
      obtain ⟨z,hz⟩ := ih (by omega) (by omega)
      exact ⟨z,List.mem_cons_of_mem _ hz⟩
  induction n generalizing x y with
  | zero => exact False.elim (List.not_mem_nil hit)
  | succ n ih =>
    rw [prefix_step u w n h] at hit
    let i : Fin Q := ⟨n,h⟩
    let l := prefixLog u w n (Nat.le_of_succ_le h)
    have old {z} (hz : (x,z) ∈ l) (eq : z = y) :
        ∃ j : Fin Q, j.val < n+1 ∧ Initial u w j ∧ keyAt u w j = x ∧ w j = y := by
      obtain ⟨j,lt,init,k,v⟩ := ih _ _ _ hz
      exact ⟨j,by omega,init,k,v.trans eq⟩
    rcases List.mem_cons.mp hit with eq|mem
    · have k : keyAt u w i = x := (congrArg Prod.fst eq).symm
      have v : (l.lookup (keyAt u w i)).getD (w i) = y := (congrArg Prod.snd eq).symm
      rw [k] at v
      cases e : l.lookup x with
      | some z =>
        rw [e] at v
        obtain ⟨l₁,l₂,eq,_⟩ := List.lookup_eq_some_iff.mp e
        exact old (by rw [eq]; simp : (x,z) ∈ l) v
      | none =>
        rw [e] at v
        refine ⟨i,Nat.lt_succ_self _,?_,k,v⟩
        intro j lt same
        obtain ⟨z,hz⟩ := occursAt n (by omega) j lt
        rw [same,k] at hz
        simpa using List.lookup_eq_none_iff.mp e _ hz
    · exact old mem rfl

#print axioms lastRead
#print axioms prefix_step
#print axioms observed
end V2.Sound.RO.Exchange
