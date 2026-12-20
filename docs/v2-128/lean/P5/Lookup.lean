import P4.Merkle

namespace V2.Sound.RO
variable {P X : Type}

/-- The second component counts digest comparisons. -/
def seek (d : Digest) : Log P X → Option (Key P) × ℕ
  | [] => (none,0)
  | (k,a)::l => if a.1 = d then (some k,1)
    else let t := seek d l
         (t.1,t.2+1)

theorem comparisons (d : Digest) (l : Log P X) : (seek d l).2 ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    cases e
    rw [seek,List.length_cons]
    split <;> dsimp only <;> omega

theorem seek_spec {bad : Fault P X} {l : Log P X} (ok : Clean bad l)
    (d : Digest) (k : Key P) :
    (seek d l).1 = some k ↔ ∃ x, (k,d,x) ∈ l := by
  induction l with
  | nil => simp [seek]
  | cons e l ih =>
    obtain ⟨k',y,z⟩ := e
    rw [seek]
    split
    · rename_i eq
      change y = d at eq
      subst y
      constructor
      · intro he
        cases Option.some.inj he
        exact ⟨z,List.mem_cons_self⟩
      · rintro ⟨x,h⟩
        exact congrArg some (binding ok List.mem_cons_self h rfl)
    · rename_i ne
      change y ≠ d at ne
      change (seek d l).1 = some k ↔ _
      rw [ih ok.1]
      simp [Ne.symm ne]

def descend (l : Log P X) (d : Digest) : List Bool → Option P × ℕ
  | [] => let r := seek d l
          (match r.1 with | some (.leaf v) => some v | _ => none,r.2)
  | b::bs =>
    let r := seek d l
    match r.1 with
    | some (.parent u w) =>
      let t := descend l (if b then w else u) bs
      (t.1,r.2+t.2)
    | _ => (none,r.2)

theorem cost (l : Log P X) (d : Digest) (bs : List Bool) :
    (descend l d bs).2 ≤ (bs.length+1)*l.length := by
  induction bs generalizing d with
  | nil => simpa [descend] using comparisons d l
  | cons b bs ih =>
    rw [descend,List.length_cons,Nat.add_mul _ 1,one_mul,add_comm]
    dsimp only
    split
    · exact Nat.add_le_add (comparisons d l) (ih _)
    · exact (comparisons d l).trans (Nat.le_add_right _ _)

theorem equivalent {bad : Fault P X} {l : Log P X} (ok : Clean bad l)
    (d : Digest) (bs : List Bool) (v : P) :
    (descend l d bs).1 = some v ↔ Opens l d bs v := by
  induction bs generalizing d with
  | nil =>
    rw [Opens,← seek_spec ok,descend]
    cases (seek d l).1 with
    | none => simp
    | some k => cases k <;> simp
  | cons b bs ih =>
    rw [descend,Opens]
    dsimp only
    constructor
    · split
      · rename_i u w he
        intro h
        obtain ⟨x,hx⟩ := (seek_spec ok _ _).mp he
        exact ⟨u,w,x,hx,(ih _).mp h⟩
      · intro h; contradiction
    · rintro ⟨u,w,x,hx,op⟩
      rw [(seek_spec ok d (.parent u w)).mpr ⟨x,hx⟩]
      exact (ih _).mpr op

theorem lookup {bad : Fault P X} {l : Log P X} (ok : Clean bad l)
    (d : Digest) (bs : List Bool) (zero : P) :
    (descend l d bs).1.getD zero = read l d bs zero := by
  unfold read
  split
  · rename_i h
    rw [(equivalent ok _ _ _).mpr h.choose_spec]
    rfl
  · rename_i h
    cases e : (descend l d bs).1 with
    | none => rfl
    | some v => exact (h ⟨v,(equivalent ok _ _ _).mp e⟩).elim

#print axioms comparisons
#print axioms seek_spec
#print axioms cost
#print axioms equivalent
#print axioms lookup
end V2.Sound.RO
