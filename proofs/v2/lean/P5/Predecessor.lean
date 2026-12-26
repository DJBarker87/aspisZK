import P5.Transport

open scoped Classical
noncomputable section
namespace V2.Sound.RO.Exchange

variable {X : Type}

structure Cell (X : Type) where
  pre : Log Bytes X
  key : Key Bytes
  answer : Answer X

def previousState : Key Bytes → Option Digest
  | .ask .copy 0 _ _ _ => none
  | .ask _ _ _ d _ => some d
  | _ => none

def find (d : Digest) : Log Bytes X → Option (Cell X)
  | [] => none
  | (key,a)::l => if a.1 = d then some ⟨l,key,a⟩ else find d l

def ancestors : ℕ → Log Bytes X → Key Bytes → List (Cell X)
  | 0,_,_ => []
  | n+1,l,k =>
    match previousState k >>= (fun d => find d l) with
    | none => []
    | some c => c :: ancestors n c.pre c.key

variable {l pre : Log Bytes X} {k : Key Bytes} {a : Answer X} {bad : Fault Bytes X}

theorem found (ok : Clean bad l) (h : At l pre k a) :
    find a.1 l = some ⟨pre,k,a⟩ := by
  obtain ⟨newer,rfl⟩ := h
  induction newer with
  | nil => simp [find]
  | cons e es ih =>
    obtain ⟨j,b⟩ := e
    have mem : (k,a) ∈ es ++ (k,a)::pre := by simp
    have ne : b.1 ≠ a.1 := fun eq =>
      ok.2.1 (Finset.mem_union_right _ (eq.symm ▸ (recorded mem).1))
    rw [List.cons_append,find,if_neg ne]
    exact ih ok.1

/-- An untrusted transcript can specify all calls against the final
log. Each predecessor necessarily occurs in the earlier table. -/
theorem beforeCall (ok : Clean bad l) (h : At l pre k a)
    {c : Cell X} (hc : At l c.pre c.key c.answer) (ref : c.answer.1 ∈ refs k) :
    At pre c.pre c.key c.answer := by
  obtain ⟨newer,rfl⟩ := h
  induction newer with
  | nil =>
    obtain ⟨xs,hx⟩ := hc
    cases xs with
    | nil =>
      have eq : (k,a) = (c.key,c.answer) := (List.cons.inj hx).1
      have he : a = c.answer := congrArg Prod.snd eq
      exact (ok.2.1 (Finset.mem_union_left _ (he.symm ▸ ref))).elim
    | cons e es => exact ⟨es,(List.cons.inj hx).2⟩
  | cons e es ih =>
    apply ih ok.1
    obtain ⟨xs,hx⟩ := hc
    cases xs with
    | nil =>
      have eq : e = (c.key,c.answer) := (List.cons.inj hx).1
      subst e
      have old : (k,a) ∈ es ++ (k,a)::pre := by simp
      exact (ok.2.1 (Finset.mem_union_right _ ((recorded old).2 ref))).elim
    | cons e es => exact ⟨es,(List.cons.inj hx).2⟩

inductive Linked (log : Log Bytes X) : Key Bytes → List (Cell X) → Prop
  | start {k : Key Bytes} : previousState k = none → Linked log k []
  | step {k : Key Bytes} {c : Cell X} {cs : List (Cell X)} : previousState k = some c.answer.1 → c.answer.1 ∈ refs k →
      At log c.pre c.key c.answer → Linked log c.key cs → Linked log k (c::cs)

theorem parseChain (ok : Clean bad l) (h : At l pre k a)
    {cs : List (Cell X)} (path : Linked l k cs) (n : ℕ) (enough : cs.length < n) :
    ancestors n pre k = cs := by
  induction path generalizing n pre a with
  | start he =>
    cases n with
    | zero => omega
    | succ n => simp [ancestors,he]
  | @step k c cs he hr hc path ih =>
    cases n with
    | zero => omega
    | succ n =>
      have f := found (prior_clean ok h).1 (beforeCall ok h hc hr)
      simp only [ancestors,he,bind,Option.bind_some,f]
      exact congrArg (List.cons c) (ih hc n (by simp at enough; exact enough))

#print axioms found
#print axioms beforeCall
#print axioms parseChain
end V2.Sound.RO.Exchange
