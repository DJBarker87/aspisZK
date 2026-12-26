import Priv.P8.SeedLaw

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation
open PMF Sound.RO Sound.RO.Exchange
open scoped Classical

def treeIndex (t : Tree) := order (t.1,⟨7+t.2.val,by omega⟩)

theorem treeIndexInj : Function.Injective treeIndex := by
  intro t u h
  have a := order.injective h
  refine Prod.ext (congrArg (fun x : Slot => x.1) a) (Fin.ext ?_)
  exact Nat.add_left_cancel (congrArg (fun v : Slot => v.2.val) a)

variable {a : ℕ} (h : History Bytes radix a) (p : Public) (d : Digest)

theorem treeRequest (x : Tape) (t : Tree) :
    (program p d).input (treeIndex t) x =
    some (seed (values p d x) (x (order (t.1,6))) t) := by
  simp only [program,treeIndex,Equiv.symm_apply_apply]
  obtain ⟨t,j⟩ := t
  fin_cases j <;> rfl

theorem treeLaw {V : Type} (k : (Tree → Digest) → PMF V) :
    Close (experiment (fun w : Tape => k (salts (derive p h w).1)))
      ((uniformOfFintype (Tree → Digest)).bind k) ((56+80*((a:ℝ)+1))/radix) := by
  have e : experiment (fun x : Tape => k (salts x)) = (uniformOfFintype (Tree → Digest)).bind k := by
    rw [experiment,Lazy.split (partition treeIndex treeIndexInj)]
    apply congrArg (PMF.bind _)
    funext u
    let f := partition treeIndex treeIndexInj
    have eq (r) : salts (f.symm (u,r)) = u := congrArg Prod.fst (f.apply_symm_apply (u,r))
    simp only [f] at eq
    simp only [eq,PMF.bind_const]
  rw [← e]
  exact cached h p (fun t => k (salts t))

abbrev Outputs := Tree × (Leaf ⊕ Vertex)
def label (x : Tape) (y : Outputs → Digest) (i : Label) : Digest :=
  match i.2 with
  | .inl _ => salts x i.1
  | .inr j => y (i.1,j)

theorem saltInput (x : Tape) (y : Outputs → Digest) (payload : Payload) (t : Tree) (i : Leaf) :
    key (label x y) payload (t,.inl i) = octets (x (treeIndex t)) ++ le32 i := rfl

theorem differentDomain (x : Tape) (i : Slot) (k : Bytes) (e : request p d x i = some k)
    (y : Label → Digest) (b : Payload) (j : Site) : key y b j ≠ k := by
  have n := lengths p d x i k e
  have nz : ∀ j : Fin 10, size j ≠ 36 ∧ size j ≠ 66 ∧ size j ≠ 194 ∧ size j ≠ 546 := by decide
  obtain ⟨h1,h2,h3,h4⟩ := nz i.2
  intro eq
  have len := congrArg List.length eq
  obtain ⟨t,j|j|j⟩ := j <;>
    simp only [key,octets,le32,branch,List.length_append,List.length_ofFn,
      List.length_cons,List.length_nil] at len
  · omega
  · unfold width at len; split at len <;> omega
  · omega

def inputs (x : Tape) (y : Outputs → Digest) (b : Payload) : Slot ⊕ Site → Option Bytes :=
  Sum.elim (request p d x) (some ∘ key (label x y) b)

theorem jointSeparation (x : Tape) (y : Outputs → Digest) (b : Payload)
    (inj : Function.Injective x) (labels : Function.Injective (label x y)) :
    Function.Injective (inputs p d x y b) := by
  have good (j : Fin 2) : Function.Injective (atAttempt x j) :=
    fun u v eq => congrArg (fun x : Slot => x.1) (order.injective (inj eq))
  have privateSlot (i : Slot) (e : request p d x i = none) : i = (0,0) := by
    obtain ⟨i,j⟩ := i
    fin_cases j <;> simp only [request] at e <;> try contradiction
    split at e <;> try contradiction
    rename_i eq
    exact Prod.ext eq rfl
  rintro (i|i) (j|j) eq <;> simp only [inputs,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
    Sum.inl.injEq,Sum.inr.injEq,Option.some.injEq] at eq ⊢
  · cases a : request p d x j with
    | some k => exact uniqueRequest p d x good i j k (eq.trans a) a
    | none => exact (privateSlot i (eq.trans a)).trans (privateSlot j a).symm
  · exact False.elim (differentDomain p d x i _ eq _ _ j rfl)
  · exact False.elim (differentDomain p d x j _ eq.symm _ _ i rfl)
  · exact separate _ _ labels eq

#print axioms treeRequest
#print axioms treeLaw
#print axioms saltInput
#print axioms jointSeparation
end V2.ZK.Hybrid.Lazy.Forest.Derivation
