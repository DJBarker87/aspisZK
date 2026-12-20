import Priv.P8.Derivation

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation
open PMF Sound.RO Sound.RO.Exchange
open scoped Classical

variable (p : Public) (d : Digest)

def size (j : Fin 10) : ℕ :=
  match j.val with
  | 0 => 56
  | 1 => 2106
  | 2 => 2109
  | 3 => 2105
  | 4 => 2152
  | 5 => 280
  | 6 => 138
  | _ => 142

def positionInKey (j : Fin 10) : ℕ :=
  match j.val with
  | 0 => retry.length
  | 1 => nonce.length
  | 2 => entropy.length
  | 3 => secret.length
  | 4 => pre.length + 2038 + 33
  | 5 => bindDomain.length + 32 + 33
  | 6 => domain.length + 32
  | _ => leafDomain.length + 65

def source (i : Slot) : Fin 80 :=
  if i.2 = 0 then 0 else order (i.1, if i.2.val < 4 then 0 else 1)

theorem lengths (x : Tape) (i : Slot) (k : Bytes) (h : request p d x i = some k) :
    k.length = size i.2 := by
  obtain ⟨i,j⟩ := i
  fin_cases j <;> simp only [request] at h
  all_goals
    try split at h
  all_goals
    first | contradiction | (
      obtain rfl := Option.some.inj h
      simp only [fixture,context,master,seed,octets,le32,List.length_append,List.length_ofFn,
        List.length_cons,List.length_nil]
      rfl)

theorem recoverNonce (a : Inputs) (i : Fin 8) (b c : Bytes) :
    digest (b ++ (context a i ++ c)) (b.length+33) = a.nonce i := by
  let t := b ++ ([1] ++ octets a.statement)
  rw [← show t.length = b.length+33 by simp [t,octets]]
  convert recover t (List.ofFn a.fingerprints ++ c) (a.nonce i) using 2
  simp only [context,t,List.append_assoc]

theorem protects (x : Tape) (i : Slot) (k : Bytes) (h : request p d x i = some k) :
    digest k (positionInKey i.2) = x (source i) := by
  obtain ⟨i,j⟩ := i
  fin_cases j <;> simp only [request] at h
  · split at h
    · contradiction
    obtain rfl := Option.some.inj h
    exact recover _ _ _
  all_goals obtain rfl := Option.some.inj h
  · exact recover _ _ _
  · exact recover _ _ _
  · exact recover _ _ _
  · let b := pre ++ List.ofFn p.bytes ++ [2]
    have e : b.length = pre.length+2038 := by simp only [b,List.length_append,List.length_ofFn,List.length_cons,List.length_nil]
    have t := recoverNonce (values p d x) i b []
    rw [List.append_nil,e] at t
    exact t
  · let b := bindDomain ++ octets (x (order (i,4)))
    have e : b.length = bindDomain.length+32 := by simp [b,octets]
    have t := recoverNonce (values p d x) i b descriptor
    rw [e] at t
    exact t
  · exact nonceMaster _ _
  all_goals exact nonceTree _ _ _

theorem sameKind (x : Tape) (i j : Slot) (k : Bytes)
    (h : request p d x i = some k) (g : request p d x j = some k) : i.2 = j.2 := by
  have sz := (lengths p d x i k h).symm.trans (lengths p d x j k g)
  have keys : ∀ a b : Fin 10, size a = size b → a = b ∨ (7 ≤ a.val ∧ 7 ≤ b.val) := by decide
  rcases keys _ _ sz with e | ⟨ha,hb⟩
  · exact e
  have last (u : Slot) (hu : 7 ≤ u.2.val) (q : request p d x u = some k) :
      k.getLast? = some (tag (tree u)) := by
    obtain ⟨r,s⟩ := u
    change 7 ≤ s.val at hu
    fin_cases s <;> first | contradiction | (simp [request,seed] at q; rw [← q]; simp)
  have tags := Option.some.inj ((last i ha h).symm.trans (last j hb g))
  have inj : ∀ a b : Fin 10, 7 ≤ a.val → 7 ≤ b.val →
      tag (tree (0,a)) = tag (tree (0,b)) → a = b := by decide
  exact inj _ _ ha hb tags

#print axioms lengths
#print axioms protects
#print axioms sameKind
end V2.ZK.Hybrid.Lazy.Forest.Derivation
