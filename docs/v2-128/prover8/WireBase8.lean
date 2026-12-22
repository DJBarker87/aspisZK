import End7

namespace V2.Prover8.Witness
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Run
open V2.ZK3.Campaign.Seeded.Online
open V2.ZK.Honest.Trial.Domain
open V2.ZK3.Honest.Trial.Lines
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def unpack (n d : ℕ) : Bytes := (List.range n).map fun i => (d >>> (8*i)).toUInt8

theorem octets_eq (b : Bytes) (off : ℕ) :
    octets (digest b off) = List.ofFn (fun i : Fin 32 => b[off+i.val]?.getD 0) := by
  simp [octets,digest]

def scan (l : Log) := (challenges (replies l 0)).1.2

theorem distinct_pick {n k : ℕ} (h : k ≤ n) (s : Finset Line₁) (x : Fin n → Line₁)
    (fresh : ∀ i : Fin n, i.val < k → x i ∉ s)
    (inj : ∀ a b : Fin n, a.val < k → b.val < k → x a = x b → a = b) (j : Fin k) :
    pick n k s x j.rev = x ⟨j.val,by omega⟩ := by
  induction k generalizing n s with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pick,ite_eq_right (fun e => fresh 0 (by simp) e.2)]
      cases j using Fin.cases with
      | zero => rw [Fin.rev_zero,Fin.snoc_last]; rfl
      | succ j =>
        rw [Fin.rev_succ,Fin.snoc_castSucc]
        apply ih (by omega)
        · intro i hi mem
          rcases (@Finset.mem_insert Line₁ (fun a b => Classical.propDecidable (a = b)) _ _ _).mp mem with eq | used
          · have e := inj i.succ 0 (by simp; omega) (by simp) eq
            exact Fin.succ_ne_zero i e
          · exact fresh i.succ (by simp; omega) used
        · intro a b ha hb eq
          exact Fin.succ_injective _ (inj a.succ b.succ (by simp; omega) (by simp; omega) eq)

theorem order (l : Log) (is : Fin 21 → Line₁) (hi : Function.Injective is)
    (head : ∀ j : Fin 21, scan l ⟨j.val,by omega⟩ = is j) : Wire.indices l 0 = is := by
  funext j
  refine Eq.trans (distinct_pick (show 21 ≤ 64 by decide) ∅ (scan l) (by simp) ?_ j) (head j)
  intro a b ha hb e
  have eq := hi (show is ⟨a.val,ha⟩ = is ⟨b.val,hb⟩ by rw [← head,← head]; exact e)
  exact Fin.ext (congrArg (fun i : Fin 21 => i.val) eq)

def fast : ℕ → ℕ → Point
  | 0,_ => (1,0)
  | n+1,e =>
    let a := fast n (e/2)
    if e%2 = 0 then mul a a else mul (mul a a) g

theorem fast_eq (n e : ℕ) (h : e < 2^n) : fast n e = power e := by
  induction n generalizing e with
  | zero =>
    have : e = 0 := by omega
    subst e; rfl
  | succ n ih =>
    rw [pow_succ] at h
    rw [fast]
    rw [ih _ (by omega),← powerAdd]
    split
    · congr 1; omega
    · rw [← power]; congr 1; omega

def point (u : ℕ) : Point := fast 31 (128 + 512 * rev 21 u)

theorem point_eq (u : ℕ) : factored u = point u := by
  rw [tables,direct,point,fast_eq]
  have h : rev 21 u < 2^21 := by
    have aux (n v : ℕ) : rev n v < 2^n := by
      induction n generalizing v with
      | zero => simp [rev]
      | succ n ih =>
        rw [rev,pow_succ]
        have := ih (v/2)
        rcases (show v%2 = 0 ∨ v%2 = 1 by omega) with e|e <;> rw [e] <;> omega
    exact aux _ _
  omega

def hintBytes (i : Line₁) :=
  (List.ofFn fun k : Fin 5 => le32 ((divisor i k)⁻¹).val).flatten

def quickDiv (i : Line₁) (k : Fin 5) : M :=
  let c := point (Exchange.line i).val
  let x := 2*(point (Exchange.line (i.1,0)).val).1^2 - 1
  match k.val with
  | 0 => c.1
  | 1 => c.2
  | 2 => x
  | 3 => 2*(point (Exchange.line (i.1,3)).val).1^2 - 1
  | _ => 2*x^2-1

def quick (i : Line₁) :=
  (List.ofFn fun k : Fin 5 => le32 ((quickDiv i k)⁻¹).val).flatten

theorem hints (i : Line₁) : hintBytes i = quick i := by
  have h : divisor i = quickDiv i := by
    funext k
    unfold divisor node
    simp only [point_eq]
    rfl
  rw [hintBytes,h,quick]

#print axioms order
#print axioms hints
end
end V2.Prover8.Witness
