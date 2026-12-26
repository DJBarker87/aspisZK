import ByteWord

namespace V2.WalletWire
open KeysProof.R13.Identity
abbrev Bytes := List Octet

/-- A parser consumes precisely its own encoding and leaves the suffix untouched. -/
structure Codec (A : Type) where
  put : A → Bytes
  get : Bytes → Option (A × Bytes)
  law : ∀ b a r, get b = some (a,r) ↔ b = put a ++ r

namespace Codec
variable {A B : Type}

def parse (c : Codec A) (b : Bytes) : Option A :=
  match c.get b with
  | some (a,[]) => some a
  | _ => none

theorem exactBytes (c : Codec A) (b : Bytes) (a : A) :
    c.parse b = some a ↔ b = c.put a := by
  have h := c.law b a []
  rw [List.append_nil] at h
  rw [← h,parse]
  cases c.get b with
  | none => simp
  | some p => rcases p with ⟨x,_|⟨y,ys⟩⟩ <;> simp

theorem rejects (c : Codec A) (b : Bytes) :
    c.parse b = none ↔ ∀ a, b ≠ c.put a := by
  simp only [← exactBytes, ne_eq]
  cases c.parse b <;> simp

def literal (l : Bytes) : Codec Unit where
  put _ := l
  get b := if b.take l.length = l then some ((),b.drop l.length) else none
  law b _ r := by
    constructor
    · split
      · rename_i h
        intro e
        have eq := congrArg Prod.snd (Option.some.inj e)
        exact (List.take_append_drop l.length b).symm.trans (congrArg₂ List.append h eq)
      · simp
    · rintro rfl
      simp

def byte : Codec Octet where
  put a := [a]
  get | [] => none | x::xs => some (x,xs)
  law b a r := by cases b <;> simp

def pair (c : Codec A) (d : Codec B) : Codec (A × B) where
  put x := c.put x.1 ++ d.put x.2
  get b := do
    let (a,t) ← c.get b
    let (x,r) ← d.get t
    some ((a,x),r)
  law b x r := by
    rcases x with ⟨a,y⟩
    simp only [bind, Option.bind_eq_some_iff, Prod.exists, c.law, d.law, Option.some.injEq,
      Prod.mk.injEq, List.append_assoc]
    constructor
    · rintro ⟨_,_,rfl,_,_,rfl,⟨rfl,rfl⟩,rfl⟩
      rfl
    · rintro rfl
      exact ⟨_,_,rfl,_,_,rfl,⟨rfl,rfl⟩,rfl⟩

def via (c : Codec A) (e : A ≃ B) : Codec B where
  put x := c.put (e.symm x)
  get b := (c.get b).map fun p => (e p.1,p.2)
  law b x r := by
    simp only [Option.map_eq_some_iff, Prod.exists, c.law, Prod.mk.injEq,
      ← Equiv.eq_symm_apply]
    simp

def check (c : Codec A) (P : A → Prop) [DecidablePred P] : Codec {x // P x} where
  put x := c.put x.val
  get b := do
    let (x,r) ← c.get b
    if h : P x then some (⟨x,h⟩,r) else none
  law b x r := by
    constructor
    · intro e
      obtain ⟨⟨y,t⟩,h,h'⟩ := Option.bind_eq_some_iff.mp e
      dsimp only at h'
      split at h'
      · cases Option.some.inj h'
        exact (c.law _ _ _).mp h
      · contradiction
    · intro e
      simp only [(c.law b x.val r).mpr e,bind, Option.bind,dite_eq_left x.property]

def counted (c : Codec A) {T : A → Type} (d : ∀ i, Codec (T i)) : Codec (Σ i, T i) where
  put x := c.put x.1 ++ (d x.1).put x.2
  get b := do
    let (i,t) ← c.get b
    let (x,r) ← (d i).get t
    some (⟨i,x⟩,r)
  law b x r := by
    rw [List.append_assoc]
    constructor
    · intro e
      obtain ⟨⟨i,t⟩,h,h'⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨⟨a,u⟩,ha,he⟩ := Option.bind_eq_some_iff.mp h'
      cases Option.some.inj he
      rw [(c.law _ _ _).mp h, ((d i).law _ _ _).mp ha]
    · rintro rfl
      simp only [(c.law _ x.1 ((d x.1).put x.2 ++ r)).mpr rfl,bind, Option.bind,
        ((d x.1).law _ x.2 r).mpr rfl]

def many (c : Codec A) : (n : Nat) → Codec (Fin n → A)
  | 0 => (literal []).via
      ⟨fun _ => Fin.elim0, fun _ => (), fun _ => rfl, fun _ => funext fun i => Fin.elim0 i⟩
  | n+1 => (c.pair (many c n)).via (Fin.consEquiv fun _ => A)

def fixed (l : Bytes) (c : Codec A) : Codec A :=
  ((literal l).pair c).via (Equiv.punitProd _)

#print axioms exactBytes
#print axioms rejects
end Codec
end V2.WalletWire
