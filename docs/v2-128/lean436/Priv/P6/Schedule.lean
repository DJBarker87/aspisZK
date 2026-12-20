import Priv.P7.Sites

noncomputable section
namespace V2.ZK.Hybrid.Lazy.PrivateDraws
open PMF Sound.RO
open scoped Classical V2.Sound.Concrete
local notation "M" => Sound.M
variable {F W A R T : Type} [Field F] [Fintype F] {f : ℕ} [NeZero f]
  (e : Fin f ≃ F) (pub : T → Public M F)
  (proj : ∀ i, Projection (pub i)) (priv : ∀ i, Private (pub i)) (encode : List R → T → Decode M F W)
  (error : List R → Bool → PMF W) (failure : List R → PMF W)
  (p : PMF A) (g : A → R ⊕ Option T)

def fromBlocks {X K : Type} [Fintype X] [Nonempty X] (read : X → Option K)
    (n : ℕ) (fail : PMF W) (next : V K n → PMF W) :=
  (uniformOfFintype (Fin n → X)).bind fun t =>
    if h : ∃ y : V K n, List.ofFn (read ∘ t) = List.ofFn (some ∘ y) then next h.choose
    else fail

theorem fromLaw {X K : Type} [Fintype X] [Nonempty X] [Fintype K] [Nonempty K] (read : X → Option K)
    (q : PMF (Option K))
    (eq : ∀ k : Option K → PMF W, q.bind k = (uniformOfFintype X).bind (fun x => k (read x)))
    (n : ℕ) (fail : PMF W) (next : V K n → PMF W) :
    fromBlocks read n fail next = vector q n fail next := by
  rw [vector,stream _ _ eq]
  simp only [List.append_nil,fromBlocks]
  apply congrArg (PMF.bind _)
  funext t
  split
  · apply congrArg next
    rename_i h
    apply funext
    intro i
    apply Option.some.inj
    have e := List.ofFn_injective h.choose_spec
    rw [← show (read ∘ t) i = some (h.choose i) from congrFun e i]
  · rfl

def decodeBlocks {X K : Type} {n : ℕ} (read : X → Option K)
    (t : Fin n → X) (fail : PMF W) (next : V K n → PMF W) :=
  if h : ∃ y : V K n, List.ofFn (read ∘ t) = List.ofFn (some ∘ y) then next h.choose
  else fail

def pairRead (t : Pair) := samplePair (U := radix) e (finTwoArrowEquiv Digest t)

omit [Field F] [Fintype F] in
theorem pairReadLaw (k : Option F → PMF W) :
    (twice e radix).bind k = (uniformOfFintype Pair).bind (fun x => k (pairRead e x)) := by
  rw [pairLaw,split (Equiv.refl (Digest × Digest)),split (finTwoArrowEquiv Digest)]
  simp only [pairRead,Equiv.apply_symm_apply,Equiv.refl_symm,Equiv.refl_apply]

def expanded (fail : PMF W) (k : V M 8250 → V F 3072 → PMF W) :=
  (uniformOfFintype (Forest.Expanders → Digest)).bind fun h =>
    let t := Forest.tapes h
    decodeBlocks baseWord t.1 fail fun _ =>
    decodeBlocks baseWord t.2.1 fail fun x =>
    decodeBlocks (pairRead e) t.2.2 fail (k x)

omit [Field F] [Fintype F] in
theorem expansion (fail : PMF W) (k : V M 8250 → V F 3072 → PMF W) :
    expanded e fail k =
      fromBlocks baseWord 21345 fail fun _ =>
      fromBlocks baseWord 8250 fail fun x =>
      fromBlocks (pairRead e) 3072 fail (k x) := by
  let go := fun (a : Fin 21345 → Pair) (b : Fin 8250 → Pair) (c : Fin 3072 → Pair) => decodeBlocks baseWord a fail fun _ =>
    decodeBlocks baseWord b fail fun x => decodeBlocks (pairRead e) c fail (k x)
  unfold expanded
  rw [Forest.tapesLaw go]
  unfold go decodeBlocks fromBlocks
  apply congrArg (PMF.bind _)
  funext a
  split
  · apply congrArg (PMF.bind _)
    funext b
    split <;> simp only [bind_const]
  · simp only [bind_const]

def hashed : ℕ → List R → PMF W
  | 0,rs => error rs false
  | n+1,rs =>
    let fail := failure rs
    fixture radix fail (fixture radix fail (fixture radix fail (
      expanded e fail fun x y =>
      p.bind fun a => match g a with
      | .inl r => hashed n (rs ++ [r])
      | .inr none => error rs true
      | .inr (some i) => emit pub proj priv encode rs i x y)))

attribute [local irreducible] vector fromBlocks

theorem schedule (n : ℕ) (rs : List R) :
    hashed e pub proj priv encode error failure p g n rs =
      raw e radix pub proj priv encode error failure p g n rs := by
  induction n generalizing rs with
  | zero => rfl
  | succ n ih =>
    simp only [hashed,raw,stage,expansion,fromLaw _ _ wordLaw,fromLaw _ _ (pairReadLaw e),ih]
    rfl

theorem independentBlocks [Fintype A] :
    Close (hashed e pub proj priv encode error failure p g 8 [])
      (retry p g (actual pub priv encode error) 8 [])
      (tail radix + 8*3072*rejected radix f^2) := by
  rw [schedule]
  apply (lawStop e radix pub proj priv encode error failure p g 8 []).mono
  rw [charge,tail,mul_assoc (8 : ℝ) 3072,← mul_add,Nat.cast_ofNat]

#print axioms pairReadLaw
#print axioms expansion
#print axioms fromLaw
#print axioms schedule
#print axioms independentBlocks
end V2.ZK.Hybrid.Lazy.PrivateDraws
