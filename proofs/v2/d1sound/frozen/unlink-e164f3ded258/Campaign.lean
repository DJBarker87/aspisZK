import fgred.Slots
import unlink.Distance

noncomputable section
namespace V2Model.FG.Unlink
open V2.Sound Chain Chain.Stage Capacity
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {n : ℕ} {O : Type}

/-- The reader includes public computation by the wallet. Its output can
include the entire public history and every decrypted recipient message. -/
structure Reader (n : ℕ) (O : Type) where
  play : View n → Oracle → O
  log : O → List (Row W)
  recorded : ∀ v π e, e ∈ log (play v π) → agrees π e
  stable : ∀ v π ρ, (∀ e ∈ log (play v π), agrees ρ e) → play v ρ = play v π

/-- Either a public salt (e.g. a deposit or a received note), or the
private change of an earlier payment. -/
abbrev Source (n : ℕ) := (Head × Tail) ⊕ Fin n

structure Routing (n : ℕ) where
  ownerAt : Fin n ↪ Fin n
  source : Fin n → Source n
  past : ∀ i j, source i = .inr j → j.val < i.val
  amount : Fin n → M

structure Plan (c : Reader n O) where
  suffix : Fin n → Head
  route : View n → O → Routing n
  base : View n → O → Fin n → W
  asset : View n → O → Fin n → M
  before : ∀ v w π i, (∀ j, order j < order (i,mid) → v j = w j) →
    let a := route v (c.play v π)
    let b := route w (c.play w π)
    a.ownerAt i = b.ownerAt i ∧ a.source i = b.source i
  output : ∀ v w π i, (∀ j, order j < order (i,commit) → v j = w j) →
    let a := c.play v π
    let b := c.play w π
    base v a i = base w b i ∧ asset v a i = asset w b i ∧
      (route v a).amount i = (route w b).amount i

def input (v : View n) (h : Tape n) : Source n → Head × Tail
  | .inl s => s
  | .inr j => ((v (j,change)).2.2.1,h (.inr (j,change)))

variable {c : Reader n O} (a : Plan c)

def call (v : View n) (o : O) (h : Tape n) : Index n → W
  | (i,owner) => (keys h i,tag 0x41530001 10,a.suffix i,0,0)
  | (i,mid) =>
    let r := a.route v o
    (keys h (r.ownerAt i),tag 0x41530002 20,a.suffix (r.ownerAt i),
      (input v h (r.source i)).1,0)
  | (i,serial) => ((v (i,mid)).1 + (input v h ((a.route v o).source i)).2,
      h (.inr (i,mid)),(v (i,mid)).2)
  | (i,change) => (addTag (v (i,serial)).1 (domain false),h (.inr (i,serial)),(v (i,serial)).2)
  | (i,recipient) => (addTag (v (i,serial)).1 (domain true),h (.inr (i,serial)),(v (i,serial)).2)
  | (i,commit) =>
    let b := a.base v o i
    (b.1 + h (.inr (i,change)),b.2.1,absorb b ((a.route v o).amount i) (a.asset v o i))

theorem chronological (π : Oracle) (v w : View n) (h g : Tape n) (j : Index n)
    (e : keys h = keys g) (old : ∀ k, order k < order j → answer v h k = answer w g k) :
    call a v (c.play v π) h j = call a w (c.play w π) g j := by
  have prev (k) (l : order k < order j) := Prod.mk.inj
    ((read v h k).symm.trans ((congrArg (recover k) (old k l)).trans (read w g k)))
  have earlier (i : Fin n) (b : order (i,mid) ≤ order j) :
      input v h ((a.route v (c.play v π)).source i) =
        input w g ((a.route w (c.play w π)).source i) := by
    rw [← (a.before v w π i (fun k l => (prev k (l.trans_le b)).2)).2]
    cases eq : (a.route v (c.play v π)).source i with
    | inl => rfl
    | inr k =>
      have lt := (a.route v (c.play v π)).past i k eq
      obtain ⟨x,y⟩ := prev (k,change) (by simp only [order] at b ⊢; omega)
      rw [input,input,x,y]
  rcases j with ⟨i,s⟩
  cases s with
  | owner => simp only [call,e]
  | mid =>
    have k := (a.before v w π i (fun k l => (prev k l).2)).1
    simp only [call,k,e,earlier i le_rfl]
  | serial =>
    obtain ⟨x,y⟩ := prev (i,mid) (by simp [order])
    rw [call,call,earlier i (by simp [order]),x,y]
  | change | recipient =>
    obtain ⟨x,y⟩ := prev (i,serial) (by simp [order])
    rw [call,call,x,y]
  | commit =>
    obtain ⟨x,_⟩ := prev (i,change) (by simp [order])
    obtain ⟨b,d,r⟩ := a.output v w π i (fun k l => (prev k l).2)
    simp only [call,b,d,r,x]

def campaign : Game W (Index n) (Slot n) Tail (View n) (Key n) O where
  play := c.play
  log := c.log
  keys := keys
  x := call a
  y := answer
  win _ _ _ := False
  rank := order
  recorded := c.recorded
  stable := c.stable
  causal := chronological a
  decode := decode

theorem changeInput {π : Oracle} {v : View n} {h : Tape n}
    (run : real (campaign a) π v h) (i j : Fin n)
    (e : (a.route v (c.play v π)).source i = .inr j) :
    input v h ((a.route v (c.play v π)).source i) =
      pair (squeeze (ideal π) false (lanes (answer v h (j,serial)))) ∧
    received v j = pair (squeeze (ideal π) true (lanes (answer v h (j,serial)))) := by
  have row (k : Chain.Stage) : π (call a v (c.play v π) h (j,k)) = answer v h (j,k) := run (j,k)
  rw [e,squeezeSlots,squeezeSlots]
  constructor
  · change _ = pair (packed (lanes (π (call a v (c.play v π) h (j,change)))))
    rw [row,packedSlots]
    rfl
  · change _ = pair (packed (lanes (π (call a v (c.play v π) h (j,recipient)))))
    rw [row,packedSlots]
    rfl

#print axioms chronological
#print axioms changeInput
end V2Model.FG.Unlink
