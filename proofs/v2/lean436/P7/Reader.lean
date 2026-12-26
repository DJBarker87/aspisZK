import P7.Indices
import P7.Air

noncomputable section
namespace V2.Sound.RO.Exchange.Strict
open IOP
open scoped Classical V2.Sound.Concrete

variable {Q : ℕ} {u : User} (e : Fin orderF ≃ F) (D : Geometry M F G)
local notation "m" => Record.excluded
local notation "S" => Game D m
local notation "X" => Raw (v2 e)
variable (packing : Packing (v2 e) (Game D Record.excluded))
local notation "sample" => grouped (v2 e) S packing

/-- Only successful squeezes constrain a completion. Unread words remain
free, including the unused suffix after an early scan success. -/
def agrees (t : Exchange.Trace) (pos : Fin Q) (i : Test) (x : X) (d : Pad e) :=
  ∀ k : Fin (v2 e i).count, ∀ j : Fin (width i), ∀ b y,
    squeeze e t b (pos,⟨i,k,j⟩) = some y → y = bundle e (x,d) ⟨i,k,j⟩

def draw (t : Exchange.Trace) (pos : Fin Q) (i : Test) (P : (S i).coins → Prop) :=
  ∀ x d, agrees e t pos i x d → ∃ w, sample i x = some w ∧ P w

structure Claim (D : Geometry M F G) (Q : ℕ) where
  script : Script Q
  w : Coins D Record.excluded
  messages : Messages M F G
  leaves : Leaves Bytes

variable (t : Exchange.Trace) (c : Claim D Q)
local notation "b" => c.script

def precedes (i j : Test) := select t j (b i 0).path = some (b j 0).pos

structure Read : Prop where
  single : ∀ i, i ≠ .masked → i ≠ .finalRounds →
    framedAt e t (b i 0) i 0 ∧ draw e D packing t (b i 0).pos i (· = c.w i)
  sem : ∀ j : Fin 10, framedAt e t (b .masked j.val) .masked j.val ∧
    draw e D packing t (b .masked j.val).pos .masked
      (fun y : Fin 10 → F => y j = (c.w .masked : Fin 10 → F) j)
  last : ∀ j : Fin 6, framedAt e t (b .finalRounds j.val) .finalRounds j.val ∧
    draw e D packing t (b .finalRounds j.val).pos .finalRounds
      (fun y : Fin 6 → F => y j = (c.w .finalRounds : Fin 6 → F) j)
  trees : ∀ i, i = .ood ∨ i = .affineBatch ∨ i = .fold₀ ∨ i = .queries →
    precedes D t c i .copy ∧ precedes D t c i .theta
  fold : precedes D t c .queries .fold₁
  batch : precedes D t c .fold₀ .affineBatch
  draws : precedes D t c .queries .affineBatch ∧ precedes D t c .queries .fold₀
  payload : Payload.parseFinal ((input t (b .queries 0).pos).drop 38) = some c.messages.final

variable {e t} {l : Log Bytes (Raw (v2 e))} (v : Lift e u Q t l)

theorem drawn (i : Test) (pos : Fin Q) {P : (S i).coins → Prop}
    (h : draw e D packing t pos i P) :
    ∃ w, sample i (v.calls pos).2 = some w ∧ P w :=
  h _ (v.noise pos) fun _ _ _ _ a => noFallback v a

def submission (s : Payment.Statement) : Submission D Bytes X where
  A := Payment.completeAir s D
  air := Payment.relation s D
  perm := Payment.perm
  w := c.w
  roots := ⟨tree v (b .copy 0),tree v (b .theta 0),tree v (b .fold₁ 0)⟩
  leaves := c.leaves
  messages := c.messages

def calls : PathData X := fun i j => call v (b i j)

theorem wiring (s : Payment.Statement) (h : Read e D packing t c) :
    Wire D sample Payload.decode l (submission D c v s) (calls D c v) := by
  have prev (i j : Test) (hj : j ≠ .masked) (hf : j ≠ .finalRounds)
      (p : precedes D t c i j) : previousDraw (calls D c v) i j :=
    earlier v (a := b i 0) (h.single j hj hf).1 p
  refine ⟨?_,?_,?_,?_,earlier v (a := b .queries 0)
    (h.single .fold₁ (by decide) (by decide)).1 h.fold,⟨rfl,rfl⟩,
    prev _ _ (by decide) (by decide) h.batch,
    ⟨prev _ _ (by decide) (by decide) h.draws.1,prev _ _ (by decide) (by decide) h.draws.2,
      prev _ _ (by decide) (by decide) h.fold⟩,Payload.coeffs h.payload⟩
  · intro i hm hf
    obtain ⟨fr,d⟩ := h.single i hm hf
    obtain ⟨w,a,rfl⟩ := drawn D packing v _ _ d
    exact ⟨present v fr,a⟩
  · intro j
    exact ⟨present v (h.sem j).1,drawn D packing v _ _ (h.sem j).2⟩
  · intro j
    exact ⟨present v (h.last j).1,drawn D packing v _ _ (h.last j).2⟩
  · intro i hi
    exact ⟨earlier v (a := b i 0) (h.single .copy (by decide) (by decide)).1 (h.trees i hi).1,
      earlier v (a := b i 0) (h.single .theta (by decide) (by decide)).1 (h.trees i hi).2⟩

#print axioms drawn
#print axioms wiring
end V2.Sound.RO.Exchange.Strict
