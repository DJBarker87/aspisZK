import P7.Completion
import P7.Reader

noncomputable section
namespace V2.Sound.RO.Exchange.Strict
open IOP
open scoped Classical V2.Sound.Concrete

variable {Q : ℕ} (u : User) (e : Fin orderF ≃ F) (D : Geometry M F G)
local notation "m" => Record.excluded
local notation "S" => Game D m
local notation "X" => Raw (v2 e)
variable (packing : Packing (v2 e) (Game D Record.excluded))
  (layout : Layout M F G Bytes) (order : Scan)
  (parseMessages : (Test → ℕ → Bytes) → Option (Messages M F G))
  (aux : Auxiliary D (Raw (v2 e)))
local notation "sample" => grouped (v2 e) S packing
local notation "reader" => readPrefix D layout sample Payload.decode aux
variable (p : Payment.Public) (t : Exchange.Trace) (c : Claim D Q)
local notation "s" => p.toStatement
local notation "b" => c.script

def allLeaves : Leaves Bytes where
  first i := bytesAt t (b .copy 0).root (layout.path i) layout.zero
  second i := bytesAt t (b .theta 0).root (layout.path i) layout.zero
  folded i := bytesAt t (b .fold₁ 0).root (layout.foldedPath i) layout.zero

def opened := ∀ j : Fin 21, let i := index D m c.w j
  Checked t (b .copy 0).root (layout.path i) (c.leaves.first i) ∧
  Checked t (b .theta 0).root (layout.path i) (c.leaves.second i) ∧
  Checked t (b .fold₁ 0).root (layout.foldedPath i.1) (c.leaves.folded i.1)

def submittedBytes :=
  Payment.validate p = some s ∧ Read e D packing t c ∧
  parseMessages (fun i j => input t (b i j).pos) = some c.messages

def failed (Q : ℕ) (z : Exchange.Trace) :=
  ∃ a : Claim D Q, submittedBytes e D packing parseMessages p z a ∧ opened D layout z a ∧
    Accept D (Payment.completeAir s D) m (fill layout a.messages a.leaves) a.w ∧
    ¬ ∃ x, extract D m (fill layout a.messages (allLeaves D layout z a)) a.w order
      Payment.perm (Payment.relation s D) = some x ∧ Valid (Payment.relation s D) x

def registered (Q : ℕ) (l : Log Bytes X) (a : Submission D Bytes X) :=
  ∃ z, ∃ v : Lift e u Q z l, ∃ r : Claim D Q, submittedBytes e D packing parseMessages p z r ∧
    submission D r v s = a

variable {e t u} {l : Log Bytes (Raw (v2 e))} (v : Lift e u Q t l)
local notation "a" => submission D c v s

theorem paths (h : Read e D packing t c) (op : opened D layout t c) :
    Paths D m c.w layout (a).roots c.leaves l := by
  refine ⟨(present v (h.single .copy (by decide) (by decide)).1).2.1,
    (present v (h.single .theta (by decide) (by decide)).1).2.1,
    (present v (h.single .fold₁ (by decide) (by decide)).1).2.1,?_⟩
  intro j
  obtain ⟨ha,hb,hc⟩ := op j
  exact ⟨path v ha,path v hb,path v hc⟩

theorem completeBytes (ok : Clean (fun _ _ _ => False) l)
    (hp : Paths D m c.w layout (a).roots c.leaves l) :
    complete layout (a).roots = allLeaves D layout t c := by
  unfold complete allLeaves
  congr 1
  · exact funext fun _ => sameValue v ok hp.first _ _
  · exact funext fun _ => sameValue v ok hp.second _ _
  · exact funext fun _ => sameValue v ok hp.folded _ _

include v in
theorem transfer (ok : Clean (fun _ _ _ => False) l)
    (h : failed e D packing layout order parseMessages p Q t) :
    win D layout order (parsed D sample reader layout
      (registered u e D packing parseMessages p Q)) l := by
  obtain ⟨x,hs,op,acc,hx⟩ := h
  have hw := wiring D packing x v s hs.2.1
  have hp := paths D packing layout p x v hs.2.1 op
  refine ⟨submission D x v s,⟨⟨t,v,x,hs,rfl⟩,calls D x v,decodeWire D layout sample
    Payload.decode aux _ _ _ hw⟩,hp,acc,?_⟩
  rw [completeBytes D layout p x v ok hp]
  exact hx

variable (u : User) (e : Fin orderF ≃ F)
theorem paymentBound (pack : Packing (v2 e) (Game D Record.excluded))
    (rest : Auxiliary D (Raw (v2 e))) (C : Codes D) (bch : BCH25_Theorem_4_6 G) (Q : ℕ)
    (registration : ∀ (z : Exchange.Trace) (log : Log Bytes (Raw (v2 e))) (w : Lift e u Q z log)
      (r : Claim D Q) (data : PathData (Raw (v2 e))),
      let g := grouped (v2 e) S pack
      let rd := readPrefix D layout g Payload.decode rest
      let f := submission D r w s
      submittedBytes e D pack parseMessages p z r →
      Paths D m f.w layout f.roots f.leaves log → Clean (fun _ _ _ => False) log →
      Decoded D g rd data log (completed D layout f) f.w →
      ∃ bits perm, Tables D f.A m (completed D layout f) f.w (combine D rd data) bits perm) :
    prob (event fun y => failed e D pack layout order parseMessages p Q (byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧ factor - 1 < 1/(2:ℚ)^95 ∧ factor * readLimit < R := by
  refine Exchange.payment D layout e u order pack Payload.decode rest C bch Q
    (registered u e D pack parseMessages p Q) _ ?_ ?_
  · rintro log f data ⟨z,w,r,hs,rfl⟩ hp ok g rd dec
    exact ⟨Payment.layout s D (Payment.completeAir s D),registration z log w r data hs hp ok dec⟩
  · intro z log w ok h
    exact transfer D pack layout order parseMessages rest p w ok h

#print axioms paths
#print axioms completeBytes
#print axioms transfer
#print axioms paymentBound
end V2.Sound.RO.Exchange.Strict
