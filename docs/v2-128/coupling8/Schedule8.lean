import Calls8
noncomputable section
namespace V2.Coupling.R3.Schedule8
open Sound Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Honest ZK3.Hybrid.Lazy
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire Wire.Joint Forest Forest.Derivation.Extended
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 140000
local instance : NeZero (2*N-1) := ⟨by decide⟩
attribute [local irreducible] realArith time stops operation parentAt Online.answer leafBytes
local notation "e₀" => Cost2.v2EquivF_comp
variable (a : Online.Input) (t : IOP.Witness M) (act : ActiveFn) (w : Coins)
  (u l : Log) (i : Fin 8)
local notation "C" => (Cert.req a t act)

def before (b : Event) := ∀ k, time k < time b → u k = l k
theorem old (b : Event) (h : before u l b) (k : Event) (lt : time k < time b) :
    answer u k = answer l k := by rw [answer,answer,h k lt]

theorem trees (j : Fin 3) (v : Vertex) (h : before u l (treeAt i j v)) :
    treeKey C w u (i,j) v = treeKey C w l (i,j) v := by
  obtain ⟨k,rfl⟩ := vertex.surjective v
  cases k with
  | inr k =>
    rw [Online.parent,Online.parent]
    have lt (x : Vertex) (hx : k.val < x.val) :
        time (treeAt i j x) < time (treeAt i j (vertex (.inr k))) := by
      rw [treeTime,treeTime]
      have eq : (vertex (.inr k)).val = k.val := rfl
      have cap : x.val < 4194303 := x.isLt
      omega
    rw [old u l _ h (.inl ((i,j),left k)) (lt _ (by change k.val < 2*k.val+1; omega)),
      old u l _ h (.inl ((i,j),right k)) (lt _ (by change k.val < 2*k.val+2; omega))]
  | inl k =>
    have leaves : leafBytes (C).arithmetic (w.expansion i) (replies u i) (i,j) k =
        leafBytes (C).arithmetic (w.expansion i) (replies l i) (i,j) k := by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
      · funext b; simp only [leafBytes,ite_true]
      · have e := realArith_second_causal e₀ a t act (w.expansion i)
          (r₁ := replies u i) (r₂ := replies l i)
          (fun q hq => old u l _ h _ (priorRead_t1 i q _ hq))
        funext b
        simp only [leafBytes,Cert.req,show (1 : Fin 3) ≠ 0 by decide,ite_false,ite_true,e]
      · have e := realArith_folded_causal e₀ a t act (w.expansion i)
          (r₁ := replies u i) (r₂ := replies l i)
          (fun q hq => old u l _ h _ (priorRead i q _ (.inr ⟨rfl,hq⟩)))
        funext b
        simp only [leafBytes,Cert.req,show (2 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 1 by decide,ite_false,e]
    simp only [treeKey,Equiv.symm_apply_apply,leaves]

variable (ok : ValidPayment a t act) (m : Fin 245) (h : before u l (readAt i m))
  (onPath : needed e₀ w l i m.val)

include h in
theorem past : TrialHash.agreeTo (replies u i) (replies l i) m.val :=
  fun q hq => old u l _ h _ (priorRead i q _ (.inr ⟨rfl,hq⟩))

include h ok onPath in
theorem bodyEq (r : ℕ) (loc : m.val = locateRow r ∧ r ≤ 55)
    (tag : Bytes) (n : ℕ) (sh : Exchange.shape r = some (tag,n)) :
    Online.body C w u i r n = Online.body C w l i r n := by
  unfold Online.body
  by_cases r4 : r = 4
  · rw [ite_eq_left r4,ite_eq_left r4]
    have mv : m.val = 13 := by rw [loc.1,r4]; decide
    apply congrArg octets
    apply old u l _ h (treeAt i 1 0)
    rw [treeTime,readTime,mv]; simp
  rw [ite_eq_right r4,ite_eq_right r4]
  by_cases r31 : r = 31
  · rw [ite_eq_left r31,ite_eq_left r31]
  rw [ite_eq_right r31,ite_eq_right r31]
  have eq : Online.words C w u i r (if r = 33 then 60 else n/4) =
      Online.words C w l i r (if r = 33 then 60 else n/4) := by
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext k
    exact congrArg (fun z : M => le32 z.val)
      (realArith_body_causal e₀ a t act ok (w.expansion i) sh loc ⟨r4,r31⟩
        (fun j hj _ => past u l i m h j hj) onPath.2.2.1 onPath.2.2.2.1 k.val k.isLt)
  by_cases r33 : r = 33
  · rw [ite_eq_left r33] at eq
    have mv : m.val = 200 := by rw [loc.1,r33]; decide
    have lt : time (treeAt i 2 0) < time (readAt i m) := by
      rw [treeTime,readTime,mv]; simp
    have same : root u i 2 = root l i 2 := old u l _ h (treeAt i 2 0) lt
    rw [ite_eq_left r33,ite_eq_left r33,same,eq]
  · rw [ite_eq_right r33] at eq
    rw [ite_eq_right r33,ite_eq_right r33,eq]

#print axioms trees
#print axioms bodyEq
end V2.Coupling.R3.Schedule8
