import FGProver.Funs
import Priv3.HelperRows

noncomputable section
namespace V2Model.Faerie
open Aeneas Aeneas.Std FGProver V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open V2.Helper3 V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open FGProver.aspis_core.field FGProver.aspis_core.field.quintic
open FGProver.aspis_statement.pool_v1.f5w24_copy
open scoped Classical V2.Sound.Concrete
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option autoImplicit false

abbrev Column := Array Quintic 1024#usize
abbrev State := Array (alloc.vec.Vec M31) 24#usize
abbrev Powers := Array Quintic 24#usize

def limb (x : Quintic) (i : ℕ) : M := (x.val[i]?.getD 0#u32).val

def decode (x : Quintic) : F :=
  let t := AdjoinRoot.root V2.Sound.quintic
  let j := algebraMap M F
  j (limb x 0) + j (limb x 1) * t + j (limb x 2) * t^2 +
    j (limb x 3) * t^3 + j (limb x 4) * t^4

def canonical (x : Quintic) : Prop := ∀ u ∈ x.val, u.val < 2147483647

def variant (s : Statement) :=
  if s.transfer then Variant24.PrivateTransfer else Variant24.Withdrawal

def atRow (v : Column) (r : Fin 1024) :=
  v.val[r.val]'(by rw [v.property]; exact r.isLt)

structure Inputs (s : Statement) (t : IOP.Witness M) where
  trace : V2.ZK3.V M 8246 → State
  cells : ∀ x (c : Fin 24), let v := (trace x).val[c.val]'(by rw [(trace x).property]; exact c.isLt)
    ∃ h : v.val.length = 1024, ∀ r : Fin 1024,
      let m := v.val[r.val]'(by rw [h]; exact r.isLt)
      m.val < 2147483647 ∧ algebraMap M F (m.val : M) =
        Payment.cell (Payment.base (realTrace t x 0)) r.val c.val
  index : U64
  indexEq : s.appendIndex = index.val
  encode : F → Quintic
  canon : ∀ z, canonical (encode z)
  decodes : ∀ z, decode (encode z) = z

private def partialRow (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    (idx : ℕ) (r : ℕ) : F :=
  (∑ i : Link3, if i.val < idx ∧ (Payment.Edge.src (Payment.Pin3.edge i)).r = r then
      rustSkipTerm s a z i Payment.Edge.src else 0) -
  (∑ i : Link3, if i.val < idx ∧ (Payment.Edge.dst (Payment.Pin3.edge i)).r = r then
      rustSkipTerm s a z i Payment.Edge.dst else 0)

private theorem partialRow_zero (s : Payment.Statement) (a : Payment.BaseTrace)
    (z : F × F) (r : ℕ) :
    partialRow s a z 0 r = 0 := by
  unfold partialRow; simp

private theorem partialRow_139 (s : Payment.Statement) (a : Payment.BaseTrace)
    (z : F × F) (r : ℕ) :
    partialRow s a z 139 r = rustHelperRow s a z r := by
  unfold partialRow rustHelperRow
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp [i.isLt]

private theorem partialRow_step (s : Payment.Statement) (a : Payment.BaseTrace)
    (z : F × F) (i0 : Link3) (r : ℕ) :
    partialRow s a z (i0.val + 1) r =
      partialRow s a z i0.val r +
      (if (Payment.Edge.src (Payment.Pin3.edge i0)).r = r then
          rustSkipTerm s a z i0 Payment.Edge.src else 0) -
      (if (Payment.Edge.dst (Payment.Pin3.edge i0)).r = r then
          rustSkipTerm s a z i0 Payment.Edge.dst else 0) := by
  have step_sum (f : Payment.Edge → Payment.Endpoint) :
      (∑ i : Link3, if i.val < i0.val + 1 ∧ (f (Payment.Pin3.edge i)).r = r then
          rustSkipTerm s a z i f else 0) =
      (∑ i : Link3, if i.val < i0.val ∧ (f (Payment.Pin3.edge i)).r = r then
          rustSkipTerm s a z i f else 0) +
      (if (f (Payment.Pin3.edge i0)).r = r then rustSkipTerm s a z i0 f else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hlt0 : ¬ (i0.val < i0.val) := lt_irrefl _
    have hlt1 : i0.val < i0.val + 1 := Nat.lt_succ_self _
    simp only [hlt0, false_and, ↓reduceIte, zero_add, hlt1, true_and]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i.val ≠ i0.val := fun hv => (Finset.mem_erase.mp hi).1 (Fin.ext hv)
    have hiff : i.val < i0.val + 1 ↔ i.val < i0.val := by omega
    simp only [hiff]
  unfold partialRow
  rw [step_sum Payment.Edge.src, step_sum Payment.Edge.dst]
  ring

private theorem all_copy_edges_constrained :
    Payment.Pin3.edges.all (fun e =>
      (decide (e.src.r < 1023) &&
        (List.range e.src.width).all fun k =>
          decide (e.src.start + k < 27 ∧
            e.src.start + k < 27 - V2.ZK3.Concrete.width (e.src.r / 16) (e.src.r % 16))) &&
      (decide (e.dst.r < 1023) &&
        (List.range e.dst.width).all fun k =>
          decide (e.dst.start + k < 27 ∧
            e.dst.start + k < 27 - V2.ZK3.Concrete.width (e.dst.r / 16) (e.dst.r % 16)))) = true := by
  decide

theorem independent (s : Statement) (t : IOP.Witness M) (x : V2.ZK3.V M 8246)
    (z : F × F) (r : ℕ) :
    rustHelperRow s (Payment.base (realTrace t x 0)) z r =
    rustHelperRow s (Payment.base (realTrace t 0 0)) z r := by
    have hterm_indep : ∀ (i : Link3) (side : Payment.Edge → Payment.Endpoint)
        (hs : side = Payment.Edge.src ∨ side = Payment.Edge.dst),
        rustSkipTerm s (Payment.base (realTrace t x 0)) z i side =
        rustSkipTerm s (Payment.base (realTrace t 0 0)) z i side := by
      intro i side hs
      unfold rustSkipTerm
      have hpat : Payment.Pin3.pattern (Payment.base (realTrace t x 0)) i (side (Payment.Pin3.edge i)) =
          Payment.Pin3.pattern (Payment.base (realTrace t 0 0)) i (side (Payment.Pin3.edge i)) := by
        have hm := List.all_eq_true.mp all_copy_edges_constrained (Payment.Pin3.edge i) (List.getElem_mem _)
        have hside : (decide ((side (Payment.Pin3.edge i)).r < 1023) &&
            (List.range (side (Payment.Pin3.edge i)).width).all fun k =>
              decide ((side (Payment.Pin3.edge i)).start + k < 27 ∧
                (side (Payment.Pin3.edge i)).start + k <
                  27 - V2.ZK3.Concrete.width ((side (Payment.Pin3.edge i)).r / 16)
                    ((side (Payment.Pin3.edge i)).r % 16))) = true := by
          rcases hs with rfl | rfl
          · exact (Bool.and_eq_true_iff.mp hm).1
          · exact (Bool.and_eq_true_iff.mp hm).2
        obtain ⟨hr, hk⟩ := Bool.and_eq_true_iff.mp hside
        unfold Payment.Pin3.pattern
        apply congrArg (_ + Polynomial.X * ·)
        apply Finset.sum_congr rfl
        intro k hkm
        have hmk := of_decide_eq_true (List.all_eq_true.mp hk k (List.mem_range.mpr (Finset.mem_range.mp hkm)))
        rw [V2.ZK3.P15.realTrace_cell_eq t x 0 0 _ _ (of_decide_eq_true hr) hmk.1 hmk.2]
      rw [hpat]
    unfold rustHelperRow
    exact congrArg₂ (· - ·)
      (Finset.sum_congr rfl fun i _ => by rw [hterm_indep i Payment.Edge.src (.inl rfl)])
      (Finset.sum_congr rfl fun i _ => by rw [hterm_indep i Payment.Edge.dst (.inr rfl)])

variable {s : Statement} {t : IOP.Witness M} (a : Inputs s t)

def call (x : V2.ZK3.V M 8246) (z : F × F) :=
  build_copy_helper_f5w24 (a.trace x) a.index (variant s) (a.encode z.1) (a.encode z.2)

def zeros : Column := Array.repeat 1024#usize Quintic.ZERO

def increment (s : Statement) (b : BaseTrace) (z : F × F) (i : Link3) (r : ℕ) (u : F) :=
  u + (if (Payment.Pin3.edge i).src.r = r then rustSkipTerm s b z i Edge.src else 0)
    - (if (Payment.Pin3.edge i).dst.r = r then rustSkipTerm s b z i Edge.dst else 0)

/-- Local implementation obligations for initialisation and one array update.
The step concerns an arbitrary canonical accumulator. -/
structure LocalSteps : Prop where
  setup : ∀ l, ∃ p d,
    build_copy_helper_f5w24_loop0 (a.encode l) (Array.repeat 24#usize Quintic.ZERO)
      (a.encode l) 0#usize = Result.ok p ∧
    recipient_salt_offsets_24 (a.encode l) = Result.ok d
  step : ∀ x (z : F × F) p d,
    build_copy_helper_f5w24_loop0 (a.encode z.1) (Array.repeat 24#usize Quintic.ZERO)
      (a.encode z.1) 0#usize = Result.ok p →
    recipient_salt_offsets_24 (a.encode z.1) = Result.ok d →
    ∀ (u : Column) (j : Usize) (hj : j.val < 139),
      (∀ r, canonical (atRow u r)) →
      ∃ v k, build_copy_helper_f5w24_loop1.body (a.trace x) a.index (variant s)
        (a.encode z.2) p d.1 d.2 u j = Result.ok (ControlFlow.cont (v,k)) ∧
        k.val = j.val + 1 ∧ ∀ r, canonical (atRow v r) ∧ decode (atRow v r) =
          increment s (Payment.base (realTrace t x 0)) z ⟨j.val,hj⟩ r.val (decode (atRow u r))

private theorem start (r : Fin 1024) :
    canonical (atRow zeros r) ∧ decode (atRow zeros r) = 0 := by
  have e : atRow zeros r = Quintic.ZERO := by
    simp only [atRow, zeros, Array.repeat_val, List.getElem_replicate]
  rw [e]
  constructor
  · unfold canonical Quintic.ZERO
    decide
  · have h (i : ℕ) (hi : i < 5) : limb Quintic.ZERO i = 0 := by
      unfold Quintic.ZERO
      interval_cases i <;> rfl
    simp only [decode,h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), map_zero, zero_mul, add_zero]

theorem helperRows (law : LocalSteps a) (x : V2.ZK3.V M 8246) (z : F × F) :
    ∃ v, call a x z = Result.ok v ∧ ∀ r, decode (atRow v r) =
      rustHelperRow s (Payment.base (realTrace t 0 0)) z r.val := by
  obtain ⟨p,⟨lo,hi⟩,hp,hd⟩ := law.setup z.1
  let b := Payment.base (realTrace t x 0)
  have iter (u : Column) (j : Usize) (hj : j.val ≤ 139)
      (hu : ∀ r, canonical (atRow u r) ∧ decode (atRow u r) = partialRow s b z j.val r.val) :
      ∃ v, build_copy_helper_f5w24_loop1 (a.trace x) a.index (variant s) (a.encode z.2)
          p lo hi u j = Result.ok v ∧
        ∀ r, decode (atRow v r) = rustHelperRow s (Payment.base (realTrace t 0 0)) z r.val := by
    generalize he : 139 - j.val = n
    induction n generalizing u j with
    | zero =>
      have h : j.val = 139 := by omega
      refine ⟨u, ?_, fun r => ?_⟩
      · have halt : build_copy_helper_f5w24_loop1.body (a.trace x) a.index (variant s)
            (a.encode z.2) p lo hi u j = Result.ok (ControlFlow.done u) := by
          have hj' : j = 139#usize := UScalar.eq_of_val_eq h
          subst j
          unfold build_copy_helper_f5w24_loop1.body
          rw [ite_eq_right (by unfold COPY_LINKS_24_COUNT; decide)]
        unfold build_copy_helper_f5w24_loop1
        rw [loop]
        dsimp only
        rw [halt, bind_ok]
      · rw [(hu r).2, h, partialRow_139]
        exact independent s t x z r.val
    | succ n ih =>
      have lt : j.val < 139 := by omega
      obtain ⟨v,k,e,hk,hv⟩ := law.step x z p (lo,hi) hp hd u j lt (fun r => (hu r).1)
      have next (r) : canonical (atRow v r) ∧ decode (atRow v r) = partialRow s b z k.val r.val := by
        refine ⟨(hv r).1, ?_⟩
        rw [(hv r).2, hk, (hu r).2]
        exact (partialRow_step s b z ⟨j.val,lt⟩ r.val).symm
      unfold build_copy_helper_f5w24_loop1
      rw [loop]
      dsimp only
      rw [e, bind_ok]
      exact ih v k (by omega) next (by omega)
  have init (r) : canonical (atRow zeros r) ∧ decode (atRow zeros r) = partialRow s b z 0 r.val :=
    ⟨(start r).1, (start r).2.trans (partialRow_zero s b z _).symm⟩
  unfold call build_copy_helper_f5w24
  dsimp only
  rw [hp, bind_ok, hd, bind_ok]
  exact iter zeros 0#usize (by decide) init

#print axioms independent
#print axioms helperRows
end V2Model.Faerie
