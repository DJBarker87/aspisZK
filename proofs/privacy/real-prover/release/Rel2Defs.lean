import Fix32RelRust

/-!
# Rel2Defs — WrapAspis-Free Base Definitions & Unconditional Aeneas.Std Discharges

Provides the slim `RealCompiledPayment`, `schedAvail`, and one-clause `ZeroizingArray32ZeroizeRow`
definitions of `gm-fix35` together with the two unconditional `Aeneas.Std` theorems
(`stdTryFromSliceArrayRow_of_aeneas`, `stdVecIntoIterU16_of_aeneas`), importing ONLY `Fix32RelRust`
so that the exact import closure of the final `Rel2` headlines stays completely free of the retired
`WrapAspis` wrapper package (whereas `Fix35Defs.lean` imported `Fix32RelBrowser` → `WrapAspis`).

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
namespace PTOP.R2L.Rel2

open Classical
open Aeneas Aeneas.Std Result ProverAspis
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open HonestCall HonestCall.Rev2 V1Close
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Own3
open ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.Quick.AllSlots
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Join2 ManySpend.AdaptivePublic
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Repair PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3 PTOP.R2L.Final
open PTOP.R2L.FixKeys PTOP.R2L.FixStore PTOP.R2L.FixQuick PTOP.R2L.FixChain
open PTOP.R2L.Fix31 PTOP.R2L.Fix31Live PTOP.R2L.Fix31Rel PTOP.R2L.Fix32
open PTOP.Satisfier PTOP.Satisfier.Native PTOP.Quick
open AnyPayList PvFinal

/-! ## 1. Real-Effects Compiled Payments (Eliminates `heg`, `htg`, `hg4`, `hmu`, `hnu`) -/

/-- A compiled payment carrying ONLY its genuinely free data fields (zero `Prop` fields).
Its model-side `Compile.SourceEffects` is built with the real model's guards
(`realModelEarlyGuard`, `realModelTraceGuard`, `realModelGuard4`) and wallet coin laws
(`PTOP.Satisfier.walletMu`, `PTOP.Satisfier.walletNu`). -/
structure RealCompiledPayment where
  allocateWeights : OpeningMaterial21 → E5 → Bool
  allocateEvaluation : Vector5 256 → Bool
  data : Nat → AttemptData
  history : AspisRR.History
  store : Store
  payment : I3.Payment32
  compiled : I1.Compilation

/-- Construct `Compile.SourceEffects` with the real model's guards and wallet laws. -/
def RealCompiledPayment.toSourceEffects (r : RealCompiledPayment) : Compile.SourceEffects where
  allocateWeights := r.allocateWeights
  allocateEvaluation := r.allocateEvaluation
  data := r.data
  history := r.history
  earlyGuard := realModelEarlyGuard
  traceGuard := realModelTraceGuard
  guard4 := realModelGuard4
  store := r.store
  mu := PTOP.Satisfier.walletMu
  nu := PTOP.Satisfier.walletNu

/-- Embed a `RealCompiledPayment` as a `CompiledPayment` with the real model's effects. -/
def RealCompiledPayment.toCompiledPayment (r : RealCompiledPayment) : CompiledPayment where
  effects := r.toSourceEffects
  payment := r.payment
  compiled := r.compiled

/-- Project any `CompiledPayment` onto its genuinely free data fields. -/
def RealCompiledPayment.ofCompiledPayment (c : CompiledPayment) : RealCompiledPayment where
  allocateWeights := c.effects.allocateWeights
  allocateEvaluation := c.effects.allocateEvaluation
  data := c.effects.data
  history := c.effects.history
  store := c.effects.store
  payment := c.payment
  compiled := c.compiled

/-- Round-trip completeness: every `CompiledPayment` satisfying the five old effect equalities
is literally recovered by `RealCompiledPayment.toCompiledPayment ∘ ofCompiledPayment`. -/
theorem RealCompiledPayment.toCompiledPayment_ofCompiledPayment (c : CompiledPayment)
    (heg : c.effects.earlyGuard = realModelEarlyGuard)
    (htg : c.effects.traceGuard = realModelTraceGuard)
    (hg4 : c.effects.guard4 = realModelGuard4)
    (hmu : c.effects.mu = PTOP.Satisfier.walletMu)
    (hnu : c.effects.nu = PTOP.Satisfier.walletNu) :
    (RealCompiledPayment.ofCompiledPayment c).toCompiledPayment = c := by
  cases c with
  | mk eff pay comp =>
    cases eff
    dsimp only [RealCompiledPayment.ofCompiledPayment, RealCompiledPayment.toCompiledPayment,
      RealCompiledPayment.toSourceEffects] at heg htg hg4 hmu hnu ⊢
    rw [heg, htg, hg4, hmu, hnu]

/-- List round-trip completeness: every list `U : List CompiledPayment` satisfying the five old
effect equalities equals `(U.map ofCompiledPayment).map toCompiledPayment`. -/
theorem RealCompiledPayment.map_toCompiledPayment_ofCompiledPayment (U : List CompiledPayment)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (hmu : ∀ c ∈ U, c.effects.mu = PTOP.Satisfier.walletMu)
    (hnu : ∀ c ∈ U, c.effects.nu = PTOP.Satisfier.walletNu) :
    (U.map RealCompiledPayment.ofCompiledPayment).map RealCompiledPayment.toCompiledPayment = U := by
  induction U with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons]
    congr 1
    · exact RealCompiledPayment.toCompiledPayment_ofCompiledPayment hd
        (heg hd List.mem_cons_self)
        (htg hd List.mem_cons_self)
        (hg4 hd List.mem_cons_self)
        (hmu hd List.mem_cons_self)
        (hnu hd List.mem_cons_self)
    · exact ih
        (fun c hc => heg c (List.mem_cons_of_mem hd hc))
        (fun c hc => htg c (List.mem_cons_of_mem hd hc))
        (fun c hc => hg4 c (List.mem_cons_of_mem hd hc))
        (fun c hc => hmu c (List.mem_cons_of_mem hd hc))
        (fun c hc => hnu c (List.mem_cons_of_mem hd hc))

theorem realCompiledPayment_heg (U : List RealCompiledPayment) :
    ∀ c ∈ U.map RealCompiledPayment.toCompiledPayment,
      c.effects.earlyGuard = realModelEarlyGuard := by
  intro c hc
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc
  rfl

theorem realCompiledPayment_htg (U : List RealCompiledPayment) :
    ∀ c ∈ U.map RealCompiledPayment.toCompiledPayment,
      c.effects.traceGuard = realModelTraceGuard := by
  intro c hc
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc
  rfl

theorem realCompiledPayment_hg4 (U : List RealCompiledPayment) :
    ∀ c ∈ U.map RealCompiledPayment.toCompiledPayment,
      c.effects.guard4 = realModelGuard4 := by
  intro c hc
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc
  rfl

theorem realCompiledPayment_hmu (U : List RealCompiledPayment) :
    ∀ c ∈ U.map RealCompiledPayment.toCompiledPayment,
      c.effects.mu = PTOP.Satisfier.walletMu := by
  intro c hc
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc
  rfl

theorem realCompiledPayment_hnu (U : List RealCompiledPayment) :
    ∀ c ∈ U.map RealCompiledPayment.toCompiledPayment,
      c.effects.nu = PTOP.Satisfier.walletNu := by
  intro c hc
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc
  rfl

theorem realCompiledPayment_hdistinct (U : List RealCompiledPayment)
    (hdistinct : U.Pairwise (fun a b => anyPub a.toCompiledPayment ≠ anyPub b.toCompiledPayment)) :
    (U.map RealCompiledPayment.toCompiledPayment).Pairwise (fun a b => anyPub a ≠ anyPub b) :=
  List.pairwise_map.mpr hdistinct

theorem realCompiledPayment_weights_total (U : List RealCompiledPayment)
    (weights_total : ∀ r ∈ U, ∀ material key, r.allocateWeights material key = true) :
    ∀ c ∈ U.map RealCompiledPayment.toCompiledPayment,
      ∀ material key, c.effects.allocateWeights material key = true := by
  intro c hc material key
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
  exact weights_total r hr material key

theorem realCompiledPayment_evaluation_total (U : List RealCompiledPayment)
    (evaluation_total : ∀ r ∈ U, ∀ query, r.allocateEvaluation query = true) :
    ∀ c ∈ U.map RealCompiledPayment.toCompiledPayment,
      ∀ query, c.effects.allocateEvaluation query = true := by
  intro c hc query
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
  exact evaluation_total r hr query

theorem realCompiledPayment_returned (U : List RealCompiledPayment)
    (returned : ∀ r ∈ U, I3.CompileReturn32 r.payment r.compiled) :
    ∀ c ∈ U.map RealCompiledPayment.toCompiledPayment,
      I3.CompileReturn32 c.payment c.compiled := by
  intro c hc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
  exact returned r hr

theorem realCompiledPayment_hA (U : List RealCompiledPayment) (A : Nat → Fin 16 → Bool)
    (hA : ∀ r ∈ U, ∀ t, (r.data t).available = A t) :
    ∀ c ∈ U.map RealCompiledPayment.toCompiledPayment,
      ∀ t, (c.effects.data t).available = A t := by
  intro c hc t
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
  exact hA r hr t

/-! ## 2. Scheduled RNG Availability (Eliminates `havBelow` and `havFail`) -/

/-- Per-call, per-attempt, per-draw RNG availability determined by `(A, rngCap)` on the
constrained draw-0 slots (`k.val < rngCap i` uses `A k.val 0`; `k.val = rngCap i` is `false`),
and completely unconstrained (`availTail`) on all other slots (`slot.val ≠ 0` or `k.val > rngCap i`). -/
def schedAvail (A : Nat → Fin 16 → Bool) (rngCap : Nat → Nat)
    (availTail : Nat → Fin 8 → Fin 16 → Bool) : Nat → Fin 8 → Fin 16 → Bool :=
  fun i k slot =>
    if slot.val = 0 then
      if k.val < rngCap i then A k.val 0
      else if k.val = rngCap i then false
      else availTail i k slot
    else availTail i k slot

theorem schedAvail_below (A : Nat → Fin 16 → Bool) (rngCap : Nat → Nat)
    (availTail : Nat → Fin 8 → Fin 16 → Bool) :
    ∀ i (k : Fin 8), k.val < rngCap i → schedAvail A rngCap availTail i k 0 = A k.val 0 := by
  intro i k hlt
  simp [schedAvail, hlt]

theorem schedAvail_fail (A : Nat → Fin 16 → Bool) (rngCap : Nat → Nat)
    (availTail : Nat → Fin 8 → Fin 16 → Bool) :
    ∀ i (h : rngCap i < 8), schedAvail A rngCap availTail i ⟨rngCap i, h⟩ 0 = false := by
  intro i h
  simp [schedAvail]

/-- Completeness of `schedAvail`: every `avail` satisfying the old `havBelow` and `havFail`
is pointwise equal (on ALL `(i, k, slot)`) to `schedAvail A rngCap avail`. -/
theorem schedAvail_eq_of_old (A : Nat → Fin 16 → Bool) (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false) :
    schedAvail A rngCap avail = avail := by
  funext i k slot
  unfold schedAvail
  by_cases hs : slot.val = 0
  · have hslot : slot = 0 := Fin.ext hs
    subst hslot
    simp only [Fin.val_zero, ↓reduceIte]
    by_cases hlt : k.val < rngCap i
    · simp only [hlt, ↓reduceIte]
      exact (havBelow i k hlt).symm
    · simp only [hlt, ↓reduceIte]
      by_cases heq : k.val = rngCap i
      · simp only [heq, ↓reduceIte]
        have hcap : rngCap i < 8 := heq ▸ k.isLt
        have hk : k = ⟨rngCap i, hcap⟩ := Fin.ext heq
        rw [hk]
        exact (havFail i hcap).symm
      · simp only [heq, ↓reduceIte]
  · simp only [hs, ↓reduceIte]

/-! ## 3. One-Clause Wiping Wrapper Row (Consequence of Owner-Adopted `ZeroizingArray32Row`) -/

/-- Definitional check: `Asm.byteZeroize 32#usize` is the exact same Lean term as the
`Zeroize` instance argument used in `ZeroizingArray32Row` and `ZeroizingAsRef32Row`. -/
theorem byteZeroize32_eq :
    Asm.byteZeroize 32#usize =
    ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) := rfl

/-- One-clause wiping row replacing the two-clause `ZeroizingArray32Row`:
calling `zeroize` on any `Zeroizing<[u8; 32]>` returns `ok z0` for some `z0`.
Does NOT claim memory is scrubbed or specify what `z0` contains.
Directly implied by the owner-adopted `ZeroizingArray32Row` (`zeroizingArray32ZeroizeRow_of_adopted`);
its dropped `new_ok` clause is proved from `row32` and `hasref32` (`zeroizingArray32Row_of_rows`). -/
def ZeroizingArray32ZeroizeRow : Prop :=
  ∀ z : zeroize.Zeroizing (Array U8 32#usize),
    ∃ z0, zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z = ok z0

/-- Direct projection showing `ZeroizingArray32ZeroizeRow` is a one-clause consequence of the
owner-adopted `ZeroizingArray32Row` (adopted 7 Dec 2026 in `lean-fix32/OWNER-APPROVAL-LIST.md`). -/
theorem zeroizingArray32ZeroizeRow_of_adopted (zRow : ZeroizingArray32Row) :
    ZeroizingArray32ZeroizeRow :=
  zRow.zeroize_ok

/-- Full `ZeroizingArray32Row` follows from `row32` (`new_eq`, `deref_eq`), `hasref32`,
and the single remaining clause `ZeroizingArray32ZeroizeRow`. -/
theorem zeroizingArray32Row_of_rows
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (zZeroize : ZeroizingArray32ZeroizeRow) :
    ZeroizingArray32Row where
  new_ok := fun a => ⟨wrap32 a, row32.new_eq a, row32.deref_eq a, hasref32 a⟩
  zeroize_ok := zZeroize

/-! ## 4. Unconditional Discharges From `Aeneas.Std` (Discharging `htry_arr` and `intoIter`) -/

/-- `StdTryFromSliceArrayRow` (former `htry_arr`, Class B-9) is unconditionally provable from
`Aeneas.Std` alone (zero hypotheses, zero external axioms). -/
theorem stdTryFromSliceArrayRow_of_aeneas : StdTryFromSliceArrayRow := by
  intro T n s a h
  unfold core.array.TryFromSharedArraySlice.try_from at h
  split at h
  · cases Result.ok_injective h
    exact Array.from_val _ _
  · cases Result.ok_injective h

/-- `StdVecIntoIterU16` (former `intoIter`, Class B-7) is unconditionally provable from
`Aeneas.Std` alone (zero hypotheses, zero external axioms). -/
theorem stdVecIntoIterU16_of_aeneas : StdVecIntoIterU16 := by
  refine ⟨fun it => it.val, ?_, ?_⟩
  · intro v
    exact ⟨v, rfl, rfl⟩
  · intro it
    dsimp only
    cases hit : it.val with
    | nil =>
      refine ⟨it, ?_⟩
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split <;> simp_all
    | cons x rest =>
      have hlen : rest.length ≤ Usize.max := by
        have hb := alloc.vec.Vec.property it
        rw [hit] at hb
        simp only [List.length_cons] at hb
        omega
      let it' : alloc.vec.into_iter.IntoIter U16 := alloc.vec.Vec.from rest hlen
      refine ⟨it', ?_, by simp [it']⟩
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split <;> simp_all [it']

end PTOP.R2L.Rel2
end
