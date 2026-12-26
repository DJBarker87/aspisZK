import PublicBytesRefine

namespace V2.Prover7
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO
open V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine5
open aspis_statement.pool_v1.f5w24_trace
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096

abbrev Rows := Fin 27 → Fin 1024 → M

def word (m : M) : U32 :=
  UScalar.ofNatCore m.val (lt_trans m.val_lt (by decide : p < 2^32))

def column (f : Fin 1024 → M) : alloc.vec.Vec U32 :=
  alloc.vec.Vec.from (List.ofFn (word ∘ f)) (by
    rw [List.length_ofFn]
    cases System.Platform.numBits_eq <;> simp_all [Usize.max, Usize.numBits, UScalarTy.numBits])

def trace (a : Rows) : Trace24 :=
  ⟨Array.make 24#usize (List.ofFn fun c : Fin 24 => column (a ⟨c.val, by omega⟩)),
   Array.make 3#usize (List.ofFn fun c : Fin 3 => column (a ⟨24+c.val, by omega⟩))⟩

theorem readColumn (f : Fin 1024 → M) (r : Fin 1024) :
    (column f).val[r.val]?.getD 0#u32 = word (f r) := by
  rw [column, alloc.vec.Vec.from_val, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact r.isLt),
      List.getElem_ofFn]
  rfl

theorem readTrace (a : Rows) (c : Fin 27) (r : Fin 1024) :
    traceCell (trace a) c.val r.val = word (a c r) := by
  unfold traceCell
  split
  · simp only [trace, Array.make_val, List.getElem_ofFn, readColumn]
  next h =>
    rw [dite_eq_left c.isLt]
    have e : (⟨24 + (c.val - 24), by omega⟩ : Fin 27) = c := Fin.ext (by simp; omega)
    simp only [trace, Array.make_val, List.getElem_ofFn, readColumn, e]

theorem traceWF (a : Rows) : Trace24WF (trace a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    simp only [trace, Array.make_val, List.getElem_ofFn, column, alloc.vec.Vec.from_val, List.length_ofFn]
  · intro c hc
    simp only [trace, Array.make_val, List.getElem_ofFn, column, alloc.vec.Vec.from_val, List.length_ofFn]
  · intro c r hc hr
    rw [readTrace a ⟨c,hc⟩ ⟨r,hr⟩]
    exact (a ⟨c,hc⟩ ⟨r,hr⟩).val_lt

theorem absTrace (a : Rows) (c : Fin 27) (r : Fin 1024) :
    absM31 (traceCell (trace a) c.val r.val) = a c r := by
  rw [readTrace]
  exact ZMod.natCast_zmod_val (a c r)

def witness (a : Rows) : Witness M := fun c i => a c (Payment.rowOrder.symm i)

def masked (a : Rows) (ms : List M) :=
  realTrace (witness a) (fun j => ms[(rustToModelOrder.symm j).val]?.getD 0) 0

def activeComplement (r : Fin 1024) :=
  V2.ZK3.Concrete.inactive (Payment.swapDigits r).val

/-- The last row compensates the sum over all earlier inactive rows.
The input on the other free cells is overwritten by the noise loop. -/
def clean (a : Rows) : Rows := fun c r =>
  let b := fun i : Fin 1024 => if isFreeCell i.val c.val then 0 else a c i
  if r.val < 1023 then b r else
    -(∑ i : Fin 1023, if activeComplement i.castSucc then b i.castSucc else 0)

theorem clean_balance (a : Rows) (c : Fin 27) :
    (∑ r : Fin 1024, if activeComplement r then clean a c r else 0) = 0 := by
  rw [Fin.sum_univ_castSucc]
  have last : activeComplement (Fin.last 1023) = true := by decide
  simp only [clean, last, Fin.val_last, Fin.val_castSucc, Fin.isLt, lt_self_iff_false,
    ite_true, ite_false, add_neg_cancel]

/-- The equality concerns every state entry, including the balancing row. -/
theorem noise_state {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O) (seed : Block)
    (a : Rows) (ms : List M) (cnt : ℕ)
    (seq : rustRunningSeq O seed 8246 0 = some (ms,cnt)) :
    ∃ out, apply_hiding_noise_24 inst (trace (clean a)) hash seed = Result.ok out ∧
      Trace24WF out ∧ TraceStateRefines out.state (Payment.base (masked (clean a) ms)) := by
  let b := clean a
  have lookup (c : Fin 27) (r : Fin 1024) :
      absM31 (traceCell (trace b) c.val r.val) = witness b c (Payment.perm (Payment.number.symm r)) := by
    rw [absTrace]
    exact (congrArg (b c) (Payment.rowOrder.symm_apply_apply r)).symm
  have zero (c r : ℕ) (hc : c < 27) (hr : r < 1023) (hf : isFreeCell r c = true) :
      absM31 (traceCell (trace b) c r) = 0 := by
    rw [absTrace b ⟨c,hc⟩ ⟨r,by omega⟩]
    simp only [b, clean, hr, hf, ite_true]
  have bal (c : Fin 27) :
      (∑ r : Fin 1024, if activeComplement r then absM31 (traceCell (trace b) c.val r.val) else 0) = 0 := by
    simp only [absTrace]
    exact clean_balance a c
  obtain ⟨out,run,wf,cells⟩ := apply_hiding_noise_24_eq_freeMap inst hash O hO seed
    (trace b) (traceWF b) (witness b) lookup zero bal ms cnt seq
  refine ⟨out,run,wf,?_⟩
  intro c hc
  refine ⟨wf.1 c hc, ?_⟩
  intro r hr
  have read : traceCell out c r = (out.state.val[c]'(by rw [out.state.property]; exact hc)).val[r]'(by
      rw [wf.1 c hc]; exact hr) := by
    rw [traceCell, dite_eq_left hc]
    dsimp only
    rw [List.getElem?_eq_getElem (show r < (out.state.val[c]'(by rw [out.state.property]; exact hc)).val.length by rw [wf.1 c hc]; exact hr)]
    rfl
  have cc : c < 27 := by omega
  have can := wf.2.2 c r cc hr
  rw [read] at can
  refine ⟨can, ?_⟩
  have cell := cells ⟨c,cc⟩ ⟨r,hr⟩
  dsimp only at cell
  rw [read, add_comm] at cell
  rw [cell]
  simp only [Payment.cell, Nat.mod_eq_of_lt cc, Nat.mod_eq_of_lt hr,
    Payment.base, baseCol, masked, realTrace, dite_eq_left cc, b]

#print axioms traceWF
#print axioms clean_balance
#print axioms noise_state
end
end V2.Prover7
