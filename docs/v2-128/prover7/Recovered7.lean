import Withdrawal7

namespace V2.Prover7
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO
open V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine5
open aspis_statement.pool_v1.f5w24_trace
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096

set_option maxRecDepth 4096

private theorem state_read (t : Trace24) (wf : Trace24WF t)
    (c r : ℕ) (hc : c < 24) (hr : r < 1024) :
    traceCell t c r = (t.state.val[c]'(by rw [t.state.property]; exact hc)).val[r]'(by
      rw [wf.1 c hc]; exact hr) := by
  rw [traceCell, dite_eq_left hc]
  dsimp only
  rw [List.getElem?_eq_getElem (show r < (t.state.val[c]'(by rw [t.state.property]; exact hc)).val.length by rw [wf.1 c hc]; exact hr)]
  rfl

/-- Run on the recovered input itself. The balancing row and all overwritten
cells have the same outputs as on the zeroed, balanced representative. -/
theorem noise_recovered {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) (hO : DigestSpec inst hash O) (seed : Block)
    (a : Rows) (ms : List M) (cnt : ℕ)
    (seq : rustRunningSeq O seed 8246 0 = some (ms,cnt)) :
    ∃ out, apply_hiding_noise_24 inst (trace a) hash seed = Result.ok out ∧
      Trace24WF out ∧ TraceStateRefines out.state (Payment.base (masked (clean a) ms)) := by
  obtain ⟨t,run,wf,cells,last,_⟩ := apply_hiding_noise_24_full_refines inst hash O hO seed
    (trace a) (traceWF a) ms cnt seq
  obtain ⟨u,run',wu,cells',last',_⟩ := apply_hiding_noise_24_full_refines inst hash O hO seed
    (trace (clean a)) (traceWF _) ms cnt seq
  obtain ⟨v,rv,_,state⟩ := noise_state inst hash O hO seed a ms cnt seq
  rw [run'] at rv
  have ev : u = v := by simpa using rv
  subst v
  have earlier (c r : ℕ) (hc : c < 27) (hr : r < 1023) :
      absM31 (traceCell t c r) = absM31 (traceCell u c r) := by
    have e := cells c r hc hr
    have f := cells' c r hc hr
    split at e <;> rename_i h
    · rw [ite_eq_left h] at f
      exact e.trans f.symm
    · rw [ite_eq_right h] at f
      rw [e,f,absTrace a ⟨c,hc⟩ ⟨r,by omega⟩,absTrace (clean a) ⟨c,hc⟩ ⟨r,by omega⟩]
      simp only [clean, hr, h, Bool.false_eq_true, ite_true, ite_false]
  have eq (c r : ℕ) (hc : c < 27) (hr : r < 1024) :
      absM31 (traceCell t c r) = absM31 (traceCell u c r) := by
    by_cases h : r < 1023
    · exact earlier c r hc h
    have : r = 1023 := by omega
    subst r
    rw [last c hc,last' c hc]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro i hi
    rw [earlier c i hc (Finset.mem_range.mp hi)]
  refine ⟨t,run,wf,?_⟩
  intro c hc
  refine ⟨wf.1 c hc,?_⟩
  intro r hr
  have cc : c < 27 := by omega
  have can := wf.2.2 c r cc hr
  have cell := eq c r cc hr
  rw [state_read _ wf c r hc hr] at can cell
  rw [state_read _ wu c r hc hr] at cell
  refine ⟨can,?_⟩
  rw [cell]
  exact ((state c hc).choose_spec r hr).2

namespace Withdrawal
theorem noise (seed : Block) (ms : List M) (cnt : ℕ)
    (seq : rustRunningSeq sha256Real seed 8246 0 = some (ms,cnt)) :
    ∃ out, apply_hiding_noise_24 (pureDigest32 sha256Real) (trace recovered) () seed = Result.ok out ∧
      Trace24WF out ∧ TraceStateRefines out.state (Payment.base (masked (clean recovered) ms)) :=
  noise_recovered _ _ _ (pureDigest32_spec sha256Real) seed recovered ms cnt seq
#print axioms noise
end Withdrawal
#print axioms noise_recovered
end
end V2.Prover7
