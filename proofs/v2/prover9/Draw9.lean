import Seeds9
import Range8

namespace V2.Prover9
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO.Exchange V2.Sound.RO
open V2.Prover7.Withdrawal V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.ZK.Hybrid.Lazy V2.ZK.Hybrid.Lazy.PrivateDraws
open scoped Classical V2.Sound.Concrete
noncomputable section
variable [t : Tape]
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option exponentiation.threshold 512

theorem recorded_reply {xs : List ℕ} {n k : ℕ} {test : ℕ → Prop}
    (valid : Valid test xs n) (bound : k < n) :
    ∃ d, bytes (reply xs k).val = unpack d ∧ test d := by
  have lt := bound.trans_eq valid.1.symm
  refine ⟨xs[k],?_,valid.2 _ (List.getElem_mem lt)⟩
  rw [reply,List.getElem?_eq_getElem lt,Option.getD_some,bytes_blockOfBytes]
  simp [unpack]

theorem legacy_interior (j : U64) (lo : 0 < j.val) (hi : j.val < 2668) :
    ∀ i : Fin 8, (blockLowWords (maskExpanderBlockSpec Tape.O (blockOfBytes maskSeedBytes) j) i).val < p := by
  rw [legacy_key _ (by omega),legacyAt,ite_eq_right (by omega),ite_eq_right (by omega)]
  obtain ⟨d,hd,ok⟩ := recorded_reply (k := j.val-1) Record.legacy_ok (by omega)
  intro i
  change Payload.word (bytes _ ) (4*i.val) % 2^31 < p
  rw [hd]
  exact ok i

theorem column_accept {xs : List ℕ} {a b : Bytes} {f : ℕ → Block} {dom : Slice U8}
    (key : ∀ r : U32, r.val < 1024 → Tape.O (fRowKey0 (columnSeed dom) r) = f r.val)
    (contents : ∀ j, f j = if j = 0 then blockOfBytes a else
        if j = 1023 then blockOfBytes b else reply xs (j-1))
    (valid : Valid fieldOK xs 1022)
    (first : (value (blockOfBytes a)).val < radix - radix % p^5)
    (last : (value (blockOfBytes b)).val < radix - radix % p^5) : drawn dom := by
  intro j
  let r : U32 := UScalar.ofNatCore j.val (by change j.val < 2^32; omega)
  have h : (value (Tape.O (fRowKey0 (columnSeed dom) r))).val < radix - radix % p^5 := by
    rw [key r j.isLt,contents,show r.val = j.val from rfl]
    split
    · exact first
    split
    · exact last
    obtain ⟨d,hd,ok⟩ := recorded_reply (k := j.val-1) valid (by omega)
    rw [value,hd]
    exact ok
  change (colRowDraw Tape.O (columnSeed dom) j).isSome = true
  unfold r at h
  simp only [colRowDraw,samplePair,V2.ZK.draw,ite_eq_left h,Option.isSome_some,ite_true]

theorem column_draws : drawn maskDDomain ∧ drawn h1PadDom ∧ drawn h2PadDom := by
  refine ⟨column_accept (f := dAt) (a := dFirst) (b := dLast) ?_ (fun _ => rfl)
            Record.d_ok (by decide +kernel) (by decide +kernel),
          column_accept (f := h1At) (a := h1First) (b := h1Last) ?_ (fun _ => rfl)
            Record.h1_ok (by decide +kernel) (by decide +kernel),
          column_accept (f := h2At) (a := h2First) (b := h2Last) ?_ (fun _ => rfl)
            Record.h2_ok (by decide +kernel) (by decide +kernel)⟩
  · intro r hr
    rw [columns.1]
    exact t.answers.d_eq _ hr
  · intro r hr
    rw [columns.2.1]
    exact t.answers.h1_eq _ hr
  · intro r hr
    rw [columns.2.2]
    exact t.answers.h2_eq _ hr

def hit (seed : Block) (k : ℕ) :=
  (blockLowWords (Tape.O (traceNoiseKey seed k)) 0).val < p

private theorem head_hit (w : Fin 8 → Fin (2^31)) (h : (w 0).val < p) :
    ∃ m, PrivateDraws.first (V2.ZK.draw baseEquiv) 8 w = some m := by
  have limit : 2^31 - 2^31 % p = p := by decide
  rw [PrivateDraws.first]
  simp only [V2.ZK.draw,limit,ite_eq_left h,Option.isSome_some,ite_true]
  exact ⟨_,rfl⟩

theorem one_block (seed : Block) (k : ℕ) (h : hit seed k) :
    ∃ m, rustRunningStep Tape.O seed k = some (m,k+1) := by
  obtain ⟨m,hm⟩ := head_hit (blockLowWords (Tape.O (traceNoiseKey seed k))) h
  have h1 : firstBlockDraw Tape.O seed k = some m := hm
  exact ⟨m,by rw [rustRunningStep,h1]⟩

theorem sequence (seed : Block) (n k : ℕ) (h : ∀ j < n, hit seed (k+j)) :
    ∃ ms, rustRunningSeq Tape.O seed n k = some (ms,k+n) := by
  induction n generalizing k with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := one_block seed k (h 0 (by omega))
    obtain ⟨ms,hs⟩ := ih (k+1) (fun j hj => by
      rw [show k+1+j = k+(j+1) by omega]
      exact h (j+1) (by omega))
    refine ⟨m::ms,?_⟩
    rw [rustRunningSeq,hm]
    simp only [hs,show k+1+n=k+(n+1) by omega]

theorem noise_draws :
    ∃ ms, rustRunningSeq Tape.O (salt 126#u8) 8246 0 = some (ms,8246) := by
  apply sequence
  intro j hj
  rw [Nat.zero_add,hit,noise_key j hj,noiseAt]
  split
  · decide +kernel
  split
  · decide +kernel
  obtain ⟨d,hd,ok⟩ := recorded_reply (k := j-1) Record.noise_ok (by omega)
  change Payload.word (bytes _) 0 % 2^31 < p
  rw [hd]
  exact ok

#print axioms recorded_reply
#print axioms legacy_interior
#print axioms column_draws
#print axioms noise_draws
end
end V2.Prover9
