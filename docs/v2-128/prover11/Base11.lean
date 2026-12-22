import Withdrawal9
namespace V2.Prover11
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO
open V2.Sound.RO.Exchange V2.Prover7 V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.Prover7.Withdrawal (recovered statement)
open aspis_statement.pool_v1.f5w24_trace
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def rowVal (b : Array (Array U32 1024#usize) 27#usize) (c : Fin 27) (r : Fin 1024) :=
  absM31 ((b.val[c.val]'(by rw [b.property]; exact c.isLt)).val[r.val]'(by
    rw [(b.val[c.val]'(by rw [b.property]; exact c.isLt)).property]; exact r.isLt))

def Early (b : Array (Array U32 1024#usize) 27#usize) (ms : List M) : Prop :=
  ∀ (c : Fin 27) (r : Fin 1024), r.val < 1023 →
    rowVal b c r = if isFreeCell r.val c.val then ms[freeCellIndex c.val r.val]?.getD 0
                   else recovered c r

theorem identify {O : Bytes → Block} {seed : Block} {ms : List M}
    (seq : rustRunningSeq O seed 8246 0 = some (ms,8246))
    (a : f5w24_prover.ColumnsRef) (early : Early a.base ms)
    (bal : ∀ c : Fin 27, (∑ r : Fin 1024, if activeComplement r then rowVal a.base c r else 0) = 0) :
    Payment.base (fromCols a) = Payment.base (masked (clean recovered) ms) := by
  let b := clean recovered
  have lookup (c : Fin 27) (r : Fin 1024) :
      absM31 (traceCell (trace b) c.val r.val) = witness b c (Payment.perm (Payment.number.symm r)) := by
    rw [absTrace]
    exact (congrArg (b c) (Payment.rowOrder.symm_apply_apply r)).symm
  have zero (c r : ℕ) (hc : c < 27) (hr : r < 1023) (hf : isFreeCell r c = true) :
      absM31 (traceCell (trace b) c r) = 0 := by
    rw [absTrace b ⟨c,hc⟩ ⟨r,by omega⟩]
    simp only [b, clean, hr, hf, ite_true]
  have hb (c : Fin 27) :
      (∑ r : Fin 1024, if activeComplement r then absM31 (traceCell (trace b) c.val r.val) else 0) = 0 := by
    simp only [absTrace]
    exact clean_balance recovered c
  obtain ⟨out,run,_,cells⟩ := apply_hiding_noise_24_eq_freeMap (pureDigest32 O) () O
    (pureDigest32_spec _) seed (trace b) (traceWF b) (witness b) lookup zero hb ms 8246 seq
  obtain ⟨u,run',_,prev,_,ub⟩ := apply_hiding_noise_24_full_refines (pureDigest32 O) () O
    (pureDigest32_spec _) seed (trace b) (traceWF b) ms 8246 seq
  rw [run] at run'
  have eq : out = u := by simpa using run'
  subst u
  have earlier (c : Fin 27) (r : Fin 1024) (hr : r.val < 1023) :
      rowVal a.base c r = absM31 (traceCell out c.val r.val) := by
    rw [early c r hr]
    have e := prev c.val r.val c.isLt hr
    split at e <;> rename_i h
    · rw [ite_eq_left h,e]
    · rw [ite_eq_right h,e,absTrace b c r]
      simp only [b,clean,hr,h,Bool.false_eq_true,ite_true,ite_false]
  have allRows (c : Fin 27) (r : Fin 1024) :
      rowVal a.base c r = absM31 (traceCell out c.val r.val) := by
    by_cases hr : r.val < 1023
    · exact earlier c r hr
    have e : r = Fin.last 1023 := Fin.ext (by rw [Fin.val_last]; omega)
    subst r
    have s := (bal c).trans (ub c.val c.isLt).symm
    simp only [Fin.sum_univ_castSucc (n := 1023)] at s
    have last : activeComplement (Fin.last 1023) = true := by decide
    simp only [activeComplement] at last s
    simp only [last,ite_true] at s
    have sub (i : Fin 1023) := earlier c i.castSucc i.isLt
    simp_rw [sub] at s
    exact add_left_cancel s
  funext c i
  obtain ⟨r,rfl⟩ := Payment.rowOrder.surjective i
  have read : (fromCols a) (baseCol c) (Payment.rowOrder r) =
      algebraMap M F (rowVal a.base c r) := by
    rw [fromCols,Payment.rowOrder.symm_apply_apply,colsEval,dite_eq_left
      (show (baseCol c).val < 27 from c.isLt)]
    rfl
  rw [Payment.base,read,allRows,cells,add_comm]
  unfold Payment.base masked realTrace
  rw [dite_eq_left (show (baseCol c).val < 27 from c.isLt)]
  simp only [Pi.add_apply,Payment.rowOrder,Equiv.trans_apply,baseCol,b,Fin.eta]

#print axioms identify
end
end V2.Prover11
