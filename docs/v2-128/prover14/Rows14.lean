import Data14

namespace V2.Prover14.Opening
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.Sound.IOP
open V2.Sound.RO.Exchange hiding bytes
open V2.Sound.RO.Exchange.Strict.Sequential V2.Sound.RO.Exchange.Strict.Run
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.Prover8.Witness V2.Prover9 V2.Prover11.Arith V2.Prover12
open aspis_core.field.quintic aspis_core.field.decic f5w24_one_tx
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
attribute [local irreducible] opens padded paddedVec body row V2.Prover12.recorded batch hint atLine

theorem raw_bytes : bytes openings9.val = opens := by
  have h := (read_region 12952#usize 32440#usize (by decide) (by decide)).2
  change openings9.val = (paddedVec.val.drop 12952).take 19488 at h
  rw [h, bytes, List.map_take, List.map_drop]
  change ((bytes paddedVec.val).drop 12952).take 19488 = _
  rw [padded_bytes,padded,body]
  have len : (startBytes ++ sumcheck ++ V2.Prover8.Witness.folds).length = 12952 := by
    rw [List.length_append,List.length_append,startBytes_len,sumcheck_len,folds_len]
  simp only [List.append_assoc] at len ⊢
  rw [← List.append_assoc sumcheck V2.Prover8.Witness.folds, ← List.append_assoc startBytes (sumcheck ++ V2.Prover8.Witness.folds),
    List.drop_left' len, List.take_left' opens_len]

theorem open_length : openings9.val.length = 19488 := by
  rw [← bytes_length,raw_bytes,opens_len]

abbrev buf := bytes openings9.val

theorem cut_row (i : Fin 21) : slice buf (928*i.val) 928 = row i := by
  rw [buf,raw_bytes,← row_table]
  exact Geo.cut row 928 (fun i => (row_ok i).1) i

theorem inside (i : Fin 21) (k : ℕ) (hk : k + 4 ≤ 928) :
    Payload.word buf (928*i.val+k) = Payload.word (row i) k := by
  rw [← slice_word buf (928*i.val) 928 k hk,cut_row]

theorem base_ok (i : Fin 21) : wordsOK (slice buf (928*i.val) 672) 672 := by
  constructor
  · simp only [slice,buf,List.length_take,List.length_drop,bytes_length,open_length]
    omega
  intro j hj
  rw [slice_word _ _ _ _ (by omega),inside i _ (by omega)]
  exact (row_ok i).2.1 ⟨j,hj⟩

theorem fold_ok (i : Fin 21) : wordsOK (slice buf (928*i.val+736) 160) 160 := by
  constructor
  · simp only [slice,buf,List.length_take,List.length_drop,bytes_length,open_length]
    omega
  intro j hj
  rw [slice_word _ _ _ _ (by omega),Nat.add_assoc,inside i _ (by omega)]
  exact (row_ok i).2.2 ⟨j,hj⟩

theorem inv_cast (i : Fin 21) (k : Fin 5) :
    (hint i k : M) = (divisor (atLine i) k)⁻¹ := by
  rw [← inv_ok i k,divisor_fast,ZMod.natCast_zmod_val]

def read5 (x : Bytes) (a : ℕ) : FNat :=
  (Payload.word x a, Payload.word x (a+4), Payload.word x (a+8),
   Payload.word x (a+12), Payload.word x (a+16))

def cell (i : Fin 21) (l : Lane) (c : Col) : FNat :=
  if c.val < 27 then fOfM (Payload.word (row i) (128*l.val+4*c.val))
  else if c.val < 29 then read5 (row i) (512+40*l.val+20*(c.val-27))
  else read5 (row i) (108+128*l.val)

theorem ext_cell (i : Fin 21) (a : ℕ) (h : a+20 ≤ 928) :
    readExtAt buf (928*i.val+a) = evalF (read5 (row i) a) := by
  unfold readExtAt
  simp only [Nat.add_assoc]
  rw [inside i a (by omega),inside i (a+4) (by omega),inside i (a+8) (by omega),
    inside i (a+12) (by omega),inside i (a+16) (by omega)]
  rfl

theorem embed (n : ℕ) : evalF (fOfM n) = algebraMap M F (n : M) := Num.ofM n

theorem power (a : FNat) (n : ℕ) : evalF (fPow a n) = evalF a ^ n := by
  induction n with
  | zero => rw [fPow,pow_zero]; exact Num.oneF
  | succ n ih => rw [fPow,evalF_fMul,ih,pow_succ]

theorem base_cell (i : Fin 21) (l : Lane) (c : Col) :
    openingWord buf i l c = evalF (cell i l c) := by
  unfold openingWord cell
  split
  · rw [Nat.add_assoc,inside i _ (by omega),embed]
  split
  · rw [Nat.add_assoc,Nat.add_assoc,ext_cell i _ (by omega),Nat.add_assoc]
  rw [Nat.add_assoc,ext_cell i _ (by omega)]

def rpower (i : Fin 21) := fPow (raw recorded.rho) i.val

theorem power_eq (i : Fin 21) :
    absF (Geo.w.val[i.val]?.getD Quintic.ZERO) = evalF (rpower i) := by
  have h := (powers_f_refines 21#usize (by decide) (by decide) recorded.rho rho).choose_spec.2.2
  rw [List.getElem?_eq_getElem (by rw [Geo.w.property]; exact i.isLt),rpower,power]
  exact h ⟨i.val,i.isLt⟩

theorem powers_ok : ∀ i < 21, ∃ wi, Geo.w.val[i]? = some wi ∧ CanonF wi := by
  intro i hi
  have h := (powers_f_refines 21#usize (by decide) (by decide) recorded.rho rho).choose_spec.2.1
  exact ⟨_,List.getElem?_eq_getElem (by rw [Geo.w.property]; exact hi),h ⟨i,hi⟩⟩

theorem quarter14 : evalF (fOfM inv4Nat) = (4 : F)⁻¹ := by
  rw [embed,← Geo.quarter_f,weights.QUARTER]
  rfl

#print axioms raw_bytes
#print axioms base_ok
#print axioms fold_ok
#print axioms base_cell
#print axioms power_eq
end
end V2.Prover14.Opening
