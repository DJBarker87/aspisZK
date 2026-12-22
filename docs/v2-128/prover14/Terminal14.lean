import Prepared14
import Tags14
import Front9

namespace V2.Prover14.Opening
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange hiding bytes
open V2.Sound.RO.Exchange.Strict.Sequential
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.Prover7.Withdrawal (stmt statement)
open V2.Prover8.Witness V2.Prover9 V2.Prover12
open V2.Prover11 (Pinned11)
open aspis_core.field.quintic f5w24_format f5w24_verify alloc.vec
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

abbrev WideArray := Array Quintic 17#usize
abbrev ClaimArray := Array (Array Quintic 30#usize) 3#usize

def pointF (j : Fin 10) :=
  absF (recorded.alpha.val[j.val]'(by rw [recorded.alpha.property]; exact j.isLt))
def wideF (w : WideArray) (j : Fin 17) :=
  absF (w.val[j.val]'(by rw [w.property]; exact j.isLt))
def claimF (k : Fin 3) (j : Fin 30) := readF answers27 (30*k.val+j.val)
def terminalValue (w : WideArray) :=
  readF answers27 119 + wideF w 11 * Prover7.terminal statement claimF pointF (wideF w)
def WideOK (w : WideArray) :=
  ∀ j : Fin 17, CanonF (w.val[j.val]'(by rw [w.property]; exact j.isLt))

attribute [local irreducible] V2.Prover12.recorded answers27 last stmt statement

theorem read_claims (lib : Pinned11) (wide : WideArray) (hw : WideOK wide) :
    ∃ (s : Slice Quintic) (r : Slice (Array Quintic 30#usize)) (rem : Slice Quintic)
      (c : ClaimArray) (term : Quintic),
      Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Quintic) (decoded lib)
        {«end» := Usize.wrapping_mul 3#usize COLS} = Result.ok s ∧
      core.slice.Slice.as_chunks 30#usize s = Result.ok (r,rem) ∧
      core.array.TryFromSharedArraySlice.try_from 3#usize r = Result.ok (.Ok c) ∧
      aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24 stmt c recorded.alpha wide =
        Result.ok (.Ok term) ∧ CanonF term ∧
      absF term = Prover7.terminal statement claimF pointF (wideF wide) := by
  let vals := decoded lib
  have hdec120 : Decoded last 120 vals := (decode_last lib).choose_spec.2
  have h90 : Usize.wrapping_mul 3#usize COLS = 90#usize := by
    rw [COLS]; exact wrapping_product 3#usize 30#usize 90#usize rfl
  have es4_ex : ∃ s4 : Slice Quintic,
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Quintic) vals
        { «end» := Usize.wrapping_mul 3#usize COLS } = Result.ok s4 ∧
      s4.val = vals.val.take 90 := by
    rw [h90]
    have hle90 : (90#usize).val ≤ vals.slice.val.length := by
      rw [show vals.slice.val = vals.val from rfl, hdec120.1]; decide
    simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
      Slice.length, hle90, ↓reduceIte]
    exact ⟨_, rfl, by simp [Slice.from_val, List.slice]; rfl⟩
  obtain ⟨s4, es4, hs4_val⟩ := es4_ex
  have hs4_len : s4.val.length = 90 := by rw [hs4_val, List.length_take, hdec120.1]; decide
  obtain ⟨s5, rem_s, ech, _, hs5_len, hs5_at⟩ := chunk_rows s4 hs4_len
  have htry : ∃ claims3 : Array (Array Quintic 30#usize) 3#usize,
      core.array.TryFromSharedArraySlice.try_from 3#usize s5 = Result.ok (.Ok claims3) ∧
      claims3.val = s5.val := by
    have hlen3 : s5.len = 3#usize := UScalar.eq_of_val_eq (by simpa [Slice.len] using hs5_len)
    refine ⟨Array.from s5.val (by simpa [Slice.len] using hs5_len), ?_, by simp⟩
    unfold core.array.TryFromSharedArraySlice.try_from
    rw [dite_eq_left hlen3]
  obtain ⟨claims3, etry, hclaims3_val⟩ := htry
  have lookup (k : Fin 3) (j : Fin 30) :
      let x := claims3.val[k.val]'(by rw [claims3.property]; exact k.isLt)
      let q := x.val[j.val]'(by rw [x.property]; exact j.isLt)
      CanonF q ∧ absF q = claimF k j := by
    obtain ⟨row,er,vr⟩ := hs5_at k
    rw [← hclaims3_val,List.getElem?_eq_getElem (by rw [claims3.property]; exact k.isLt)] at er
    cases Option.some.inj er
    obtain ⟨q,eq,cq,vq⟩ := hdec120.2 (30*k.val+j.val) (by omega)
    have v := congrArg (fun xs : List Quintic => xs[j.val]?) vr
    rw [hs4_val,List.getElem?_take_of_lt j.isLt,List.getElem?_drop,
      List.getElem?_take_of_lt (by omega),eq,List.getElem?_eq_getElem
        (by rw [Array.property]; exact j.isLt)] at v
    cases Option.some.inj v
    rw [answer_bytes] at vq
    exact ⟨cq,vq⟩
  obtain ⟨t,et,ct,vt⟩ := Prover8.Term.withdrawal_terminal claims3 recorded.alpha wide
    (fun k j => (lookup k j).1) can.alpha hw
  refine ⟨s4,s5,rem_s,claims3,t,es4,ech,etry,et,ct,?_⟩
  rw [vt]
  exact congrArg (fun a => Prover7.terminal statement a pointF (wideF wide))
    (funext fun k => funext fun j => (lookup k j).2)

theorem read_mask (lib : Pinned11) (wide : WideArray) (hw : WideOK wide)
    (term : Quintic) (ct : CanonF term)
    (vt : absF term = Prover7.terminal statement claimF pointF (wideF wide))
    (sum : Quintic) (cs : CanonF sum) (endEq : absF sum = terminalValue wide) :
    ∃ mask eta prod tot,
      Vec.index (core.slice.index.SliceIndexUsizeSlice Quintic) (decoded lib)
        (Usize.wrapping_add (Usize.wrapping_mul 3#usize COLS) 29#usize) = Result.ok mask ∧
      Array.index_usize wide 11#usize = Result.ok eta ∧
      Quintic.mul eta term = Result.ok prod ∧ Quintic.add mask prod = Result.ok tot ∧
      core.cmp.PartialEq.ne.trait_default Quintic.Insts.CoreCmpPartialEqQuintic sum tot =
        Result.ok false := by
  obtain ⟨m,em,cm,vm⟩ := (decode_last lib).choose_spec.2.2 119 (by decide)
  rw [answer_bytes] at vm
  let eta := wide.val[11]'(by rw [wide.property]; decide)
  have get : Array.index_usize wide 11#usize = Result.ok eta := by
    simp [Array.index_usize,eta,List.getElem?_eq_getElem (by rw [wide.property]; decide :
      (11#usize).val < wide.val.length)]
  obtain ⟨a,ea,ca,va⟩ := f_mul eta term (hw 11) ct
  obtain ⟨b,eb,cb,vb⟩ := f_add m a cm ca
  refine ⟨m,eta,a,b,?_,get,ea,eb,?_⟩
  · rw [COLS,wrapping_product 3#usize 30#usize 90#usize rfl,
      usize_wrapping_add_eq 90#usize 29#usize 119#usize rfl]
    exact vec_index_ok (decoded lib) 119#usize em
  rw [quintic_ne_refines _ _ cs cb,vb,va,vt,vm,endEq]
  change Result.ok (decide (terminalValue wide ≠ terminalValue wide)) = _
  simp

#print axioms read_claims
#print axioms read_mask
end
end V2.Prover14.Opening
