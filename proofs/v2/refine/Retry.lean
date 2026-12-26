import CircleDraw
import Reader
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic

abbrev Scratch := Array U8 36#usize
abbrev Points := Array QuinticCirclePoint 3#usize
abbrev Counters := Array U8 3#usize
abbrev bump (c : U8) := U8.wrapping_add c 1#u8
abbrev drawIx (k : U8) := UScalar.cast .Usize k

def Ready (buf : Scratch) (d : Block) (k : U8) :=
  ∃ a b, buf.val = d.val ++ [1#u8,k,a,b]

def attemptKey (d : Block) (k : U8) (n : ℕ) := octets (value d) ++ [1,byte k,n.toUInt8]

theorem retry_input (buf : Scratch) (d : Block) (k c : U8) (h : Ready buf d k) :
    ∃ v s, Array.update buf 34#usize c = Result.ok v ∧ Ready v d k ∧
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) v { «end» := 35#usize } =
        Result.ok s ∧ bytes s.val = attemptKey d k c.val := by
  obtain ⟨v,e,r⟩ := set_byte buf 34#usize c (by simp)
  obtain ⟨a,b,hb⟩ := h
  have len : d.val.length = 32 := d.property
  have hv : v.val = d.val ++ [1#u8,k,c,b] := by
    rw [r,hb,UScalar.ofNatCore_val_eq,List.set_append_right _ _ (by omega),len]
    rfl
  have read : ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) v { «end» := 35#usize } =
      Result.ok s ∧ s.val = v.val.take 35 := by
    simp [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice.index,Array.to_slice,Slice.length]
  obtain ⟨s,es,ss⟩ := read
  refine ⟨_,_,e,⟨_,_,hv⟩,es,?_⟩
  rw [ss,hv,List.take_append,List.take_of_length_le (by omega),len,attemptKey,octets_value]
  simp [bytes,byte]

theorem draw_index (k : U8) (h : k.val < 3) : (drawIx k).val = k.val := by
  have bound : 3 < 2^UScalarTy.Usize.numBits := (3#usize).hBounds
  exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by omega)

theorem put_draw {α : Type} (a : Array α 3#usize) (k : U8) (h : k.val < 3) (x : α) :
    Array.update a (drawIx k) x = Result.ok (Aeneas.Std.Array.set a (drawIx k) x) := by
  have lt : (drawIx k).val < a.val.length := by rw [draw_index k h,a.property]; exact h
  rw [draw_index k h] at lt
  simp [Array.update,Aeneas.Std.Array.set,List.getElem?_eq_getElem lt]

def parameter (H : Bytes → Block) (d : Block) (k : U8) (n : ℕ) :=
  RO.reduce sampleBasis (value (H (attemptKey d k n)))

theorem attempt_body (H : Bytes → Block) (h : SHA H) (law : OptionLaws) (s : SolanaDigest)
    (d : Block) (k c : U8) (buf : Scratch) (old : Block) (pts : Points) (ct : Counters)
    (ready : Ready buf d k) (hk : k.val < 3) (hc : c.val < 16) :
    let block := H (attemptKey d k c.val)
    let t := parameter H d k c.val
    ∃ v, Ready v d k ∧
      ((t ∈ Record.excluded ∧ sample_ood_f_simul_loop0_loop0.body sha s pts ct k buf old c =
        Result.ok (.cont (v,block,bump c))) ∨
       (t ∉ Record.excluded ∧ ∃ u, onCircle t u ∧
        sample_ood_f_simul_loop0_loop0.body sha s pts ct k buf old c =
          Result.ok (.done (v,block,Aeneas.Std.Array.set pts (drawIx k) u,Aeneas.Std.Array.set ct (drawIx k) c,true)))) := by
  intro block t
  obtain ⟨v,q,ev,rv,eq,key⟩ := retry_input buf d k c ready
  have call (parts : Slice (Slice U8)) (o : Block) :
      SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into s parts o =
        Result.ok (H (keyBytes parts)) := h parts
  have active : c < OOD_MAX_ATTEMPTS := by rw [OOD_MAX_ATTEMPTS]; exact hc
  obtain ⟨x,ex,cx,rx⟩ := ordinary_reduce block
  obtain ⟨r,er,none,some'⟩ := circle_draw law x cx
  rw [rx] at none some'
  unfold block at ex
  refine ⟨v,rv,?_⟩
  cases r with
  | none =>
    refine Or.inl ⟨none.mp rfl,?_⟩
    simp only [sample_ood_f_simul_loop0_loop0.body,active,↓reduceIte,ev,eq,bind_ok,bind_lift,
      call,key_one,key,ex,er,block,bump]
  | some u =>
    refine Or.inr ⟨mt none.mpr (by simp),u,some' u rfl,?_⟩
    simp only [sample_ood_f_simul_loop0_loop0.body,active,↓reduceIte,ev,eq,bind_ok,bind_lift,
      call,key_one,key,ex,er,block,put_draw _ k hk]

#print axioms retry_input
#print axioms draw_index
#print axioms put_draw
#print axioms attempt_body
end
end V2.Refine
