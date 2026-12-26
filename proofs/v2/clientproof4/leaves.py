"""Use the protocol widths in one induction for each translated salt loop."""
from pathlib import Path
v2 = Path(__file__).resolve().parents[1]
src = (v2/'prover-refine5/MerkleTreeRefine.lean').read_text().splitlines()
print("""import ClientLevels
noncomputable section
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover speed_kernels.sha256_fast
open V2.ClientProof.Decoding (count put)
open V2.ClientProof.Matrix (fromSpec)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 700000""")
for a,b in [(33,37),(60,77),(125,137),(1062,1078)]:
    print('\n'.join(src[a-1:b]).replace(' speed_kernels.', ' AspisV2Client.speed_kernels.'))
print("""
theorem salted (hash : Total) (salt : Array U8 36#usize) (i : U32) :
    ∃ d s, salt_into salt i = .ok (d,s) := by
  obtain ⟨w,f,h,l⟩ := window salt 32#usize 36#usize (by decide) (by decide)
  let bytes := core.num.U32.to_le_bytes i
  have e := copied w bytes.to_slice (by rw [l,Array.val_to_slice,bytes.property]; decide)
  obtain ⟨d,hout⟩ := hash (f bytes.to_slice).to_slice
  simp only [salt_into,h,uncurry,lift,bind_ok,← show bytes = core.num.U32.to_le_bytes i from rfl,e,hout]
  exact ⟨_,_,rfl⟩

theorem payload (data : Slice U8) (i width : Usize)
    (len : (i.val+1)*width.val ≤ data.val.length) :
    ∃ d, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data
        ⟨Usize.wrapping_mul i width,Usize.wrapping_mul (Usize.wrapping_add i 1#usize) width⟩ =
      .ok d ∧ d.val.length = width.val := by
  have size := data.len.hSize
  change data.val.length < _ at size
  rw [Nat.add_mul,one_mul] at len
  let lo := Usize.wrapping_mul i width
  let hi := Usize.wrapping_mul (Usize.wrapping_add i 1#usize) width
  have low : lo.val = i.val * width.val := by
    rw [Usize.wrapping_mul_val_eq,Nat.mod_eq_of_lt (by omega)]
  have high : hi.val = i.val * width.val + width.val := by
    by_cases z : width.val = 0
    · rw [Usize.wrapping_mul_val_eq,z]; simp
    have le := Nat.le_mul_of_pos_right i.val (Nat.pos_of_ne_zero z)
    rw [Usize.wrapping_mul_val_eq,Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq,
      Nat.mod_eq_of_lt (by omega : i.val+1 < _), Nat.add_mul,one_mul,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨s,h,e,_⟩ := fromSpec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    ⟨lo,hi⟩ data (by change lo.val ≤ hi.val; omega) (by change hi.val ≤ data.val.length; omega))
  refine ⟨_,h,?_⟩
  simp only [e,List.slice,List.length_take,List.length_drop]
  omega
""")
for phase,w in [('c1',512),('c2',160),('folded_inactive_g',160)]:
    active = phase != 'folded_inactive_g'
    m = w+34
    name = f'hash_{phase}_{"leaves_" if active else ""}batch'
    args = '(tag : U8) (data : Slice U8)' if active else ''
    tag = 'tag' if active else '114#u8'
    inp = 'data' if active else ''
    bound = f'(bound : a.val.length * {w} ≤ data.val.length)' if active else ''
    const = phase if active else 'folded_g'
    print(f"""
theorem {phase}Leaves (hash : Total) {args} (seed : Seed) (start : Usize)
    (a : Hashes) {bound} :
    ∃ b, {name} {'tag' if active else ''} seed start {inp} a = .ok b ∧
      b.val.length = a.val.length := by
  obtain ⟨s,f,h,l⟩ := window (Array.repeat 36#usize 0#u8) 0#usize 32#usize (by decide) (by decide)
  have cp := copied s seed.to_slice (by rw [l,Array.val_to_slice,seed.property]; decide)
  obtain ⟨x,hx⟩ := put (Array.repeat {m}#usize 0#u8) 0#usize 16#u8 (by decide)
  obtain ⟨y,hy⟩ := put x 1#usize {tag} (by decide)
  simp only [{name},h,uncurry,lift,bind_ok,cp,hx,hy]
  suffices ∃ v : Hashes × Array U8 36#usize × Array U8 {m}#usize,
      {name}_loop ⟨0#usize,a.len⟩ start {inp} a (f seed.to_slice) y = .ok v.1 ∧
        v.1.val.length = a.val.length by
    obtain ⟨v,e,len⟩ := this
    exact ⟨_,e,len⟩
  apply count a.len (fun _ v => v.1.val.length = a.val.length) Prod.fst
    (fun (r,b,t,u) => {name}_loop.body start {inp} r b t u) (a,f seed.to_slice,y) rfl
  · rintro i hi ⟨b,t,u⟩ len
    change b.val.length = a.val.length at len
    obtain ⟨d,t',hs⟩ := salted hash t (UScalar.cast .U32 (Usize.wrapping_add start i))
    have off : Usize.wrapping_add 2#usize {w}#usize = {w+2}#usize := by
      apply UScalar.val_eq_imp
      rw [Usize.wrapping_add_val_eq,UScalar.size_def,UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (usize_lt_pow_w (2+{w}) (by decide))]
      rfl""")
    if active:
        print(f"""    obtain ⟨p,hp,lp⟩ := payload data i {w}#usize (by
      change (i.val+1)*{w} ≤ data.val.length
      change i.val < a.val.length at hi
      omega)
    obtain ⟨v,g,hv,lv⟩ := window u 2#usize {w+2}#usize (by decide) (by decide)
    have copy := copied v p (by rw [lv,lp]; decide)""")
    print(f"""    obtain ⟨q,j,hq,cq,_⟩ := copy_from_slice_range_from {'(g p)' if active else 'u'} {w+2}#usize d (by decide)
    obtain ⟨z,hz⟩ := hash (j d.to_slice).to_slice
    obtain ⟨next,_,upd,_,out,_⟩ := overwrite b b i z ⟨rfl,fun _ _ => rfl⟩ (len.symm ▸ hi)
    simp only [{name}_loop.body,more i a.len hi,uncurry,lift,bind_ok,
      hs,{const}_leaf_bytes_k_eq,off,{'hv,hp,copy,' if active else ''}hq,cq,hz,upd]
    exact ⟨_,rfl,out.trans len⟩
  · rintro ⟨b,t,u⟩
    simp only [{name}_loop.body,ended,bind_ok,uncurry]
#print axioms {phase}Leaves""")
print('end V2.ClientProof.Interval')
