"""Specialise the cursor invariant to each nested Rust deserialiser."""
print("""import ClientDecode
noncomputable section
namespace V2.ClientProof.Decoding
open Aeneas Aeneas.Std AspisV2Client f5w24_prover speed_kernels.m31_simd
open V2.ClientProof.Interval (inc number more ended)
open V2.ClientProof.Matrix (Range pick fromSpec)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem mul (x y z : Usize) (h : x.val * y.val = z.val) :
    x * y = Result.ok z := by
  obtain ⟨r,e,f⟩ := fromSpec (UScalar.mul_spec (x := x) (y := y)
    (by rw [h]; scalar_tac))
  rw [e,UScalar.eq_of_val_eq (f.trans h)]
""")
for phase, groups, channels in [('q1', 3, 1), ('c2', 3, 4), ('c1', 8, 4)]:
    a = 'Array M31x4 256#usize'
    if channels == 4:
        a = f'Array ({a}) 4#usize'
    size = groups*channels*4096
    fn = f'deserialize_{phase}_packed'
    table = phase + 'Table'
    print(f'abbrev {table} := Array ({a}) {groups}#usize')
    levels = [(256,16,'g s' if channels == 4 else 'g')]
    if channels == 4:
        levels.append((4,4096,'g'))
    levels.append((groups,4096*channels,''))
    for i, (top, stride, fields) in enumerate(levels):
        loop = fn + '_loop0'*(len(levels)-i)
        params = f' ({fields} : Usize)' if fields else ''
        bounds = f' (hg : g.val < {groups})' if fields else ''
        if 's' in fields:
            bounds += ' (hs : s.val < 4)'
        result = 'q b' if fields else 'b'
        eq = f' ∧ q.val = p.val + {top*stride}' if fields else ''
        body = '(q,b)' if fields else 'b'
        finish = 'id' if fields else 'Prod.snd'
        print(f"""
theorem {phase}Level{i} (v : Slice U8) (p : Usize) (a : {table}){params}{bounds}
    (room : p.val + {top*stride} ≤ v.val.length) :
    ∃ {result}, {loop} ⟨0#usize,{top}#usize⟩ v p a{(' '+fields) if fields else ''} =
      .ok {body}{eq} := by
  unfold {loop}
  let good := fun i (x : Usize × {table}) => x.1.val = p.val + i*{stride}
  suffices hx : ∃ x : Usize × {table}, {loop} ⟨0#usize,{top}#usize⟩ v p a{(' '+fields) if fields else ''} =
      .ok ({finish} x) ∧ good {top} x by
    obtain ⟨⟨q,b⟩,hx,e⟩ := hx
    exact ⟨{'q,b,hx,e' if fields else 'b,hx'}⟩
  unfold {loop}
  refine count {top}#usize good {finish} _ (p,a) rfl ?_ ?_
  · rintro j hj ⟨q,b⟩ e
    change j.val < {top} at hj
    change q.val = p.val + j.val*{stride} at e""")
        if not i:
            print('''    obtain ⟨_,x,cut,load,advance⟩ := word v q (by omega)
    obtain ⟨u,hu,_⟩ := pick b g hg''')
            if channels == 4:
                print('    obtain ⟨w,hw,_⟩ := pick u s hs')
            print(f"""    obtain ⟨z,hz⟩ := put {'w' if channels == 4 else 'u'} j x hj
    simp only [{loop}.body,more j {top}#usize hj,uncurry,bind_ok,lift,
      cut,load,Array.index_mut_usize,hu,{('hw,' if channels == 4 else '')}bind_tc_ok,hz]
    refine ⟨_,rfl,?_⟩
    dsimp only [good]
    rw [advance]
    omega""")
        else:
            args = 'g j hg hj' if fields else 'j hj'
            print(f"""    obtain ⟨r,c,hc,adv⟩ := {phase}Level{i-1} v q b {args} (by omega)
    simp only [{loop}.body,more j {top}#usize hj,uncurry,bind_ok,hc]
    refine ⟨_,rfl,?_⟩
    dsimp only [good]
    omega""")
        print(f"""  rintro ⟨q,b⟩
  simp only [{loop}.body,ended,uncurry,bind_ok{',id_eq' if fields else ''}]""")
    const = phase.upper() + '_PACKED_BYTES_24'
    x = groups
    ops = []
    for y in ([4] if channels > 1 else []) + [256, 16]:
        ops.append(f'mul {x}#usize {y}#usize {x*y}#usize rfl')
        x *= y
    print(f"""
theorem {phase}Decode (bytes : Slice U8) (h : bytes.val.length = {size}) :
    ∃ a, {fn} bytes = .ok (.Ok a) := by
  have len : Slice.len bytes = {size}#usize := UScalar.eq_of_val_eq h
  have n : {const} = .ok {size}#usize := by
    unfold {const}
    simp only [{", ".join(ops)},bind_ok]
  simp only [{fn},n,bind_ok,len,bne_self_eq_false,Bool.false_eq_true,
    ite_false,M31x4.zero]
  generalize Array.repeat {groups}#usize _ = a
  obtain ⟨b,hb⟩ := {phase}Level{i} bytes 0#usize a (by rw [h]; decide)
  rw [hb,bind_ok]
  exact ⟨_,rfl⟩
#print axioms {phase}Decode""")
print('end V2.ClientProof.Decoding')
