"""Prove serializer success and reuse the exact-size decoding theorems."""
print("""import ClientCoefficients
import ClientPacked
import ClientWriteWord
noncomputable section
namespace V2.ClientProof.Decoding
open Aeneas Aeneas.Std AspisV2Client f5w24_prover speed_kernels.m31_simd
open V2.ClientProof.Interval (inc number more ended)
open V2.ClientProof.Matrix (Range pick fromSpec)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
""")
for phase, groups, channels in [('q1', 3, 1), ('c2', 3, 4), ('c1', 8, 4)]:
    size = groups*channels*4096
    fn = f'serialize_{phase}_packed'
    top_args = {'c1':'(x : Base) (y : Q)', 'c2':'(x y : Q)', 'q1':'(a : q1Table)'}[phase]
    levels = [(256,16)]
    if channels == 4:
        levels.append((4,4096))
    levels.append((groups,4096*channels))
    for i, (top, stride) in enumerate(levels):
        loop = fn + '_loop0'*(len(levels)-i)
        group = i+2 == len(levels)
        g = ' g' if group else ''
        args = 'a' if channels == 1 else 'x y'
        params = top_args
        call = f'{args} buf{g}'
        if group:
            params += ' (g : Usize)' + (f' (hg : g.val < {groups})' if channels == 1 else '')
        elif not i:
            params = '(a : Array M31x4 256#usize)'
            call = 'buf a'
        print(f"""
theorem {phase}Encode{i} (buf : Out) {params}
    (room : buf.val.length + {top*stride} ≤ 131072) :
    ∃ b, {loop} ⟨0#usize,{top}#usize⟩ {call} = .ok b ∧
      b.val.length = buf.val.length + {top*stride} := by
  unfold {loop}
  let good := fun i (b : Out) => b.val.length = buf.val.length + i*{stride}
  rw [← show ({top}#usize).val * {stride} = {top*stride} by rw [UScalar.ofNatCore_val_eq]]
  refine count {top}#usize good id _ buf (by simp [good]) ?_ ?_
  · intro j hj v e
    change j.val < {top} at hj
    change v.val.length = buf.val.length + j.val*{stride} at e""")
        if not i:
            if group:
                print("    obtain ⟨arr,ha,_⟩ := pick a g hg")
            print(f"""    obtain ⟨w,hw,_⟩ := pick {'arr' if group else 'a'} j hj
    obtain ⟨z,hz,ez⟩ := write w v (by omega)""")
            deps = ('ha,' if group else '') + 'hw,'
        elif group:
            print(f"""    obtain ⟨arr,ha⟩ := {'first' if phase == 'c1' else 'second'} x y g j hj
    obtain ⟨z,hz,ez⟩ := {phase}Encode0 v arr (by omega)""")
            deps = 'ha,'
        else:
            print(f"    obtain ⟨z,hz,ez⟩ := {phase}Encode{i-1} v {args} j{' hj' if channels == 1 else ''} (by omega)")
            deps = ''
        print(f"""    simp only [{loop}.body,more j {top}#usize hj,uncurry,bind_ok,{deps}hz]
    refine ⟨_,rfl,?_⟩
    dsimp only [good]
    omega
  intro v
  simp only [{loop}.body,ended,uncurry,bind_ok,id_eq]""")
    const = phase.upper() + '_PACKED_BYTES_24'
    x = groups
    ops = []
    for y in ([4] if channels > 1 else []) + [256, 16]:
        ops.append(f'mul {x}#usize {y}#usize {x*y}#usize rfl')
        x *= y
    q1 = phase == 'q1'
    print(f"""
theorem {phase}Job {'(q : D) (hq : 256 ≤ q.val.length)' if q1 else top_args} :
    ∃ b a, {fn} {'q' if q1 else args} = .ok b ∧ b.val.length = {size} ∧
      de{fn} b.deref = .ok (.Ok a) := by
  have n : {const} = .ok {size}#usize := by
    unfold {const}
    simp only [{", ".join(ops)},bind_ok]""")
    if q1:
        print('  obtain ⟨a,ha⟩ := folded q hq')
    print(f"""  obtain ⟨b,hb,e⟩ := {phase}Encode{i} (alloc.vec.Vec.with_capacity U8 {size}#usize)
    {args} (by change 0 + {size} ≤ 131072; decide)
  have len : b.val.length = {size} := e
  obtain ⟨z,hz⟩ := {phase}Decode b.deref (by
    simp only [alloc.vec.Vec.deref,Slice.from_val,len])
  refine ⟨b,z,?_,len,hz⟩
  simp only [{fn},{'ha,' if q1 else ''}n,bind_ok,hb]
#print axioms {phase}Job""")
print('end V2.ClientProof.Decoding')
