"""Specialise the four-point scatter induction at the three PIN-5 store widths."""
from pathlib import Path
out = Path("proof6/src")
header = (out/"Scatter.lean").read_text().split("open f5w24_format")[0].replace("import Stores","import Scatter")
for phase, loop, width, size in ((1,1,128,16),(2,1,40,16),(2,2,40,8)):
    fn = f"encode_c{phase}_block_into_loop0_loop{loop}"
    name = f"scatter{phase}{loop}"
    n = width*4096
    s = header + f"""
theorem {name} (d : BlockDomainF5) (hd : Shape d) (c : Channels) (hc : Sized c)
    (off : Usize) (room : off.val+{size} ≤ {width}) (x y : Bytes)
    (h : EqualOn {n} (fun j => j%{width} < off.val) x y) :
    ∃ a b, {fn} ⟨0#usize,1024#usize⟩ d x c off = .ok (d,a) ∧
      {fn} ⟨0#usize,1024#usize⟩ d y c off = .ok (d,b) ∧
      EqualOn {n} (fun j => j%{width} < off.val+{size}) a b := by
  let inv := fun i => EqualOn (T := U8) {n} (positions {width} off.val {size} i)
  let body := fun (r,a) => {fn}.body d c off r a
  have init : inv 0 x y := ⟨h.left,h.right,fun j hj p => h.agree j hj (by unfold positions at p; omega)⟩
  have step (i : Usize) (hi : i.val < 1024) (u v : Bytes) (p : inv i.val u v) :
      ∃ a b, body (⟨i,1024#usize⟩,u) = .ok (.cont (⟨inc i,1024#usize⟩,a)) ∧
        body (⟨i,1024#usize⟩,v) = .ok (.cont (⟨inc i,1024#usize⟩,b)) ∧ inv (i.val+1) a b := by
    obtain ⟨pt,hp,_⟩ := Domain.read (n := 1024) (a := d.xy) (b := d.xy) i
      ⟨hd.xy,hd.xy,fun _ _ => rfl⟩ hi
"""
    for j in range(4):
        s += f"    obtain ⟨_,v{j},e{j},r{j}⟩ := channel c hc {j}#usize i (by decide) hi\n"
    s += f"""    obtain ⟨vals,hv⟩ := phi pt.x pt.y (Array.make 4#usize [v0,v1,v2,v3])
    let a0 := Usize.wrapping_add (Usize.wrapping_mul i {4*width}#usize) off
    have z0 : a0.val = {4*width}*i.val+off.val := by
      have e : (Usize.wrapping_mul i {4*width}#usize).val = i.val*{4*width} :=
        product (by change i.val*{4*width} ≤ 524288; omega)
      unfold a0; rw [sum (by omega),e,Nat.mul_comm]
"""
    for j in range(1,4):
        term = f"{width}#usize" if j == 1 else f"(Usize.wrapping_mul {j}#usize {width}#usize)"
        s += f"""    let a{j} := Usize.wrapping_add a0 {term}
    have z{j} : a{j}.val = {4*width}*i.val+off.val+{width*j} := by
      have e : {term}.val = {width*j} := {("rfl" if j == 1 else "by rw [product (by decide)]; rfl")}
      unfold a{j}; rw [sum (by omega),e,z0]
"""
    for j in range(4):
        prev = "p" if j == 0 else f"p{j}"
        s += f"""    obtain ⟨m{j},q{j},_⟩ := pick vals {j}#usize (by decide)
    obtain ⟨_,_,_,_,_,l{j},h{j},u{j},w{j},p{j+1}⟩ := extend {prev} a{j} {size}#usize
      (by rw [UScalar.ofNatCore_val_eq]; omega) (by decide) _ (store{size} m{j})
"""
    s += f"""    simp only [mutablePart,a3,a2,a1,a0] at l0 l1 l2 l3 h0 h1 h2 h3
    refine ⟨_,_,?_,?_,p4.left,p4.right,?_⟩
    · simp only [body,{fn}.body,more i 1024#usize hi,bind_ok,lift,uncurry,
        hp,e0,e1,e2,e3,r0,r1,r2,r3,hv,leaf{phase},pt{phase},q0,q1,q2,q3,l0,l1,l2,l3,u0,u1,u2,u3]
    · simp only [body,{fn}.body,more i 1024#usize hi,bind_ok,lift,uncurry,
        hp,e0,e1,e2,e3,r0,r1,r2,r3,hv,leaf{phase},pt{phase},q0,q1,q2,q3,h0,h1,h2,h3,w0,w1,w2,w3]
    intro j hj r
    apply p4.agree _ hj
    have spans := cover {width} off.val {size} i.val j (by decide) r
    simp only [z0,z1,z2,z3,UScalar.ofNatCore_val_eq]
    rcases spans with a|a|a|a|a
    · exact .inl (.inl (.inl (.inl a)))
    · exact .inl (.inl (.inl (.inr a)))
    · exact .inl (.inl (.inr a))
    · exact .inl (.inr a)
    · exact .inr a
  obtain ⟨a,b,l,r,p⟩ := both 1024#usize inv (fun z => (d,z)) body _ _ init step
    (by intro z; simp only [body,{fn}.body,ended,bind_ok,uncurry])
  refine ⟨a,b,l,r,p.left,p.right,?_⟩
  intro j hj m
  exact p.agree j hj (.inr ⟨by change j/{4*width} < 1024; omega,m⟩)

#print axioms {name}
end V2.ClientProof.Buffer
"""
    (out/f"Scatter{phase}{loop}.lean").write_text(s)
