import AspisQM31MulRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

def firstSigned {E : Type} [AddGroup E] (a b c d : E) (k : Fin 4) : E :=
  match k.val with
  | 0 => (a+b)+(c+d)
  | 1 => (a-b)+(d-c)
  | 2 => (a+b)-(c+d)
  | _ => (a-b)-(d-c)

/-- The eight actual arithmetic calls in extension_lane, with canonical
signed values in source order. No dot sum is assumed. -/
theorem first_signed_qm31 (a b c d : aspis_core.field.QM31)
    (ca : CanonQM31 a) (cb : CanonQM31 b) (cc : CanonQM31 c) (cd : CanonQM31 d) :
    ∃ u w x y s0 s1 s2 s3,
      aspis_core.field.QM31.add a b = Result.ok u ∧
      aspis_core.field.QM31.add c d = Result.ok w ∧
      aspis_core.field.QM31.sub a b = Result.ok x ∧
      aspis_core.field.QM31.sub d c = Result.ok y ∧
      aspis_core.field.QM31.add u w = Result.ok s0 ∧
      aspis_core.field.QM31.add x y = Result.ok s1 ∧
      aspis_core.field.QM31.sub u w = Result.ok s2 ∧
      aspis_core.field.QM31.sub x y = Result.ok s3 ∧
      ∀ k : Fin 4,
        CanonQM31 ((Array.make 4#usize [s0,s1,s2,s3]).val[k.val]'(by simp)) ∧
        absQM31 ((Array.make 4#usize [s0,s1,s2,s3]).val[k.val]'(by simp)) =
          firstSigned (absQM31 a) (absQM31 b) (absQM31 c) (absQM31 d) k := by
  obtain ⟨u,hu,cu,eu⟩ := qm31_add_refines a b ca cb
  obtain ⟨w,hw,cw,ew⟩ := qm31_add_refines c d cc cd
  obtain ⟨x,hx,cx,ex⟩ := qm31_sub_refines a b ca cb
  obtain ⟨y,hy,cy,ey⟩ := qm31_sub_refines d c cd cc
  obtain ⟨s0,h0,c0,e0⟩ := qm31_add_refines u w cu cw
  obtain ⟨s1,h1,c1,e1⟩ := qm31_add_refines x y cx cy
  obtain ⟨s2,h2,c2,e2⟩ := qm31_sub_refines u w cu cw
  obtain ⟨s3,h3,c3,e3⟩ := qm31_sub_refines x y cx cy
  refine ⟨u,w,x,y,s0,s1,s2,s3,hu,hw,hx,hy,h0,h1,h2,h3,?_⟩
  intro k
  rcases k with ⟨k,hk⟩
  interval_cases k
  · simpa [firstSigned,e0,eu,ew] using And.intro c0 e0
  · simpa [firstSigned,e1,ex,ey] using And.intro c1 e1
  · simpa [firstSigned,e2,eu,ew] using And.intro c2 e2
  · simpa [firstSigned,e3,ex,ey] using And.intro c3 e3

#print axioms first_signed_qm31
end AspisRefine
