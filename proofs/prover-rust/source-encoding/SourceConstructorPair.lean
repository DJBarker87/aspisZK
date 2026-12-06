import SourceValueComplement
import SourceTrailingBoolean
import SourceRow

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ControlFlow ProverAspis
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩
abbrev ValueFactors := Array (Array (Array K 4#usize) 5#usize) 5#usize

noncomputable def pointPairValue {Q : Type} [Mul Q] (D : K → Q)
    (point : Array K 10#usize) (t b : Nat) : Q :=
  D (if b%2 = 0 then nativeComplement point.val[9-2*t]! else point.val[9-2*t]!) *
    D (if b/2 = 0 then nativeComplement point.val[8-2*t]! else point.val[8-2*t]!)

/-- One actual constructor digit, including its exact changed-array frame. -/
theorem constructor_pair_step {Q : Type} [CommSemiring Q]
    (word64 : PlatformWord64) (D : K → Q)
    (mulRef : QM31MulRefinement ValueCanonical D)
    (points : Array (Array K 10#usize) 3#usize) (factors : ValueFactors) (k d : Usize)
    (hk : k.val < 3) (hd : d.val < 5)
    (hp : ∀ i, i < 10 → ValueCanonical points.val[k.val]!.val[i]!) :
    ∃ (next : Usize) (block : Array K 4#usize) (out : ValueFactors),
      next.val = d.val+1 ∧
      weights.Weights.new_loop0_loop0.body points k { start := d,«end» := 5#usize } factors =
        ok (.cont ({ start := next,«end» := 5#usize },out)) ∧
      out = factors.set k ((factors.val[k.val]!).set d block) ∧
      ∀ b : Fin 4, ValueCanonical block.val[b.val]! ∧
        D block.val[b.val]! = pointPairValue D points.val[k.val]!
          (PVSim.Guard.tau ⟨d.val,hd⟩) b.val := by
  obtain ⟨next,hn,hrange⟩ := range_next_small word64 d 5#usize (by scalar_tac) (by scalar_tac)
  let t := transport.TAU.val[d.val]!
  have htau := index_bang transport.TAU d (by simpa using hd)
  have ht : t.val = PVSim.Guard.tau ⟨d.val,hd⟩ := tau_table word64 ⟨d.val,hd⟩
  have htb : t.val < 5 := by have h := tau_bound ⟨d.val,hd⟩; omega
  let ia := Usize.wrapping_sub 9#usize (Usize.wrapping_mul 2#usize t)
  let ib := Usize.wrapping_sub 8#usize (Usize.wrapping_mul 2#usize t)
  have hmul : (Usize.wrapping_mul 2#usize t).val = 2*t.val := row_double_index word64 t htb
  have hia : ia.val = 9-2*PVSim.Guard.tau ⟨d.val,hd⟩ := by
    dsimp only [ia]
    rw [usize_sub_value word64 _ _ (by scalar_tac),hmul,ht]
    rfl
  have hib : ib.val = 8-2*PVSim.Guard.tau ⟨d.val,hd⟩ := by
    dsimp only [ib]
    rw [usize_sub_value word64 _ _ (by scalar_tac),hmul,ht]
    rfl
  have hiab : ia.val < 10 := by rw [hia]; omega
  have hibb : ib.val < 10 := by rw [hib]; omega
  let point := points.val[k.val]!
  let a := point.val[ia.val]!
  let b := point.val[ib.val]!
  have hva : ValueCanonical a := hp ia.val hiab
  have hvb : ValueCanonical b := hp ib.val hibb
  obtain ⟨hca,hvca⟩ := native_complement_canonical word64 a hva
  obtain ⟨hcb,hvcb⟩ := native_complement_canonical word64 b hvb
  obtain ⟨c00,h00,hv00,hd00⟩ := mulRef (nativeComplement a) (nativeComplement b) hvca hvcb
  obtain ⟨c10,h10,hv10,hd10⟩ := mulRef a (nativeComplement b) hva hvcb
  obtain ⟨c01,h01,hv01,hd01⟩ := mulRef (nativeComplement a) b hvca hvb
  obtain ⟨c11,h11,hv11,hd11⟩ := mulRef a b hva hvb
  let block : Array K 4#usize := Array.make 4#usize [c00,c10,c01,c11]
  let out := factors.set k ((factors.val[k.val]!).set d block)
  have hpoint : Array.index_usize points k = ok point := index_bang points k (by simpa using hk)
  have ha : Array.index_usize point ia = ok a := index_bang point ia (by simpa using hiab)
  have hb : Array.index_usize point ib = ok b := index_bang point ib (by simpa using hibb)
  have hfac : Array.index_usize factors k = ok factors.val[k.val]! := index_bang factors k (by simp; omega)
  have hupdate : Array.update factors.val[k.val]! d block = ok ((factors.val[k.val]!).set d block) :=
    array_update _ d block (by simpa using hd)
  dsimp only [t,ia] at ha
  dsimp only [t,ib] at hb
  dsimp only [block] at hupdate
  refine ⟨next,block,out,hn,?_,rfl,?_⟩
  · simp only [weights.Weights.new_loop0_loop0.body,hrange,bind_ok,bind_tc_ok,uncurry_apply_pair,
      htau,lift,hpoint,ha,hb,hca,hcb,h00,h10,h01,h11,
      Array.index_mut_usize,hfac,hupdate]
    rfl
  · intro digit
    fin_cases digit
    · simpa [block,pointPairValue,a,b,point,hia,hib] using And.intro hv00 hd00
    · simpa [block,pointPairValue,a,b,point,hia,hib] using And.intro hv10 hd10
    · simpa [block,pointPairValue,a,b,point,hia,hib] using And.intro hv01 hd01
    · simpa [block,pointPairValue,a,b,point,hia,hib] using And.intro hv11 hd11

#print axioms constructor_pair_step
end PVSim.SourceGuard
