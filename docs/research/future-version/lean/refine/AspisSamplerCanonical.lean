import AspisPreparedValues
import AspisDigScalarModel

namespace AspisRefine.Relation
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe

/-- Successful monadic composition has a successful predecessor. -/
theorem bind_ok_inv {α β : Type} (p : Result α) (f : α → Result β) (b : β)
    (h : Aeneas.Std.bind p f = .ok b) : ∃ a, p = .ok a ∧ f a = .ok b := by
  cases p using Result.cases with
  | ret a => exact ⟨a,rfl,by simpa only [bind_ok] using h⟩
  | div => simp at h
  | vis e k => have he := congrArg Result.match h; simp [bind_vis] at he

/-- Canonicality of both scalar modes on every digest block. -/
theorem scalar_sample_canonical (b : DigestBytes) (nz : Bool) :
    ∃ q, (if nz then sampler.gamma_sample b else sampler.ordinary_sample b) = .ok q ∧ CanonE q := by
  cases nz
  · refine ⟨⟨SamplerDecode.canonQ (SamplerDecode.lowQ (SamplerValues.digits8 b)),
      SamplerDecode.canonQ (SamplerDecode.highQ (SamplerValues.digits8 b))⟩,?_,
      SamplerDecode.canonQ_canon _,SamplerDecode.canonQ_canon _⟩
    simp only [Bool.false_eq_true,ite_false,sampler.ordinary_sample,
      SamplerValues.low_digits_total,bind_ok,SamplerDecode.decode8_total]
    rfl
  · exact ⟨_,SamplerGamma.gamma_total b,SamplerDecode.canonQ_canon _,SamplerDecode.canonQ_canon _⟩

theorem qm31_sample_canonical (b : DigestBytes) :
    CanonQM31 (SamplerValues.raw4 (SamplerValues.digits4 b)) := by
  have hc (j : Fin 4) : CanonM31 (SamplerDecode.limb4 (SamplerValues.digits4 b) j) := by
    have h := SamplerDigits.iterate_digit 4 0 j.val (SamplerWords.loaded b)
      (Array.repeat 4#usize 0#u32) (by omega) j.isLt (by simpa using j.isLt)
    unfold CanonM31
    rw [show (SamplerDecode.limb4 (SamplerValues.digits4 b) j).val =
      SamplerDivision.prefixValue (SamplerWords.loaded b) 8 / SamplerDivision.P^j.val % SamplerDivision.P by
        simpa only [SamplerValues.digits4,SamplerDecode.limb4,Nat.sub_zero] using h]
    exact Nat.mod_lt _ (by decide)
  exact ⟨⟨hc 0,hc 1⟩,⟨hc 2,hc 3⟩⟩

theorem scalar_canonical {H : Type} (D : aspis_core.digest.Digest32 H)
    (t : transcript.Transcript H) (row : U8) (payload : Slice U8) (nz : Bool)
    (q : aspis_core.field.wide_exact.WideExact) (t' : transcript.Transcript H)
    (h : transcript.Transcript.scalar D t row payload nz = .ok (q,t')) : CanonE q := by
  unfold transcript.Transcript.scalar at h
  obtain ⟨⟨b,t1⟩,_,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨out,ho,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨v,hv,cv⟩ := scalar_sample_canonical b nz
  have he : v = out := Result.ok_injective (hv.symm.trans ho)
  subst out
  obtain ⟨i,_,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨u,_,h⟩ := bind_ok_inv _ _ _ h
  have he := Result.ok_injective h
  cases he
  exact cv

theorem scalar_k_canonical {H : Type} (D : aspis_core.digest.Digest32 H)
    (t : transcript.Transcript H) (row : U8) (payload : Slice U8)
    (q : aspis_core.field.QM31) (t' : transcript.Transcript H)
    (h : transcript.Transcript.scalar_k D t row payload = .ok (q,t')) : CanonQM31 q := by
  unfold transcript.Transcript.scalar_k at h
  obtain ⟨⟨b,t1⟩,_,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨out,ho,h⟩ := bind_ok_inv _ _ _ h
  have he : SamplerValues.raw4 (SamplerValues.digits4 b) = out :=
    Result.ok_injective ((SamplerValues.qm31_sample_total b).symm.trans ho)
  have co : CanonQM31 out := he ▸ qm31_sample_canonical b
  obtain ⟨i,_,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨we,_,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨u,_,h⟩ := bind_ok_inv _ _ _ h
  have he := Result.ok_injective h
  cases he
  exact co

#print axioms bind_ok_inv
#print axioms scalar_sample_canonical
#print axioms qm31_sample_canonical
#print axioms scalar_canonical
#print axioms scalar_k_canonical
end AspisRefine.Relation
