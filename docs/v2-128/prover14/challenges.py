"""Instantiate the affine invariant and both fold scalars at the recorded replies."""
from data import emit, HEAD, END


def source():
    header = HEAD.replace("open V2.Sound.RO.Exchange hiding bytes",
                          "open V2.Sound.RO.Exchange hiding bytes\nopen V2.Prover14.Frames f5w24_verify")
    code = ["import Batch14\nimport Scalars14\nimport Digest14_83\nimport Digest14_88\nimport Digest14_89"+header]
    code.append("""def weight (i : ℕ) := batch.val[i]?.getD Decic.ZERO
attribute [local irreducible] sha256Real
private theorem w0 : absG (weight 0) = affineWeight sha256Real d88 0 := by
  rw [affineWeight,ite_eq_left rfl]
  have h : Poly.limbs (weight 0) = (fOne,fZero) := by decide +kernel
  change evalG (Poly.limbs (weight 0)) = 1
  rw [h]
  simp [evalG,evalF,fOne,fZero,eval5]

private theorem drawn {i : ℕ} (ne : i ≠ 0) (l r : Block)
    (a : sha256Real (affineKey d88 i 0) = l)
    (b : sha256Real (affineKey d88 i 1) = r)
    (x : asF l = raw (weight i).lo) (y : asF r = raw (weight i).hi) :
    absG (weight i) = affineWeight sha256Real d88 i := by
  rw [affineWeight,ite_eq_right ne,a,b]
  exact (decic_eq x y).symm""")
    for i in range(1,30):
        j = 87+2*i
        code.append(f"""private theorem w{i} : absG (weight {i}) = affineWeight sha256Real d88 {i} := by
  have a : sha256Real (affineKey d88 {i} 0) = d{j} := hash{j}
  have b : sha256Real (affineKey d88 {i} 1) = d{j+1} := hash{j+1}
  exact drawn (by decide) d{j} d{j+1} a b (by decide +kernel) (by decide +kernel)""")
    code.append("""theorem weights (i : Fin 30) :
    absG (weight i.val) = affineWeight sha256Real d88 i.val := by
  fin_cases i""")
    code.extend(f"  · exact w{i}" for i in range(30))
    code.append("""attribute [local irreducible] V2.Prover12.recorded batch

theorem begin_frames :
    TranscriptF5.new realHash () d86 transport.Variant.S2 = Result.ok (stateAt d87) := by
  rw [transcript_new_refines _ _ _ (pureDigest32_spec _),hash87]
  rfl

theorem batch_step (s : Slice U8) (h : bytes s.val = foldsPart0) :
    TranscriptF5.sample_affine_g realHash (stateAt d87) 30#u8 s =
      Result.ok (batch,stateAt d147) := by
  have len : s.val.length = 1800 := by rw [← bytes_length,h,foldsPart0_len]
  obtain ⟨out,run,ok⟩ := transcript_sample_affine_g_refines realHash sha256Real
    (stateAt d87) (pureDigest32_spec _) 30#u8 s (by omega)
  simp only [stateAt,transcriptAbsorbKey,transcriptFrame,len,h,
    show (160+(30#u8).val).toUInt8 = 190 from rfl,hash88,hash147] at run ok
  have e : out = batch := by
    apply Aeneas.Std.Array.ext
    apply List.ext_getElem
    · rw [out.property,batch.property]
    intro i hi hj
    have lt : i < 30 := by rw [out.property] at hi; exact hi
    obtain ⟨v,ev,cv,vv⟩ := ok i lt
    obtain ⟨w,ew,cw⟩ := batch_ok i lt
    have hw := weights ⟨i,lt⟩
    change absG (weight i) = affineWeight sha256Real d88 i at hw
    rw [weight,ew,Option.getD_some] at hw
    rw [List.getElem?_eq_getElem hi] at ev
    rw [List.getElem?_eq_getElem hj] at ew
    exact (Option.some.inj ev).trans ((inject cv cw (vv.trans hw.symm)).trans (Option.some.inj ew).symm)
  rw [e] at run
  exact run

#print axioms weights
#print axioms begin_frames
#print axioms batch_step""")
    yield "Affine14", "\n".join(code) + END
    code = ["import Batch14\nimport Scalars14"+header]
    for i,(d,n,name) in enumerate([(151,240,"first"),(155,272,"second")]):
        code.append(f"""theorem fold_step{i} (s : Slice U8) (h : bytes s.val = foldsPart{i+2}) :
    TranscriptF5.scalar_g realHash (stateAt d{d-1}) {32+i}#u8 s false =
      Result.ok (Poly.{name},stateAt d{d+3}) := by
  have len : s.val.length = {n} := by rw [← bytes_length,h,foldsPart{i+2}_len]
  obtain ⟨x,run,cx,vx⟩ := transcript_scalar_g_refines realHash sha256Real (stateAt d{d-1})
    (pureDigest32_spec _) {32+i}#u8 s (by omega)
  simp only [stateAt,transcriptAbsorbKey,transcriptFrame,len,h,
    show (160+({32+i}#u8).val).toUInt8 = {192+i} from rfl,hash{d},hash{d+1},hash{d+2},hash{d+3}] at run vx
  have eq : pairedCoin d{d+1} d{d+2} = absG Poly.{name} :=
    decic_eq (by decide +kernel) (by decide +kernel)
  rw [inject cx (can.pair {i}) (vx.trans eq)] at run
  exact run
#print axioms fold_step{i}""")
    yield "Folding14", "\n".join(code) + END


if __name__ == "__main__":
    emit(source())
