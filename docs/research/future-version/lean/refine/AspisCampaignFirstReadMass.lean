import AspisCampaignFirstRead

set_option autoImplicit false
noncomputable section
namespace AspisCampaign.FirstRead
open FS FS2
open AspisV8R19.MemoizedProgramLaw AspisV8R19.AdaptiveFirstReadLaw
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisR1
attribute [local instance] Classical.propDecidable

/-- Exact fiber size, without enumerating either finite universe. -/
def residueEquiv (B n : Nat) (hn : 0 < n) (r : Fin n) (hr : r.val < B) :
    Fin ((B-1-r.val)/n+1) ≃ {x : Fin B // x.val % n = r.val} where
  toFun k := ⟨⟨r.val+n*k.val, by
    have hk : k.val ≤ (B-1-r.val)/n := by omega
    have hb := (Nat.mul_le_mul_left n hk).trans (Nat.mul_div_le (B-1-r.val) n)
    omega⟩, by simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt r.isLt]⟩
  invFun x := ⟨(x.val.val-r.val)/n, by
    have hx : x.val.val ≤ B-1 := by omega
    have hb := Nat.div_le_div_right (c:=n) (Nat.sub_le_sub_right hx r.val)
    omega⟩
  left_inv k := by
    apply Fin.ext
    simp only
    rw [Nat.add_sub_cancel_left]
    exact Nat.mul_div_cancel_left k.val hn
  right_inv x := by
    apply Subtype.ext
    apply Fin.ext
    simp only
    have hh := Nat.mod_add_div x.val.val n
    rw [x.property] at hh
    have hs : x.val.val-r.val = n*(x.val.val/n) := by omega
    rw [hs, Nat.mul_div_cancel_left _ hn]
    omega

/-- An exact one-answer atom of the modulo sampler. No ideal-uniform
assumption and no enumeration of concrete byte states. -/
theorem encoded_atom_exact {A E : Type} [Fintype A] [Fintype E]
    {B n : Nat} (hn : 0 < n) (input : A ≃ Fin B) (output : Fin n ≃ E)
    (y : E) (hr : (output.symm y).val < B) :
    mean (fun a => indicator (output (R0C.ModuloCounting.reduce hn (input a)) = y)) =
      (((B-1-(output.symm y).val)/n+1 : Nat) : ℚ) / B := by
  rw [R0C.Counting.mean_indicator_card]
  have hcard : Fintype.card A = B := (Fintype.card_congr input).trans (Fintype.card_fin B)
  rw [hcard]
  congr 1
  have he : {a : A // output (R0C.ModuloCounting.reduce hn (input a)) = y} ≃
      {x : Fin B // x.val % n = (output.symm y).val} :=
    input.subtypeEquiv (fun a => by
      rw [output.apply_eq_iff_eq_symm_apply]
      exact Fin.ext_iff)
  rw [Fintype.card_congr he, ← Fintype.card_congr (residueEquiv B n hn (output.symm y) hr), Fintype.card_fin]

/-- The exact bad challenge atom of the malformed row-25 interpretation.
It is NOT the probability of campaign extraction failure. -/
def circleAtom : ℚ :=
  (((256^32-1-(R0P.SemSource.qm31Rank.symm R0P.SemSource.circleFallbackParameter1).val)
      /(AspisV8R15.ExactTowerBase.P^4)+1 : Nat) : ℚ)/(256^32)

theorem row25_mass_exact (P : LiteralTranscript.Prefix) (hP : P.round = 25)
    (T : Bytes → Option State) (x : State) :
    mean (fun b : State => indicator (AspisCharge40.classifier40 AspisOneTx.decodePairS
      P (.payload current) T (TranscriptView.Value.ordinary (p.σ 25 b),x))) = circleAtom := by
  rw [mean_congr (fun b => indicator_iff (row25_bad P hP T b x))]
  unfold R0P.SemSource.qm31Sample
  apply encoded_atom_exact (by norm_num [AspisV8R15.ExactTowerBase.P])
    R0C.ModuloField.blockRank R0P.SemSource.qm31Rank R0P.SemSource.circleFallbackParameter1
  have hh := (R0P.SemSource.qm31Rank.symm R0P.SemSource.circleFallbackParameter1).isLt
  have hb : AspisV8R15.ExactTowerBase.P^4 ≤ 256^32 := by norm_num [AspisV8R15.ExactTowerBase.P]
  exact hh.trans_le hb

theorem circleAtom_ge : 1/(2:ℚ)^124 ≤ circleAtom := by
  let r := (R0P.SemSource.qm31Rank.symm R0P.SemSource.circleFallbackParameter1).val
  have hr : r < AspisV8R15.ExactTowerBase.P^4 :=
    (R0P.SemSource.qm31Rank.symm R0P.SemSource.circleFallbackParameter1).isLt
  have hn : 0 < AspisV8R15.ExactTowerBase.P^4 := by norm_num [AspisV8R15.ExactTowerBase.P]
  have hm : (2^132-1)*AspisV8R15.ExactTowerBase.P^4 ≤ 256^32-1-r := by
    norm_num [AspisV8R15.ExactTowerBase.P] at hr ⊢
    omega
  have hd := (Nat.le_div_iff_mul_le hn).2 hm
  have hc : 2^132 ≤ (256^32-1-r)/AspisV8R15.ExactTowerBase.P^4+1 := by omega
  have hq : ((2^132 : Nat) : ℚ) ≤
      (((256^32-1-r)/AspisV8R15.ExactTowerBase.P^4+1 : Nat) : ℚ) := by exact_mod_cast hc
  have hdivide := div_le_div_of_nonneg_right hq (by positivity : (0:ℚ) ≤ 256^32)
  unfold circleAtom
  norm_num [AspisV8R15.ExactTowerBase.P, r] at hdivide ⊢
  exact hdivide

#print axioms circleAtom_ge
#print axioms residueEquiv
#print axioms encoded_atom_exact
#print axioms row25_mass_exact
end AspisCampaign.FirstRead
end
