import TraceReadsP
import TraceValueCoverageS5Core
import TraceCopyCoverageP
/- Pass 36 pivot port of lean/TraceCoverage.lean (sha256 eb3e22ee33a82a9a): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Selected semantic dependence of the existing wrapper at Boolean rows.
All selectors and accesses here are functions of public arguments. -/
noncomputable section
namespace PTOP.TraceCoverageP
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot LinkModel LinkModelPivot TraceModelP TraceReadsP
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
attribute [local instance] Classical.propDecidable Classical.decEq
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSimpArgs false
variable {F : Type} [Field F]

def Agree (b : Fin 1024) (U V : Fin 3 → Fin 17 → F) : Prop :=
  ∀ (p : Fin 3) (l : Fin 16), SelectedAt b.val p l.val → U p ⟨l.val,by omega⟩ = V p ⟨l.val,by omega⟩

theorem selected_row (b : Fin 1024) (p : Fin 3) (l : Fin 16)
    (h : SelectedAt b.val p l.val) : ReadSel (physicalRow b) p l := ⟨b,rfl,h⟩

theorem early_z (b : Fin 1024) (h : b.val<912 ∧ b.val%16≤12) (l : Fin 16) :
    SelectedAt b.val 0 l.val := by simp only [SelectedAt,ite_true]; exact Or.inl h

theorem early_succ (b : Fin 1024) (h : b.val<912 ∧ b.val%16≤10) (l : Fin 16) :
    SelectedAt b.val 1 l.val := by simp only [SelectedAt]; exact Or.inl h

theorem early_xor (b : Fin 1024) (h : b.val<912 ∧ b.val%16=0) (l : Fin 16) :
    SelectedAt b.val 2 l.val := by simp only [SelectedAt]; exact Or.inl h

theorem z_agree (b : Fin 1024) (U V : Fin 3 → Fin 17 → F) (h : Agree b U V)
    (hz : ∀ l : Fin 16, SelectedAt b.val 0 l.val) : (openings U).z=(openings V).z := by
  funext l; exact h 0 l (hz l)

theorem succ_agree (b : Fin 1024) (U V : Fin 3 → Fin 17 → F) (h : Agree b U V)
    (hz : ∀ l : Fin 16, SelectedAt b.val 1 l.val) : (openings U).succ=(openings V).succ := by
  funext l; exact h 1 l (hz l)

theorem xor_agree (b : Fin 1024) (U V : Fin 3 → Fin 17 → F) (h : Agree b U V)
    (hz : ∀ l : Fin 16, SelectedAt b.val 2 l.val) : (openings U).xor12=(openings V).xor12 := by
  funext l; exact h 2 l (hz l)

/-- Every one of the four packing groups uses this scalar congruence.
The XOR opening is used only under the leading selector. -/
theorem poseidon_reads (b : Fin 1024) (U V : Fin 3 → Fin 17 → F)
    (h : Agree b U V) (l : Fin 16) :
    R0P.poseidonScalarResidual (openings U)
      (R0P.g2SumHigh (R0P.rowSel b) 0 57 (by omega)) (R0P.g2Low (R0P.rowSel b)) l =
    R0P.poseidonScalarResidual (openings V)
      (R0P.g2SumHigh (R0P.rowSel b) 0 57 (by omega)) (R0P.g2Low (R0P.rowSel b)) l := by
  by_cases hb : b.val<912
  · by_cases hl : b.val%16≤10
    · have hz := z_agree b U V h (early_z b ⟨hb,by omega⟩)
      have hs := succ_agree b U V h (early_succ b ⟨hb,hl⟩)
      by_cases h0 : b.val%16=0
      · have hx := xor_agree b U V h (early_xor b ⟨hb,h0⟩)
        simp only [R0P.poseidonScalarResidual,hz,hs,hx]
      · simp only [R0P.poseidonScalarResidual,hz,hs,R0P.g2_low_row,Fin.val_zero,
          if_neg (show ¬ 0=b.val%16 from Ne.symm h0),zero_mul,zero_add]
    · have hlow : ∀ (i : ℕ) (_hi : i<11), R0P.g2Low (R0P.rowSel (K:=F) b) ⟨i,by omega⟩=0 := by
        intro i hi; rw [R0P.g2_low_row]; exact if_neg (by change ¬i=b.val%16; omega)
      have h0 : R0P.g2Low (R0P.rowSel (K:=F) b) 0=0 := hlow 0 (by omega)
      have h1 : R0P.g2Low (R0P.rowSel (K:=F) b) 1=0 := hlow 1 (by omega)
      have h9 : R0P.g2Low (R0P.rowSel (K:=F) b) 9=0 := hlow 9 (by omega)
      have h10 : R0P.g2Low (R0P.rowSel (K:=F) b) 10=0 := hlow 10 (by omega)
      simp only [R0P.poseidonScalarResidual,h0,h1,h9,h10,
        List.foldl_cons,List.foldl_nil,zero_add,add_zero,zero_mul,sub_self,mul_zero]
      have hi : (List.ofFn (fun i : Fin 7 => R0P.g2Low (R0P.rowSel (K:=F) b)
          ⟨i.val+2,by omega⟩)).foldl (·+·) 0=0 := by
        have he : (fun i : Fin 7 => R0P.g2Low (R0P.rowSel (K:=F) b) ⟨i.val+2,by omega⟩) = fun _ => 0 := by
          funext i; exact hlow (i.val+2) (by omega)
        rw [he,R0P.g2_fold_add]; simp
      rw [hi]; simp only [h0,h1,h9,h10,zero_mul,zero_add,add_zero]
  · rw [R0P.g2_sum_high_row,if_neg (by omega)]
    simp only [R0P.poseidonScalarResidual,zero_mul]

/-- Schedule reads are unshifted, on local rows zero and twelve, in blocks<57. -/
theorem schedule_reads (pub : R0P.Public F) (b : Fin 1024)
    (U V : Fin 3 → Fin 17 → F) (h : Agree b U V) :
    R0P.scheduleFamily.residuals pub (openings U) (R0P.rowSel b) =
    R0P.scheduleFamily.residuals pub (openings V) (R0P.rowSel b) := by
  change List.ofFn (R0P.scheduleInitial pub.variant (openings U) (R0P.rowSel b)) ++
      List.ofFn (R0P.scheduleAbsorption pub.variant (openings U) (R0P.rowSel b)) = _
  have hi (l : Fin 16) : R0P.scheduleInitial pub.variant (openings U) (R0P.rowSel b) l =
      R0P.scheduleInitial pub.variant (openings V) (R0P.rowSel b) l := by
    by_cases hb : b.val<912
    · by_cases hl : b.val%16≤12
      · have hz := z_agree b U V h (early_z b ⟨hb,hl⟩)
        dsimp only [R0P.scheduleInitial]; rw [hz]
      · have h0 : R0P.g2Low (R0P.rowSel (K:=F) b) 0=0 := by rw [R0P.g2_low_row,if_neg (by omega)]
        dsimp only [R0P.scheduleInitial]
        simp only [h0,zero_mul,zero_add,sub_zero,ite_self]
    · have hh (n : ℕ) (hn : n<57) : R0P.g2High (R0P.rowSel (K:=F) b) ⟨n,by omega⟩=0 := by
        rw [R0P.g2_high_row]; exact if_neg (by change ¬n=b.val/16; omega)
      have hn : R0P.scheduleNodes (R0P.rowSel (K:=F) b)=0 := by
        rw [R0P.schedule_nodes_row,if_neg (by omega),if_neg (by omega),add_zero]
      have hh0 : R0P.g2High (R0P.rowSel (K:=F) b) 0=0 := hh 0 (by omega)
      have hh1 : R0P.g2High (R0P.rowSel (K:=F) b) 1=0 := hh 1 (by omega)
      have hh2 : R0P.g2High (R0P.rowSel (K:=F) b) 2=0 := hh 2 (by omega)
      have hh3 : R0P.g2High (R0P.rowSel (K:=F) b) 3=0 := hh 3 (by omega)
      have hh25 : R0P.g2High (R0P.rowSel (K:=F) b) 25=0 := hh 25 (by omega)
      have hh26 : R0P.g2High (R0P.rowSel (K:=F) b) 26=0 := hh 26 (by omega)
      have hh27 : R0P.g2High (R0P.rowSel (K:=F) b) 27=0 := hh 27 (by omega)
      have hh28 : R0P.g2High (R0P.rowSel (K:=F) b) 28=0 := hh 28 (by omega)
      have hh29 : R0P.g2High (R0P.rowSel (K:=F) b) 29=0 := hh 29 (by omega)
      have hh30 : R0P.g2High (R0P.rowSel (K:=F) b) 30=0 := hh 30 (by omega)
      have hh31 : R0P.g2High (R0P.rowSel (K:=F) b) 31=0 := hh 31 (by omega)
      have hh32 : R0P.g2High (R0P.rowSel (K:=F) b) 32=0 := hh 32 (by omega)
      dsimp only [R0P.scheduleInitial]
      simp only [hh0,hh1,hh25,hh27,
        hh28,hh29,hh30,hn]
      cases hv : pub.variant <;> simp only [R0P.scheduleVariantSelectors,hv,
        zero_add,add_zero,mul_zero,zero_mul,sub_zero,ite_self]
  have ha (l : Fin 16) : R0P.scheduleAbsorption pub.variant (openings U) (R0P.rowSel b) l =
      R0P.scheduleAbsorption pub.variant (openings V) (R0P.rowSel b) l := by
    by_cases hb : b.val<912
    · by_cases hl : b.val%16≤12
      · have hz := z_agree b U V h (early_z b ⟨hb,hl⟩)
        dsimp only [R0P.scheduleAbsorption]; rw [hz]
      · have h12 : R0P.g2Low (R0P.rowSel (K:=F) b) 12=0 := by rw [R0P.g2_low_row,if_neg (by omega)]
        dsimp only [R0P.scheduleAbsorption,R0P.scheduleAbsorptionLiteral]
        simp only [h12,zero_mul]
    · have hh (n : ℕ) (hn : n<57) : R0P.g2High (R0P.rowSel (K:=F) b) ⟨n,by omega⟩=0 := by
        rw [R0P.g2_high_row]; exact if_neg (by change ¬n=b.val/16; omega)
      have hn : R0P.scheduleNodes (R0P.rowSel (K:=F) b)=0 := by
        rw [R0P.schedule_nodes_row,if_neg (by omega),if_neg (by omega),add_zero]
      have hh0 : R0P.g2High (R0P.rowSel (K:=F) b) 0=0 := hh 0 (by omega)
      have hh1 : R0P.g2High (R0P.rowSel (K:=F) b) 1=0 := hh 1 (by omega)
      have hh2 : R0P.g2High (R0P.rowSel (K:=F) b) 2=0 := hh 2 (by omega)
      have hh3 : R0P.g2High (R0P.rowSel (K:=F) b) 3=0 := hh 3 (by omega)
      have hh25 : R0P.g2High (R0P.rowSel (K:=F) b) 25=0 := hh 25 (by omega)
      have hh26 : R0P.g2High (R0P.rowSel (K:=F) b) 26=0 := hh 26 (by omega)
      have hh27 : R0P.g2High (R0P.rowSel (K:=F) b) 27=0 := hh 27 (by omega)
      have hh28 : R0P.g2High (R0P.rowSel (K:=F) b) 28=0 := hh 28 (by omega)
      have hh29 : R0P.g2High (R0P.rowSel (K:=F) b) 29=0 := hh 29 (by omega)
      have hh30 : R0P.g2High (R0P.rowSel (K:=F) b) 30=0 := hh 30 (by omega)
      have hh31 : R0P.g2High (R0P.rowSel (K:=F) b) 31=0 := hh 31 (by omega)
      have hh32 : R0P.g2High (R0P.rowSel (K:=F) b) 32=0 := hh 32 (by omega)
      dsimp only [R0P.scheduleAbsorption,R0P.scheduleAbsorptionLiteral]
      simp only [hh0,hh1,hh2,hh3,
        hh25,hh26,hh27,hh28,
        hh29,hh30,hh31,hh32,hn]
      cases hv : pub.variant <;> simp only [R0P.scheduleVariantSelectors,hv,
        zero_add,add_zero,mul_zero,zero_mul,ite_self]
  rw [funext hi,funext ha]
  rfl

/-- A range row reads precisely lanes 0..10 at each of the three points. -/
theorem valueRange_congr (o v : R0P.Openings F)
    (hz : ∀ l : Fin 16, l.val≤10 → o.z l=v.z l)
    (hs : ∀ l : Fin 16, l.val≤10 → o.succ l=v.succ l)
    (hx : ∀ l : Fin 16, l.val≤10 → o.xor12 l=v.xor12 l) :
    R0P.valueRange o=R0P.valueRange v := by
  have hb (f g : Fin 16 → F) (h : ∀ l : Fin 16, l.val≤10 → f l=g l) :
      (fun l : Fin 10 => f (l.castAdd 6)^2-f (l.castAdd 6)) =
      (fun l : Fin 10 => g (l.castAdd 6)^2-g (l.castAdd 6)) := by
    funext l; rw [h _ (by exact Nat.le_of_lt l.isLt)]
  have hr (f g : Fin 16 → F) (h : ∀ l : Fin 16, l.val≤10 → f l=g l) :
      R0P.valueReconstruct10 f=R0P.valueReconstruct10 g := by
    simp only [R0P.value_reconstruct10_eq,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide)]
  simp only [R0P.valueRange,hb _ _ hz,hb _ _ hs,hb _ _ hx,
    hr _ _ hz,hr _ _ hs,hr _ _ hx,hz 10 (by decide),hs 10 (by decide),hx 10 (by decide)]

theorem value_reads (pub : R0P.Public F) (b : Fin 1024)
    (U V : Fin 3 → Fin 17 → F) (h : Agree b U V) :
    R0P.valueFamily.residuals pub (openings U) (R0P.rowSel b) =
    R0P.valueFamily.residuals pub (openings V) (R0P.rowSel b) := by
  have he (hb : b=1008 ∨ b=1010 ∨ b=1012) (p : Fin 3) (l : Fin 16) (hl : l.val≤10) :
      U p ⟨l.val,by omega⟩=V p ⟨l.val,by omega⟩ := by
    apply h p l
    rcases hb with rfl | rfl | rfl <;> fin_cases p <;> norm_num [SelectedAt] <;> omega
  have hr : ((0+R0P.rowSel (K:=F) b 1008)+R0P.rowSel b 1010)+R0P.rowSel b 1012 = 0 ∨
      b=1008 ∨ b=1010 ∨ b=1012 := by
    by_cases hb : b=1008 ∨ b=1010 ∨ b=1012
    · exact Or.inr hb
    · left; simp only [R0P.rowSel,if_neg (by tauto : ¬ (1008:Fin 1024)=b),
        if_neg (by tauto : ¬ (1010:Fin 1024)=b),if_neg (by tauto : ¬ (1012:Fin 1024)=b),zero_add]
  have wrange (j : Fin 33) :
      (((0+R0P.rowSel (K:=F) b 1008)+R0P.rowSel b 1010)+R0P.rowSel b 1012) *
        (R0P.valueRange (openings U)).getD j 0 =
      (((0+R0P.rowSel (K:=F) b 1008)+R0P.rowSel b 1010)+R0P.rowSel b 1012) *
        (R0P.valueRange (openings V)).getD j 0 := by
    rcases hr with hr | hr
    · simp only [hr,zero_mul]
    · rw [valueRange_congr (openings U) (openings V) (he hr 0) (he hr 1) (he hr 2)]
  have wpartial (j : Fin 33) :
      R0P.rowSel (K:=F) b 1014 * (R0P.feePartialRange (openings U)).getD j 0 =
      R0P.rowSel (K:=F) b 1014 * (R0P.feePartialRange (openings V)).getD j 0 := by
    by_cases hb : b=1014
    · subst b
      have hz (l : Fin 16) (hl : l.val<13) : (openings U).z l=(openings V).z l := by
        apply h 0 l; norm_num [SelectedAt] <;> omega
      have hs (l : Fin 16) (_hl : 2≤l.val) : (openings U).succ l=(openings V).succ l := by
        apply h 1 l; norm_num [SelectedAt] <;> omega
      have hx (l : Fin 16) (hl : 10≤l.val) : (openings U).xor12 l=(openings V).xor12 l := by
        apply h 2 l; norm_num [SelectedAt] <;> omega
      rw [TraceValueCoverageS5Core.feePartialRange_congr (openings U) (openings V) hz hs hx]
    · rw [R0P.rowSel_ne b 1014 (Ne.symm hb),zero_mul,zero_mul]
  have wc :
      [R0P.rowSel b 1014*((openings U).z 0-(openings U).z 1-(openings U).z 2),
       R0P.rowSel b 1014*((openings U).succ 0-(openings U).succ 1-(pub.fee_amount.val : F))] =
      [R0P.rowSel b 1014*((openings V).z 0-(openings V).z 1-(openings V).z 2),
       R0P.rowSel b 1014*((openings V).succ 0-(openings V).succ 1-(pub.fee_amount.val : F))] := by
    by_cases hb : b=1014
    · subst b
      have he (p : Fin 3) (l : Fin 16) (hl : (p=0 ∧ l.val<3) ∨ (p=1 ∧ l.val<2)) :
          U p ⟨l.val,by omega⟩=V p ⟨l.val,by omega⟩ := by
        apply h; rcases hl with ⟨rfl,hl⟩ | ⟨rfl,hl⟩ <;> norm_num [SelectedAt] <;> omega
      simp only [openings,he 0 0 (Or.inl ⟨rfl,by decide⟩),
        he 0 1 (Or.inl ⟨rfl,by decide⟩),he 0 2 (Or.inl ⟨rfl,by decide⟩),
        he 1 0 (Or.inr ⟨rfl,by decide⟩),he 1 1 (Or.inr ⟨rfl,by decide⟩)]
    · rw [R0P.rowSel_ne b 1014 (Ne.symm hb)]; simp only [zero_mul]
  dsimp only [R0P.valueFamily]
  norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Nat.reduceMul,Nat.reduceAdd]
  apply congrArg₂ List.append
  · apply congrArg List.ofFn
    funext j
    exact congrArg₂ (· + ·) (wrange j) (wpartial j)
  · exact wc

/-- The path selector activates unshifted lanes 0..8 and successor lanes 0..15. -/
theorem path_access (b : Fin 1024) (hb : R0P.PathRow b) (p : Fin 3) (l : Fin 16)
    (hp : (p=0 ∧ l.val≤8) ∨ p=1) : SelectedAt b.val p l.val := by
  rcases hp with ⟨rfl,hl⟩ | rfl
  all_goals norm_num [SelectedAt]
  all_goals unfold R0P.PathRow at hb
  all_goals omega

theorem path_reads (pub : R0P.Public F) (b : Fin 1024)
    (U V : Fin 3 → Fin 17 → F) (h : Agree b U V) :
    R0P.pathFamily.residuals pub (openings U) (R0P.rowSel b) =
    R0P.pathFamily.residuals pub (openings V) (R0P.rowSel b) := by
  change R0P.pathLanes _ _=R0P.pathLanes _ _
  rw [R0P.path_selector_row]
  by_cases hb : R0P.PathRow b
  · rw [if_pos hb]
    have hs := succ_agree b U V h (fun l => path_access b hb 1 l (Or.inr rfl))
    have hz (l : Fin 16) (hl : l.val≤8) : (openings U).z l=(openings V).z l :=
      h 0 l (path_access b hb 0 l (Or.inl ⟨rfl,hl⟩))
    simp only [R0P.pathLanes,hs,hz 0 (by decide)]
    congr 2
    all_goals first | apply congrArg List.ofFn | skip
    all_goals funext i
    all_goals rw [hz _ (by have := i.isLt; change i.val+1≤8; omega)]
  · rw [if_neg hb]
    simp only [R0P.pathLanes,zero_mul]

/-- Weighted selector congruence; the cell is relevant only at its selector row. -/
theorem weighted_cell (b d : Fin 1024) (U V : Fin 3 → Fin 17 → F)
    (h : Agree b U V) (p : Fin 3) (l : Fin 16) (v : F)
    (hd : SelectedAt d.val p l.val) :
    R0P.rowSel b d*(U p ⟨l.val,by omega⟩-v) =
    R0P.rowSel b d*(V p ⟨l.val,by omega⟩-v) := by
  by_cases he : d=b
  · subst d; rw [h p l hd]
  · rw [R0P.rowSel_ne b d he,zero_mul,zero_mul]

theorem occupancy_reads (pub : R0P.Public F) (b : Fin 1024)
    (U V : Fin 3 → Fin 17 → F) (h : Agree b U V) :
    R0P.occupancyFamily.residuals pub (openings U) (R0P.rowSel b) =
    R0P.occupancyFamily.residuals pub (openings V) (R0P.rowSel b) := by
  have main (input output : F) (he : ∀ l : Fin 16, l.val<10 → (openings U).z l=(openings V).z l)
      (h10 : input*((openings U).z 10*(1-(openings U).z 0)) =
        input*((openings V).z 10*(1-(openings V).z 0))) :
      R0P.occupancyLanesLiteral input output (R0P.occupancyExpected pub.variant) (openings U).z =
      R0P.occupancyLanesLiteral input output (R0P.occupancyExpected pub.variant) (openings V).z := by
    rw [he 0 (by decide)] at h10
    simp only [R0P.occupancyLanesLiteral,he 0 (by decide),he 1 (by decide),he 9 (by decide),h10]
    congr 2
    apply congrArg List.ofFn
    funext l
    rw [he _ (by have := l.isLt; change 2+l.val<10; omega)]
  change R0P.occupancyLanesLiteral (R0P.rowSel b 1017) (R0P.rowSel b 1018) _ (openings U).z =
    R0P.occupancyLanesLiteral (R0P.rowSel b 1017) (R0P.rowSel b 1018) _ (openings V).z
  by_cases hi : b=1017
  · subst b
    have he (l : Fin 16) (hl : l.val≤10) : (openings U).z l=(openings V).z l :=
      h 0 l (by norm_num [SelectedAt]; exact hl)
    apply main _ _ (fun l hl => he l (by omega))
    rw [he 10 (by decide),he 0 (by decide)]
  · by_cases ho : b=1018
    · subst b
      have he (l : Fin 16) (hl : l.val<10) : (openings U).z l=(openings V).z l :=
        h 0 l (by norm_num [SelectedAt] <;> omega)
      apply main _ _ he
      rw [R0P.rowSel_ne 1018 1017 (by decide),zero_mul,zero_mul]
    · simp only [R0P.occupancyFamily,R0P.occupancyLanesLiteral,
        R0P.rowSel_ne b 1017 (Ne.symm hi),R0P.rowSel_ne b 1018 (Ne.symm ho),zero_add,zero_mul]

theorem asset_reads (pub : R0P.Public F) (b : Fin 1024)
    (U V : Fin 3 → Fin 17 → F) (h : Agree b U V) :
    R0P.assetFamily.residuals pub (openings U) (R0P.rowSel b) =
    R0P.assetFamily.residuals pub (openings V) (R0P.rowSel b) := by
  have h44 := weighted_cell b 44 U V h 0 1 pub.assetId (by norm_num [SelectedAt])
  have h508 := weighted_cell b 508 U V h 0 1 pub.assetId (by norm_num [SelectedAt])
  have h460 := weighted_cell b 460 U V h 0 1 pub.assetId (by norm_num [SelectedAt])
  have h1010 := weighted_cell b 1010 U V h 0 10 (pub.withdrawalAmount.getD 0) (by norm_num [SelectedAt])
  change R0P.assetScalarLanes _ _ _ _ _ _ = R0P.assetScalarLanes _ _ _ _ _ _
  rw [show (2*16+12 : Fin 1024)=44 from rfl,
    show (31*16+12 : Fin 1024)=508 from rfl,show (28*16+12 : Fin 1024)=460 from rfl,
    show (16*63+2 : Fin 1024)=1010 from rfl]
  change R0P.assetScalarLanes _ _ (R0P.rowSel b 44*(U 0 1-pub.assetId))
      (R0P.rowSel b 508*(U 0 1-pub.assetId)) (R0P.rowSel b 460*(U 0 1-pub.assetId))
      (R0P.rowSel b 1010*(U 0 10-pub.withdrawalAmount.getD 0)) = _
  congr 1

theorem digest_access (pub : R0P.Public F) (key : R0P.DigestKey) (l : Fin 8) :
    SelectedAt (R0P.digestRow pub key).val 0 ((R0P.digestStart pub key).val+l.val) := by
  apply early_z (R0P.digestRow pub key) _ ⟨(R0P.digestStart pub key).val+l.val,by
    have := (R0P.digestStart pub key).isLt; have := l.isLt; omega⟩
  have hc := R0P.digest_carry_le pub.nextPairIndex
  cases key <;> simp only [R0P.digestRow,R0P.g2Row]
  all_goals first | (constructor <;> omega) | skip
  split_ifs <;> constructor <;> omega

theorem digest_reads (pub : R0P.Public F) (b : Fin 1024)
    (U V : Fin 3 → Fin 17 → F) (h : Agree b U V) :
    R0P.digestFamily.residuals pub (openings U) (R0P.rowSel b) =
    R0P.digestFamily.residuals pub (openings V) (R0P.rowSel b) := by
  apply congrArg List.ofFn
  funext l
  simp only [R0P.publicDigestLanes,R0P.digest_fold_eq,zero_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  exact weighted_cell b _ U V h 0
    ⟨(R0P.digestStart pub key).val+l.val,by have := (R0P.digestStart pub key).isLt; have := l.isLt; omega⟩
    (R0P.digestTarget pub key l) (digest_access pub key l)

/-- The induction remains symbolic in the list; no registry reduction. -/
theorem foldl_congr {A S : Type} (xs : List A) (f g : S → A → S) (s : S)
    (h : ∀ x∈xs, ∀ a, f a x=g a x) : xs.foldl f s=xs.foldl g s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,List.foldl_cons,h x List.mem_cons_self s]
    exact ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem pattern_reads (b : Fin 1024) (U V : Fin 3 → Fin 17 → F) (h : Agree b U V)
    (p : Fin 14) (lam : F)
    (hc : ∀ l : Fin 16, l.val≤TraceCopyCoverageP.bound p → SelectedAt b.val 0 l.val) :
    R0P.copyPatternValuesLiteral (openings U).z lam p =
    R0P.copyPatternValuesLiteral (openings V).z lam p := by
  dsimp only [R0P.copyPatternValuesLiteral]
  apply foldl_congr
  intro i _ acc
  by_cases hk : (R0P.copyPatterns p).kinds i=1
  · simp only [if_pos hk]
    have he := h 0 ((R0P.copyPatterns p).columns i)
      (hc _ (TraceCopyCoverageP.pattern_bound p i hk))
    change _+_*((U 0 _)+_)=_+_*((V 0 _)+_)
    rw [he]
  · simp only [if_neg hk]

/-- A generic per-endpoint proof: a zero selector erases the pattern;
otherwise the endpoint's certified columns belong to the catalogue. -/
theorem endpoint_reads (b : Fin 1024) (U V : Fin 3 → Fin 17 → F) (h : Agree b U V)
    (e : R0P.CopyEndpoint) (he : TraceCopyCoverageP.EndpointBound e)
    (values weights : Fin 2 → F) (tag : ℕ) (w lam : F) :
    R0P.copyAccumulateEndpoint values weights e tag w
      (R0P.copyPatternValuesLiteral (openings U).z lam) (R0P.copySelectors (R0P.rowSel b)) =
    R0P.copyAccumulateEndpoint values weights e tag w
      (R0P.copyPatternValuesLiteral (openings V).z lam) (R0P.copySelectors (R0P.rowSel b)) := by
  by_cases hb : e.row=b
  · have hp := pattern_reads b U V h e.pattern lam (by intro l hl; rw [← hb]; exact he l hl)
    unfold R0P.copyAccumulateEndpoint
    rw [hp]
  · unfold R0P.copyAccumulateEndpoint
    rw [copy_selector_gate,if_neg hb]
    simp only [zero_mul]

/-- The 136-link registry is consumed only through registry_covered. -/
theorem copy_reads (a : Parameters F) (b : Fin 1024)
    (U V : Fin 3 → Fin 17 → F) (h : Agree b U V) (helper : F) :
    R0P.copyEvaluateWithSelectors (openings U).z helper (R0P.copySelectors (R0P.rowSel b))
      a.lambda a.chi a.pub.nextPairIndex a.pub.variant =
    R0P.copyEvaluateWithSelectors (openings V).z helper (R0P.copySelectors (R0P.rowSel b))
      a.lambda a.chi a.pub.nextPairIndex a.pub.variant := by
  have he : (R0P.copyLinks.foldl (fun (row : R0P.CopyRowExtension F) link =>
      let weight := R0P.copyLinkWeight link a.pub.nextPairIndex a.pub.variant
      let p := R0P.copyAccumulateEndpoint row.producerValues row.producerWeights link.producer link.tag weight
        (R0P.copyPatternValuesLiteral (openings U).z a.lambda) (R0P.copySelectors (R0P.rowSel b))
      let c := R0P.copyAccumulateEndpoint row.consumerValues row.consumerWeights link.consumer link.tag weight
        (R0P.copyPatternValuesLiteral (openings U).z a.lambda) (R0P.copySelectors (R0P.rowSel b))
      ⟨p.1,p.2,c.1,c.2⟩) ⟨0,0,0,0⟩) =
      (R0P.copyLinks.foldl (fun (row : R0P.CopyRowExtension F) link =>
      let weight := R0P.copyLinkWeight link a.pub.nextPairIndex a.pub.variant
      let p := R0P.copyAccumulateEndpoint row.producerValues row.producerWeights link.producer link.tag weight
        (R0P.copyPatternValuesLiteral (openings V).z a.lambda) (R0P.copySelectors (R0P.rowSel b))
      let c := R0P.copyAccumulateEndpoint row.consumerValues row.consumerWeights link.consumer link.tag weight
        (R0P.copyPatternValuesLiteral (openings V).z a.lambda) (R0P.copySelectors (R0P.rowSel b))
      ⟨p.1,p.2,c.1,c.2⟩) ⟨0,0,0,0⟩) := by
    apply foldl_congr
    intro link hl row
    obtain ⟨hp,hc⟩ := TraceCopyCoverageP.registry_covered link hl
    dsimp only
    rw [endpoint_reads b U V h link.producer hp,endpoint_reads b U V h link.consumer hc]
  exact congrArg (fun row =>
    (R0P.copyActiveLiteral (R0P.copySelectors (R0P.rowSel b)) * R0P.copyResidual row helper a.chi,
      R0P.copyActiveLiteral (R0P.copySelectors (R0P.rowSel b)))) he

theorem semantic_reads (pub : R0P.Public F) (b : Fin 1024)
    (U V : Fin 3 → Fin 17 → F) (h : Agree b U V) (i : ℕ) :
    R0P.SemSource.scalarLaneAt pub (openings U) (R0P.rowSel b) i =
    R0P.SemSource.scalarLaneAt pub (openings V) (R0P.rowSel b) i := by
  simp only [R0P.SemSource.scalarLaneAt,schedule_reads pub b U V h,
    occupancy_reads pub b U V h,path_reads pub b U V h,value_reads pub b U V h,
    digest_reads pub b U V h,asset_reads pub b U V h]

/-- All four Poseidon and all twenty-four semantic packing groups. -/
theorem composition_reads (a : Parameters F) (b : Fin 1024)
    (U V : Fin 3 → Fin 17 → F) (h : Agree b U V) (helper : F) :
    composition a U (MaskValidity2.point (physicalRow b)) helper =
    composition a V (MaskValidity2.point (physicalRow b)) helper := by
  have hp : (fun g : Fin 4 => R0P.poseidonPackingFormula a.packingI a.packingU
      (fun k : Fin 4 => R0P.poseidonScalarResidual (openings U)
        (R0P.g2SumHigh (R0P.rowSel b) 0 57 (by omega)) ((R0P.copySelectors (R0P.rowSel b)).low)
          ⟨4*g.val+k.val,by omega⟩)) =
      (fun g : Fin 4 => R0P.poseidonPackingFormula a.packingI a.packingU
      (fun k : Fin 4 => R0P.poseidonScalarResidual (openings V)
        (R0P.g2SumHigh (R0P.rowSel b) 0 57 (by omega)) ((R0P.copySelectors (R0P.rowSel b)).low)
          ⟨4*g.val+k.val,by omega⟩)) := by
    funext g; apply congrArg (R0P.poseidonPackingFormula a.packingI a.packingU)
    funext k; exact poseidon_reads b U V h _
  have hs : (fun g : Fin 24 => R0P.poseidonPackingFormula a.packingI a.packingU
      (fun k : Fin 4 => R0P.SemSource.scalarLaneAt a.pub (openings U) (R0P.rowSel b)
        (4*g.val+k.val))) =
      (fun g : Fin 24 => R0P.poseidonPackingFormula a.packingI a.packingU
      (fun k : Fin 4 => R0P.SemSource.scalarLaneAt a.pub (openings V) (R0P.rowSel b)
        (4*g.val+k.val))) := by
    funext g; apply congrArg (R0P.poseidonPackingFormula a.packingI a.packingU)
    funext k; exact semantic_reads a.pub b U V h _
  have hsel : R0P.copySelectorRow (R0P.copySelectors (R0P.rowSel (K:=F) b))=R0P.rowSel b := by
    funext d; exact copy_selector_gate b d
  dsimp only [composition,selectors]
  rw [selector_point,hsel]
  change (List.ofFn _ ++ List.ofFn _).foldr _ _ = _
  rw [hp,hs,copy_reads a b U V h helper]

/-- Catalogue coverage, with no shape or witness premise. Helper agreement
is needed only at the unshifted lane-26 opening. -/
theorem terminal_reads (a : Parameters F) (b : Fin 1024)
    (U V : Fin 3 → Fin 17 → F)
    (h : ∀ p l, ReadSel (physicalRow b) p l → U p ⟨l.val,by omega⟩=V p ⟨l.val,by omega⟩)
    (hh : U 0 16=V 0 16) :
    terminal a U (MaskValidity2.point (physicalRow b)) () =
    terminal a V (MaskValidity2.point (physicalRow b)) () := by
  have he : Agree b U V := fun p l hl => h p l (selected_row b p l hl)
  unfold terminal
  rw [hh,composition_reads a b U V he]

theorem catalogue_coverage (a : Parameters F) : CatalogueCoveragePending a := by
  intro U b helper
  apply composition_reads
  intro p l hl
  simp only [show l.val<16 from l.isLt,dif_pos,if_pos (selected_row b p l hl)]

variable {E Ch : Type} [Field E] (c : Public F E Ch 10 64 22)

theorem true_read_support (h : SelectedShape pivot c) :
    ConcreteSources2.PublicReadSupport c (elig pivot c) (depR pivot c) ReadSel := publicReadSupport pivot c h

/-- The common row-selector rule for the semantic packing groups. -/
theorem row_selector_access (b d : Fin 1024) (p : Fin 3) (l : Fin 16)
    (hd : SelectedAt d.val p l.val) (hg : R0P.rowSel (K:=F) b d≠0) :
    ReadSel (physicalRow b) p l := by
  by_cases he : d=b
  · subst d; exact selected_row b p l hd
  · exact (hg (R0P.rowSel_ne b d he)).elim

/-- Each Poseidon packing-group input is gated by the block selector and
its low-row selector. XOR is needed only at low row zero. -/
theorem poseidon_selector_access (b : Fin 1024) (k : Fin 11) (p : Fin 3) (l : Fin 16)
    (hp : p=0 ∨ p=1 ∨ (p=2 ∧ k.val=0))
    (hg : R0P.g2SumHigh (R0P.rowSel (K:=F) b) 0 57 (by omega) *
      R0P.g2Low (R0P.rowSel b) ⟨k.val,by omega⟩≠0) : ReadSel (physicalRow b) p l := by
  rw [R0P.g2_sum_high_row,R0P.g2_low_row] at hg
  simp only [Fin.val_mk] at hg
  split_ifs at hg with hh hl <;> simp only [zero_mul,mul_zero,one_mul] at hg
  · apply selected_row
    rcases hp with rfl | rfl | ⟨rfl,hk⟩
    · exact early_z b ⟨by omega,by have := k.isLt; omega⟩ l
    · exact early_succ b ⟨by omega,by have := k.isLt; omega⟩ l
    · exact early_xor b ⟨by omega,by omega⟩ l
  all_goals contradiction

/-- Initial/absorption schedule gates have low row zero/twelve and high<57. -/
theorem schedule_selector_access (b : Fin 1024) (j : Fin 57) (k : Fin 16) (l : Fin 16)
    (hk : k=0 ∨ k=12)
    (hg : R0P.g2High (R0P.rowSel (K:=F) b) ⟨j.val,by omega⟩ * R0P.g2Low (R0P.rowSel b) k≠0) :
    ReadSel (physicalRow b) 0 l := by
  rw [R0P.g2_high_row,R0P.g2_low_row] at hg
  simp only [Fin.val_mk] at hg
  split_ifs at hg with hh hl <;> simp only [zero_mul,mul_zero,one_mul] at hg
  · apply selected_row; apply early_z
    constructor
    · have := j.isLt; omega
    · rcases hk with rfl | rfl <;> norm_num at hl <;> omega
  all_goals contradiction

theorem path_selector_access (b : Fin 1024) (p : Fin 3) (l : Fin 16)
    (hp : (p=0 ∧ l.val≤8) ∨ p=1) (hg : R0P.pathSelector (R0P.rowSel (K:=F) b)≠0) :
    ReadSel (physicalRow b) p l := by
  rw [R0P.path_selector_row] at hg
  by_cases hb : R0P.PathRow b
  · exact selected_row b p l (path_access b hb p l hp)
  · exact (hg (if_neg hb)).elim

theorem value_selector_access (b d : Fin 1024) (p : Fin 3) (l : Fin 16)
    (hd : d=1008 ∨ d=1010 ∨ d=1012) (hl : l.val≤10)
    (hg : R0P.rowSel (K:=F) b d≠0) : ReadSel (physicalRow b) p l := by
  apply row_selector_access (F:=F) b d p l _ hg
  rcases hd with rfl | rfl | rfl <;> fin_cases p <;> norm_num [SelectedAt] <;> omega

theorem conservation_selector_access (b : Fin 1024) (p : Fin 3) (l : Fin 16)
    (hp : (p=0 ∧ l.val<3) ∨ (p=1 ∧ l.val<2))
    (hg : R0P.rowSel (K:=F) b 1014≠0) : ReadSel (physicalRow b) p l := by
  apply row_selector_access (F:=F) b 1014 p l _ hg
  rcases hp with ⟨rfl,hl⟩ | ⟨rfl,hl⟩ <;> norm_num [SelectedAt] <;> omega

theorem occupancy_selector_access (b d : Fin 1024) (l : Fin 16)
    (hd : (d=1017 ∧ l.val≤10) ∨ (d=1018 ∧ l.val<10))
    (hg : R0P.rowSel (K:=F) b d≠0) : ReadSel (physicalRow b) 0 l := by
  apply row_selector_access (F:=F) b d 0 l _ hg
  rcases hd with ⟨rfl,hl⟩ | ⟨rfl,hl⟩ <;> norm_num [SelectedAt] <;> omega

theorem digest_selector_access (pub : R0P.Public F) (b : Fin 1024) (key : R0P.DigestKey) (l : Fin 8)
    (hg : R0P.rowSel (K:=F) b (R0P.digestRow pub key)≠0) :
    ReadSel (physicalRow b) 0 ⟨(R0P.digestStart pub key).val+l.val,by
      have := (R0P.digestStart pub key).isLt; have := l.isLt; omega⟩ :=
  row_selector_access (F:=F) b _ _ _ (digest_access pub key l) hg

theorem asset_selector_access (b d : Fin 1024) (l : Fin 16)
    (hd : ((d=44 ∨ d=508 ∨ d=460) ∧ l=1) ∨ (d=1010 ∧ l=10))
    (hg : R0P.rowSel (K:=F) b d≠0) : ReadSel (physicalRow b) 0 l := by
  apply row_selector_access (F:=F) b d 0 l _ hg
  rcases hd with ⟨(rfl|rfl|rfl),rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [SelectedAt]

theorem copy_endpoint_access (b : Fin 1024) (e : R0P.CopyEndpoint) (i : Fin 16)
    (he : TraceCopyCoverageP.EndpointBound e) (hi : (R0P.copyPatterns e.pattern).kinds i=1)
    (hg : R0P.copySelectorRow (R0P.copySelectors (R0P.rowSel (K:=F) b)) e.row≠0) :
    ReadSel (physicalRow b) 0 ((R0P.copyPatterns e.pattern).columns i) := by
  apply row_selector_access (F:=F) b e.row 0 _ (he _ (TraceCopyCoverageP.pattern_bound _ i hi))
  simpa only [copy_selector_gate,R0P.rowSel] using hg

#print axioms selected_row
#print axioms early_z
#print axioms early_succ
#print axioms early_xor
#print axioms z_agree
#print axioms succ_agree
#print axioms xor_agree
#print axioms poseidon_reads
#print axioms schedule_reads
#print axioms valueRange_congr
#print axioms value_reads
#print axioms path_access
#print axioms path_reads
#print axioms weighted_cell
#print axioms occupancy_reads
#print axioms asset_reads
#print axioms digest_access
#print axioms digest_reads
#print axioms foldl_congr
#print axioms pattern_reads
#print axioms endpoint_reads
#print axioms copy_reads
#print axioms semantic_reads
#print axioms composition_reads
#print axioms terminal_reads
#print axioms catalogue_coverage
#print axioms true_read_support
#print axioms row_selector_access
#print axioms poseidon_selector_access
#print axioms schedule_selector_access
#print axioms path_selector_access
#print axioms value_selector_access
#print axioms conservation_selector_access
#print axioms occupancy_selector_access
#print axioms digest_selector_access
#print axioms asset_selector_access
#print axioms copy_endpoint_access
end PTOP.TraceCoverageP
