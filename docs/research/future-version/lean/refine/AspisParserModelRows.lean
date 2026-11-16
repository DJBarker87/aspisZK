import AspisParserSemanticLoop
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft
attribute [local instance] Classical.propDecidable
noncomputable section

def compactRowPayload (encoded : Slice U8) (row : Nat) :=
  slice (modelBytes encoded) (semanticSrc row+5) (rowStored row)

def compactRowFrame (encoded : Slice U8) (row : Nat) :=
  ((modelBytes encoded).drop (semanticSrc row)).take 5 ++
    if 14 ≤ row then expand ((rowShape row).2/32) (compactRowPayload encoded row)
    else compactRowPayload encoded row

def compactRowCheck (encoded : Slice U8) (row : Nat) : Prop :=
  ((modelBytes encoded).drop (semanticSrc row)).take 5 =
      (⟨(rowShape row).1%256,Nat.mod_lt _ (by decide)⟩ :: le32 (rowShape row).2) ∧
    (14 ≤ row → canonical (compactRowPayload encoded row))

def compactFrames (encoded : Slice U8) : Nat → Nat → List AspisV8R19.DuplexFrames.Bytes
  | 0,_ => []
  | fuel+1,row => compactRowFrame encoded row :: compactFrames encoded fuel (row+1)

def compactChecks (encoded : Slice U8) : Nat → Nat → Prop
  | 0,_ => True
  | fuel+1,row => compactRowCheck encoded row ∧ compactChecks encoded fuel (row+1)

/-- Fixed-offset decomposition of the unchanged model recursion. The input
length and row/fuel relationship are layout bounds, not acceptance premises. -/
theorem semanticRows_at_result (encoded : Slice U8) (fuel row : Nat)
    (rows : List AspisV8R19.DuplexFrames.Bytes)
    (he : encoded.val.length=7015) (hr : row+fuel=27) :
    semanticRows fuel row ((modelBytes encoded).drop (semanticSrc row)) = some rows ↔
      rows=compactFrames encoded fuel row ∧ compactChecks encoded fuel row := by
  induction fuel generalizing row rows with
  | zero =>
    have hrow : row=27 := by omega
    have hempty : (modelBytes encoded).drop (semanticSrc row)=[] := by
      apply List.drop_eq_nil_of_le
      simp [hrow,semanticSrc,modelBytes,he]
    simp [semanticRows,hempty,compactFrames,compactChecks,eq_comm]
  | succ fuel ih =>
    have hrow : row<27 := by omega
    obtain ⟨hs,hd,hse,hde,h32⟩ := semantic_offsets_step row hrow
    have hsbound : semanticSrc row+5+rowStored row≤7015 := by omega
    have hlen : ¬ ((modelBytes encoded).drop (semanticSrc row)).length < 5+rowStored row := by
      simp only [List.length_drop,modelBytes,List.length_map,he]
      omega
    have htail : ((modelBytes encoded).drop (semanticSrc row)).drop (5+rowStored row) =
        (modelBytes encoded).drop (semanticSrc (row+1)) := by
      simp only [List.drop_drop,hs,Nat.add_assoc]
    have hp : slice ((modelBytes encoded).drop (semanticSrc row)) 5 (rowStored row) =
        compactRowPayload encoded row := by
      simp only [slice,compactRowPayload,List.drop_drop]
    have hstored : (if 14≤row then (rowShape row).2/2 else (rowShape row).2)=rowStored row := rfl
    simp only [semanticRows,hstored,hlen,↓reduceIte,hp,htail]
    by_cases hh : ((modelBytes encoded).drop (semanticSrc row)).take 5 =
        (⟨(rowShape row).1%256,Nat.mod_lt _ (by decide)⟩ :: le32 (rowShape row).2)
    · simp only [hh,ne_eq,not_true_eq_false,↓reduceIte]
      by_cases hc : 14 ≤ row ∧ ¬ canonical (compactRowPayload encoded row)
      · simp [hc,compactChecks,compactRowCheck,hc.1,hc.2]
      · simp only [hc,↓reduceIte]
        rw [← hh]
        change (Option.bind (semanticRows fuel (row+1)
          ((modelBytes encoded).drop (semanticSrc (row+1))))
          (fun tail => some (compactRowFrame encoded row::tail)))=some rows ↔ _
        rw [Option.bind_eq_some_iff]
        simp only [Option.some.injEq]
        constructor
        · rintro ⟨tail,ht,hr'⟩
          obtain ⟨rfl,hchecks⟩ := (ih (row+1) tail (by omega)).mp ht
          subst rows
          exact ⟨rfl,⟨⟨hh,by tauto⟩,hchecks⟩⟩
        · rintro ⟨rfl,hchecks⟩
          exact ⟨compactFrames encoded fuel (row+1),
            (ih (row+1) _ (by omega)).mpr ⟨rfl,hchecks.2⟩,rfl⟩
    · simp [hh,compactChecks,compactRowCheck]

#print axioms semanticRows_at_result
end
end AspisRefine.Parser
