import AspisRRKS6Node
import AspisRRKS5Numeric

/-! RR-KS round 6, step 2: the charge of a decoded node start, by the label byte of the frame.

A node frame with `left[31] = 0` is an absorb frame whose label byte is `right[0]` (module
`AspisRRKS6Node`).  Its charge is the cap of the row that label names:

* `node_charge_le`: for `1 <= n < 40` and `right[0] = label n`, `charge40 (nodeInput c) T <= rowCap n`
  (`rowCap n = classCap n` for `n < 33`, `finalCap n` for `33 <= n < 40`).
* `rowCap_31 : rowCap 31 = capMax`: the row-31 (query) cap is the largest cap of all rows
  (`AspisNumeric.capMax_eq`).
* `rowCap_le_eighth`: every other row `1 <= n < 40`, `n <> 31`, has `rowCap n <= capMax / 8`
  (the largest of them is the semantic class, `54400 * atom`, about `0.115 * capMax`).

So the best bound on the bad mass of a decoded node start is `capMax` when the label byte is 191 and
`capMax / 8` otherwise.  Which label a given node read has is the first byte of the right child.
These are bounds on the charge `charge40` used by the weighted counting; they are not a statement
that the cap is attained by the real probability. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS6
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 AspisCharge40 AspisRowStarts40 AspisPerStep.RowStarts AspisPerStep.RowCharge

/-- The cap of the frames of row `n`. -/
def rowCap (n : Nat) : ℚ := if n < 33 then classCap n else finalCap n

theorem node_charge_le (c : BinMerkle32Path.Children) (h0 : c 0 ⟨31, by norm_num⟩ = 0)
    (n : Nat) (h1 : 1 ≤ n) (h40 : n < 40) (hl : c 1 ⟨0, by norm_num⟩ = p.lbl n)
    (T : Table Bytes State) :
    charge40 (BinMerkle32Path.nodeInput c) T ≤ rowCap n := by
  obtain ⟨he, hlen⟩ := node_eq_absorb c h0
  have hdp : ((BinMerkle32Path.nodeInput c).drop 34).length ≤ p.D := by
    rw [hlen]; norm_num [p, SelectedTranscriptParams.params, SelectedTranscriptParams.D]
  let s := stateOfBytes (BinMerkle32Path.nodeInput c)
  let data := (BinMerkle32Path.nodeInput c).drop 34
  let a := absorbA p s 255 data hdp
  have e : BinMerkle32Path.nodeInput c = a.toBytes := by
    rw [show a.toBytes = bytes s ++ [0, 255] ++ data from toBytes_absorbA_eq p s 255 data hdp]
    exact he
  have zero_absorb (st : State) (payload : Bytes) (hd : payload.length ≤ p.D) :
      charge40 (absorbA p st 255 payload hd).toBytes T = 0 := by
    let genericA := absorbA p st 255 payload hd
    have label : genericA.toBytes.getD 33 0 = 255 := by
      rw [show genericA.toBytes = bytes st ++ [0, 255] ++ payload from toBytes_absorbA_eq p st 255 payload hd]
      exact absorb_getD33 st 255 payload
    have hf : AspisRows40.Starts.finalRow genericA.toBytes = none := by
      cases hh : AspisRows40.Starts.finalRow genericA.toBytes with
      | none => rfl
      | some k =>
        have hs := AspisRR.RoundKS5.finalRow_shape genericA.toBytes k hh
        rw [label] at hs
        norm_num at hs
    have hw : charge RawFullPublicSelection.select genericA.toBytes T = 0 := by
      unfold charge
      cases hs : RawFullPublicSelection.select genericA.toBytes T with
      | none => rfl
      | some pub =>
        exact classCap_rawRow_absorb_sep p pub st payload hd
    have hz : charge40 genericA.toBytes T = 0 := by
      simp only [charge40, hf, hw]
    exact hz
  have hz : charge40 a.toBytes T = 0 := zero_absorb s data hdp
  have nonneg : 0 ≤ rowCap n := by
    unfold rowCap
    split_ifs
    · exact classCap_nonneg n
    · exact finalCap_nonneg n
  calc
    charge40 (BinMerkle32Path.nodeInput c) T = 0 := by rw [e]; exact hz
    _ ≤ rowCap n := nonneg

theorem classCap_sem (n : Nat) (h1 : 1 ≤ n) (h26 : n < 26) :
    classCap n = LiteralClassifier.budget 1 := classCap_of_one n (cls_sem n (by omega) h26)

theorem numeric_atom : 54400 * SemanticBudget.atom ≤ capMax / 8 := by
  have := AspisNumeric.capMax_ge
  rw [AspisNumeric.atom_eq]
  have h : 54400 * (1 / (2147483647 : ℚ)^4 + 1 / (2:ℚ)^256) ≤ (9061 / (10000 * 2^105)) / 8 := by
    norm_num
  linarith

theorem numeric_atom1 : SemanticBudget.atom ≤ capMax / 8 := by
  have := numeric_atom
  have h0 : 0 ≤ SemanticBudget.atom := by
    unfold SemanticBudget.atom R0P.SemSource.deltaQ; positivity
  linarith

theorem numeric_pair : AspisRowDensity.QM31.capPair ≤ capMax / 8 := by
  have := AspisNumeric.capMax_ge
  rw [AspisRowDensity.QM31.capPair_eq]
  have h : (21 * 5444517880876220229045745149051146347265 : ℚ) / 2^256 ≤
      (9061 / (10000 * 2^105)) / 8 := by norm_num
  linarith

theorem numeric_opening : OpeningSamplerBound.openingCap ≤ capMax / 8 := by
  have := AspisNumeric.capMax_ge
  have h1 := OpeningSamplerBound.openingCap_lt_two_neg_199.le
  have h : (1 : ℚ) / 2^199 ≤ (9061 / (10000 * 2^105)) / 8 := by norm_num
  linarith

theorem rowCap_31 : rowCap 31 = capMax := by
  unfold rowCap
  rw [if_pos (by norm_num)]
  have hc : cls 31 = 31 := by unfold cls; simp
  rw [classCap_of_single 31 31 hc (by omega) (by omega) (by omega),
    AspisNumeric.budget31_eq, AspisNumeric.capMax_eq]

theorem rowCap_le_eighth (n : Nat) (h1 : 1 ≤ n) (h40 : n < 40) (hne : n ≠ 31) :
    rowCap n ≤ capMax / 8 := by
  unfold rowCap
  by_cases hn : n < 33
  · rw [if_pos hn]
    by_cases hs : n < 26
    · rw [classCap_sem n h1 hs, AspisNumeric.budget1_eq]
      exact numeric_atom
    by_cases h26 : n = 26
    · subst h26
      have hc : cls 26 = 26 := by unfold cls; simp
      rw [classCap_of_single 26 26 hc (by omega) (by omega) (by omega),
        AspisNumeric.budget26_eq]
      exact numeric_atom1
    by_cases ho : n < 31
    · rw [classCap_of_27 n (cls_open n (by omega) ho)]
      exact numeric_opening
    · have h32 : n = 32 := by omega
      subst h32
      have hc : cls 32 = 32 := by unfold cls; simp
      rw [classCap_of_single 32 32 hc (by omega) (by omega) (by omega),
        AspisNumeric.budget32_eq, ← AspisRowDensity.QM31.capPair_eq]
      exact numeric_pair
  · rw [if_neg hn]
    have hf : finalCap n ≤ AspisRowDensity.QM31.capPair := by
      unfold finalCap
      split_ifs
      · exact AspisRowDensity.QM31.capLambda_le_capRound.trans
          AspisRowDensity.QM31.capRound_le_capPair
      · exact AspisRowDensity.QM31.capRound_le_capPair
    exact hf.trans numeric_pair

/-- The charge of a node start whose label is not 191 is at most `capMax / 8`. -/
theorem node_charge_le_eighth (c : BinMerkle32Path.Children)
    (h0 : c 0 ⟨31, by norm_num⟩ = 0) (n : Nat) (h1 : 1 ≤ n) (h40 : n < 40) (hne : n ≠ 31)
    (hl : c 1 ⟨0, by norm_num⟩ = p.lbl n) (T : Table Bytes State) :
    charge40 (BinMerkle32Path.nodeInput c) T ≤ capMax / 8 :=
  (node_charge_le c h0 n h1 h40 hl T).trans (rowCap_le_eighth n h1 h40 hne)

/-- The charge of a node start is at most `capMax` for every label (row 31 attains it). -/
theorem node_charge_le_capMax (c : BinMerkle32Path.Children) (T : Table Bytes State) :
    charge40 (BinMerkle32Path.nodeInput c) T ≤ capMax :=
  charge40_le_capMax _ T

#print axioms node_charge_le
#print axioms numeric_atom
#print axioms numeric_pair
#print axioms numeric_opening
#print axioms rowCap_31
#print axioms rowCap_le_eighth
#print axioms node_charge_le_eighth

end AspisRR.RoundKS6
end
