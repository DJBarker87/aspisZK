import AspisRR317Route
import AspisRRKS9Counter

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round317
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.RoundKSC1
open AspisRR.RoundKSC2 AspisRR.Round312 AspisRR.Round314 AspisRR.Round315

open AspisRR.Round316




open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisRR.RoundKSC3 AspisRR.RoundKSW4 AspisRR.RoundKS14
open AspisRR.Round216 AspisRR.Round223
attribute [local instance] Classical.propDecidable


open FS2.Duplex AspisR1.CanonicalAddressEmbedding
open AspisRR.RoundKS6 AspisRR.RoundKS9 AspisCharge40 AspisPerStep.RowCharge

private theorem canonical_decode {N : Nat} (a : Addr N) (ha : CanonicalByteAddress.Canonical a) :
    CanonicalRawTrace.decode N a.toBytes = some ⟨a,ha⟩ := by
  have h := (CanonicalRawTrace.embedding N).decode_embed (⟨a,ha⟩ : AddrC N)
  change CanonicalRawTrace.decode N (toBytes (⟨a,ha⟩ : AddrC N)) = some ⟨a,ha⟩ at h
  exact h

/-- A finite decoder-table example; this is not asserted to be a genNK execution. -/
def chainRouteLog : List (Bytes × State) :=
  [(addrA.toBytes,s0), (addrB.toBytes,yS), (addrC.toBytes,x19 0),
    ((addrD9 0).toBytes,st 3)]

theorem chainRoute_notEv : ¬ Ev chainRouteLog := by
  have props : ∀ q ∈ chainRouteLog,
      q.2 ⟨1, by omega⟩ = 0 ∧ q.2 ⟨0, by omega⟩ ≠ 0 := by
    intro q hq
    simp only [chainRouteLog, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num [s0, yS, st, x19]
  rintro ⟨q1, h1, q2, h2, he⟩
  have hp := props q1 h1
  have hq := props q2 h2
  have hx := congrFun he ⟨1, by omega⟩
  rw [hp.1, shiftS_succ _ 0 (by omega)] at hx
  exact hq.2 hx.symm

theorem chainRoute_charge :
    charge40 (addrD9 0).toBytes (Tb9 0) = classCap 1 := by
  have hs : RawFullPublicSelection.select (addrD9 0).toBytes (Tb9 0) = some pub0 := by
    unfold RawFullPublicSelection.select
    change RawPublicSelectionLift.select L (FullPublicSelection.select p)
      (toBytes (⟨addrD9 0, canon_D9 0⟩ : AddrC L)) (Tb9 0) = some pub0
    rw [RawPublicSelectionLift.of_canonical]
    change FullPublicSelection.select p (addrD9 0) (TP9 0) = some pub0
    unfold addrD9
    rw [FullPublicSelection.early p (TP9 0) (x19 0) d1 hd1 1 (by norm_num) (lbl_eq 1),
      EarlyPublicSelection.ordinary_absorb]
    exact select_x19 0
  have hd := canonical_decode (addrD9 0) (canon_D9 0)
  have hr : rawRow pub0 (addrD9 0).toBytes = 1 := by
    unfold rawRow
    rw [hd]
    dsimp only
    unfold rowOf addrD9
    rw [PublicInitAbsorbSeparation.parse_init_absorb_none p pub0.pubBytes (x19 0) (p.lbl 1) d1 hd1]
    simp only [Option.isSome_none, Bool.false_eq_true, if_false, parseAbsorb_absorbA]
    exact UnifiedLabels.row_label 1 (by norm_num)
  have hf : AspisRows40.Starts.finalRow (addrD9 0).toBytes = none := by
    unfold addrD9
    rw [AspisRows40.Starts.finalRow_absorb (x19 0) 1 (by norm_num) d1 hd1,
      if_neg (by norm_num)]
  simp only [charge40, hf, charge, hs, hr]

theorem chainRoute_fresh : Tb9 0 (addrD9 0).toBytes = none := by
  have hl : (addrD9 0).toBytes.length = 65 := by
    simp [addrD9, toBytes_absorbA_eq, RoundKS6.bytes_length, d1]
  have ha : (addrD9 0).toBytes ≠ addrA.toBytes := by intro h; have := congrArg List.length h; rw [hl,len_A] at this; omega
  have hb : (addrD9 0).toBytes ≠ addrB.toBytes := by intro h; have := congrArg List.length h; rw [hl,len_B] at this; omega
  have hc : (addrD9 0).toBytes ≠ addrC.toBytes := by intro h; have := congrArg List.length h; rw [hl,len_C] at this; omega
  simp [Tb9,ha,hb,hc]

/-- NodeInert and absence of Ev do not eliminate a tagged semantic-chain read. -/
theorem chainRoute_counterexample :
    NodeInert chainRouteLog ∧ ¬ Ev chainRouteLog ∧
    routeWeightDec NodeDec (Tb9 0) [(false,((addrD9 0).toBytes,st 3))] = classCap 1 ∧
    (324/100000:ℚ)/(2:ℚ)^100 < classCap 1 := by
  refine ⟨NodeInert.of_notEv _ chainRoute_notEv, chainRoute_notEv, ?_, ?_⟩
  · have hn : NodeDec (addrD9 0).toBytes (Tb9 0) ≠ none := by
      change NodeDecOf AspisRR.RoundKS23.node _ _ ≠ none
      rw [NodeDecOf_eq]
      exact fun h => decFinal_D9 0 ((decoder_domain _ _ _).mp h)
    simp only [routeWeightDec, chainRoute_fresh, hn, ne_eq, not_false_eq_true,
      and_self, Bool.false_eq_true, ite_true, add_zero]
    exact chainRoute_charge
  · norm_num [classCap, cls, AspisNumeric.budget1_eq, AspisNumeric.atom_eq]

#print axioms chainRoute_notEv
#print axioms chainRoute_charge
#print axioms chainRoute_fresh
#print axioms chainRoute_counterexample
end AspisRR.Round317
end
