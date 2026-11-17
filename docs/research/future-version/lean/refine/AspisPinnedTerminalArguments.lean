import AspisPinnedSemanticArithmetic
import AspisPinnedMatchingRead
import AspisPinnedPublicParse
/-! Pinned semantic-terminal arguments. Each rank check contains only one
32-byte sampler block; terminal arithmetic is certified separately. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1 OraclePortCompactDraft
open AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def TerminalPoint00 : WideExact := word 1301253770 1839660948 374858944 928772819 0 0 0 0
def TerminalDigits00 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨1301253770,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1839660948,by norm_num [AspisCircleGroupOrder.P]⟩,⟨374858944,by norm_num [AspisCircleGroupOrder.P]⟩,⟨928772819,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem TerminalDigits00Rank : (R0C.ModuloField.blockRank reply0002).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv TerminalDigits00).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,TerminalDigits00,reply0002,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]
theorem TerminalDigits00Value : SelectedChallengeMap.sigma 0 reply0002 = TerminalPoint00 := by
  rw [SelectedChallengeMap.semantic_row 0 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ TerminalDigits00 TerminalDigits00Rank]
  rfl
#print axioms TerminalDigits00Rank
#print axioms TerminalDigits00Value
def TerminalPoint01 : WideExact := word 149315665 1698150789 1029624571 235925847 0 0 0 0
def TerminalDigits01 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨149315665,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1698150789,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1029624571,by norm_num [AspisCircleGroupOrder.P]⟩,⟨235925847,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem TerminalDigits01Rank : (R0C.ModuloField.blockRank reply0005).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv TerminalDigits01).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,TerminalDigits01,reply0005,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]
theorem TerminalDigits01Value : SelectedChallengeMap.sigma 1 reply0005 = TerminalPoint01 := by
  rw [SelectedChallengeMap.semantic_row 1 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ TerminalDigits01 TerminalDigits01Rank]
  rfl
#print axioms TerminalDigits01Rank
#print axioms TerminalDigits01Value
def TerminalPoint02 : WideExact := word 1818735674 977119922 1114266621 1283457715 0 0 0 0
def TerminalDigits02 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨1818735674,by norm_num [AspisCircleGroupOrder.P]⟩,⟨977119922,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1114266621,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1283457715,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem TerminalDigits02Rank : (R0C.ModuloField.blockRank reply0008).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv TerminalDigits02).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,TerminalDigits02,reply0008,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]
theorem TerminalDigits02Value : SelectedChallengeMap.sigma 2 reply0008 = TerminalPoint02 := by
  rw [SelectedChallengeMap.semantic_row 2 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ TerminalDigits02 TerminalDigits02Rank]
  rfl
#print axioms TerminalDigits02Rank
#print axioms TerminalDigits02Value
def TerminalPoint03 : WideExact := word 1510807197 2055291762 757159774 1735526526 0 0 0 0
def TerminalDigits03 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨1510807197,by norm_num [AspisCircleGroupOrder.P]⟩,⟨2055291762,by norm_num [AspisCircleGroupOrder.P]⟩,⟨757159774,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1735526526,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem TerminalDigits03Rank : (R0C.ModuloField.blockRank reply0011).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv TerminalDigits03).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,TerminalDigits03,reply0011,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]
theorem TerminalDigits03Value : SelectedChallengeMap.sigma 3 reply0011 = TerminalPoint03 := by
  rw [SelectedChallengeMap.semantic_row 3 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ TerminalDigits03 TerminalDigits03Rank]
  rfl
#print axioms TerminalDigits03Rank
#print axioms TerminalDigits03Value
def TerminalPoint04 : WideExact := word 1142611333 52458133 1821707010 1469317799 0 0 0 0
def TerminalDigits04 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨1142611333,by norm_num [AspisCircleGroupOrder.P]⟩,⟨52458133,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1821707010,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1469317799,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem TerminalDigits04Rank : (R0C.ModuloField.blockRank reply0014).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv TerminalDigits04).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,TerminalDigits04,reply0014,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]
theorem TerminalDigits04Value : SelectedChallengeMap.sigma 4 reply0014 = TerminalPoint04 := by
  rw [SelectedChallengeMap.semantic_row 4 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ TerminalDigits04 TerminalDigits04Rank]
  rfl
#print axioms TerminalDigits04Rank
#print axioms TerminalDigits04Value
def TerminalPoint05 : WideExact := word 1146965203 1570546490 1965830982 210391916 0 0 0 0
def TerminalDigits05 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨1146965203,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1570546490,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1965830982,by norm_num [AspisCircleGroupOrder.P]⟩,⟨210391916,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem TerminalDigits05Rank : (R0C.ModuloField.blockRank reply0017).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv TerminalDigits05).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,TerminalDigits05,reply0017,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]
theorem TerminalDigits05Value : SelectedChallengeMap.sigma 5 reply0017 = TerminalPoint05 := by
  rw [SelectedChallengeMap.semantic_row 5 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ TerminalDigits05 TerminalDigits05Rank]
  rfl
#print axioms TerminalDigits05Rank
#print axioms TerminalDigits05Value
def TerminalPoint06 : WideExact := word 934443233 1856143775 676186797 51070129 0 0 0 0
def TerminalDigits06 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨934443233,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1856143775,by norm_num [AspisCircleGroupOrder.P]⟩,⟨676186797,by norm_num [AspisCircleGroupOrder.P]⟩,⟨51070129,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem TerminalDigits06Rank : (R0C.ModuloField.blockRank reply0020).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv TerminalDigits06).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,TerminalDigits06,reply0020,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]
theorem TerminalDigits06Value : SelectedChallengeMap.sigma 6 reply0020 = TerminalPoint06 := by
  rw [SelectedChallengeMap.semantic_row 6 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ TerminalDigits06 TerminalDigits06Rank]
  rfl
#print axioms TerminalDigits06Rank
#print axioms TerminalDigits06Value
def TerminalPoint07 : WideExact := word 1402913025 1255311255 1584680528 1785051601 0 0 0 0
def TerminalDigits07 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨1402913025,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1255311255,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1584680528,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1785051601,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem TerminalDigits07Rank : (R0C.ModuloField.blockRank reply0023).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv TerminalDigits07).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,TerminalDigits07,reply0023,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]
theorem TerminalDigits07Value : SelectedChallengeMap.sigma 7 reply0023 = TerminalPoint07 := by
  rw [SelectedChallengeMap.semantic_row 7 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ TerminalDigits07 TerminalDigits07Rank]
  rfl
#print axioms TerminalDigits07Rank
#print axioms TerminalDigits07Value
def TerminalPoint08 : WideExact := word 317740836 1919263026 406941613 452576705 0 0 0 0
def TerminalDigits08 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨317740836,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1919263026,by norm_num [AspisCircleGroupOrder.P]⟩,⟨406941613,by norm_num [AspisCircleGroupOrder.P]⟩,⟨452576705,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem TerminalDigits08Rank : (R0C.ModuloField.blockRank reply0026).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv TerminalDigits08).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,TerminalDigits08,reply0026,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]
theorem TerminalDigits08Value : SelectedChallengeMap.sigma 8 reply0026 = TerminalPoint08 := by
  rw [SelectedChallengeMap.semantic_row 8 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ TerminalDigits08 TerminalDigits08Rank]
  rfl
#print axioms TerminalDigits08Rank
#print axioms TerminalDigits08Value
def TerminalPoint09 : WideExact := word 1605551156 491025457 875845326 510588583 0 0 0 0
def TerminalDigits09 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨1605551156,by norm_num [AspisCircleGroupOrder.P]⟩,⟨491025457,by norm_num [AspisCircleGroupOrder.P]⟩,⟨875845326,by norm_num [AspisCircleGroupOrder.P]⟩,⟨510588583,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem TerminalDigits09Rank : (R0C.ModuloField.blockRank reply0029).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv TerminalDigits09).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,TerminalDigits09,reply0029,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]
theorem TerminalDigits09Value : SelectedChallengeMap.sigma 9 reply0029 = TerminalPoint09 := by
  rw [SelectedChallengeMap.semantic_row 9 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ TerminalDigits09 TerminalDigits09Rank]
  rfl
#print axioms TerminalDigits09Rank
#print axioms TerminalDigits09Value
def TerminalPoint10 : WideExact := word 458992241 740931731 1964388817 1493423372 0 0 0 0
def TerminalDigits10 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨458992241,by norm_num [AspisCircleGroupOrder.P]⟩,⟨740931731,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1964388817,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1493423372,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem TerminalDigits10Rank : (R0C.ModuloField.blockRank reply0032).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv TerminalDigits10).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,TerminalDigits10,reply0032,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]
theorem TerminalDigits10Value : SelectedChallengeMap.sigma 10 reply0032 = TerminalPoint10 := by
  rw [SelectedChallengeMap.semantic_row 10 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ TerminalDigits10 TerminalDigits10Rank]
  rfl
#print axioms TerminalDigits10Rank
#print axioms TerminalDigits10Value
def TerminalPoint11 : WideExact := word 286539703 350609456 1195743111 40957825 0 0 0 0
def TerminalDigits11 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨286539703,by norm_num [AspisCircleGroupOrder.P]⟩,⟨350609456,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1195743111,by norm_num [AspisCircleGroupOrder.P]⟩,⟨40957825,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem TerminalDigits11Rank : (R0C.ModuloField.blockRank reply0035).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv TerminalDigits11).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,TerminalDigits11,reply0035,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]
theorem TerminalDigits11Value : SelectedChallengeMap.sigma 11 reply0035 = TerminalPoint11 := by
  rw [SelectedChallengeMap.semantic_row 11 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ TerminalDigits11 TerminalDigits11Rank]
  rfl
#print axioms TerminalDigits11Rank
#print axioms TerminalDigits11Value
def TerminalPoint12 : WideExact := word 960661408 1730708251 1603309024 1793842949 0 0 0 0
def TerminalDigits12 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨960661408,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1730708251,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1603309024,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1793842949,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem TerminalDigits12Rank : (R0C.ModuloField.blockRank reply0038).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv TerminalDigits12).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,TerminalDigits12,reply0038,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]
theorem TerminalDigits12Value : SelectedChallengeMap.sigma 12 reply0038 = TerminalPoint12 := by
  rw [SelectedChallengeMap.semantic_row 12 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ TerminalDigits12 TerminalDigits12Rank]
  rfl
#print axioms TerminalDigits12Rank
#print axioms TerminalDigits12Value
def TerminalPoint13 : WideExact := word 24089653 1787717939 231042760 416880229 0 0 0 0
def TerminalDigits13 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨24089653,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1787717939,by norm_num [AspisCircleGroupOrder.P]⟩,⟨231042760,by norm_num [AspisCircleGroupOrder.P]⟩,⟨416880229,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem TerminalDigits13Rank : (R0C.ModuloField.blockRank reply0041).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv TerminalDigits13).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,TerminalDigits13,reply0041,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]
theorem TerminalDigits13Value : SelectedChallengeMap.sigma 13 reply0041 = TerminalPoint13 := by
  rw [SelectedChallengeMap.semantic_row 13 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ TerminalDigits13 TerminalDigits13Rank]
  rfl
#print axioms TerminalDigits13Rank
#print axioms TerminalDigits13Value
def TerminalPoint14 : WideExact := word 989799904 1803703670 666468756 1018963159 0 0 0 0
def TerminalDigits14 : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨989799904,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1803703670,by norm_num [AspisCircleGroupOrder.P]⟩,⟨666468756,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1018963159,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem TerminalDigits14Rank : (R0C.ModuloField.blockRank reply0044).val % AspisCircleGroupOrder.P^4 =
    (finFunctionFinEquiv TerminalDigits14).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,TerminalDigits14,reply0044,byteState,octets,
    AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]
theorem TerminalDigits14Value : SelectedChallengeMap.sigma 14 reply0044 = TerminalPoint14 := by
  rw [SelectedChallengeMap.semantic_row 14 (by omega),R0P.SemSource.semChal,
    qm31_of_digits _ TerminalDigits14 TerminalDigits14Rank]
  rfl
#print axioms TerminalDigits14Rank
#print axioms TerminalDigits14Value
def TerminalChallenges : Fin 25 → WideExact := ![TerminalPoint00,TerminalPoint01,TerminalPoint02,TerminalPoint03,TerminalPoint04,TerminalPoint05,TerminalPoint06,TerminalPoint07,TerminalPoint08,TerminalPoint09,TerminalPoint10,TerminalPoint11,TerminalPoint12,TerminalPoint13,TerminalPoint14,Semantic00Point,Semantic01Point,Semantic02Point,Semantic03Point,Semantic04Point,Semantic05Point,Semantic06Point,Semantic07Point,Semantic08Point,Semantic09Point]
def terminalArithmetic : WideExact :=
  R0P.Mask.terminalZ (R0P.Mask.maskClaimsR0 ConcretePackBasis.basis)
    (SpendDataMap.mapPublic ExactBaseProjection.embed pinnedDecodedPublic)
    (TerminalChallenges 0) (TerminalChallenges 1) (TerminalChallenges 2)
    (TerminalChallenges 13) (TerminalChallenges 14)
    (R0P.SemSource.preZc (fun j => TerminalChallenges ⟨j.val,by omega⟩))
    ConcretePackBasis.basis (fun j l => PinnedY ⟨j.val,by omega⟩ l) (PinnedY 3)
    (fun j => TerminalChallenges ⟨15+j.val,by omega⟩)
end AspisRefine.PinnedArithmetic
