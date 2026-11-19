import poolhash3cert.Data3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3.Cert
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1 AspisRefine.PoolHash3
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
theorem mat_00_lead_0_3 : aspis_statement.poseidon2.mat4_lazy_values 0#u32 0#u32 0#u32 0#u32 = .ok (Array.make 4#usize [0#u32,0#u32,0#u32,0#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 0#u32 0#u32 0#u32 0#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_lead_0_3
theorem mat_00_lead_1_3 : aspis_statement.poseidon2.mat4_lazy_values 0#u32 0#u32 0#u32 0#u32 = .ok (Array.make 4#usize [0#u32,0#u32,0#u32,0#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 0#u32 0#u32 0#u32 0#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_lead_1_3
theorem mat_00_lead_2_3 : aspis_statement.poseidon2.mat4_lazy_values 0#u32 0#u32 0#u32 0#u32 = .ok (Array.make 4#usize [0#u32,0#u32,0#u32,0#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 0#u32 0#u32 0#u32 0#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_lead_2_3
theorem mat_00_lead_3_3 : aspis_statement.poseidon2.mat4_lazy_values 0#u32 0#u32 0#u32 1095962629#u32 = .ok (Array.make 4#usize [1095962629#u32,1095962629#u32,1140404240#u32,44441611#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 0#u32 0#u32 0#u32 1095962629#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_lead_3_3
theorem mat_00_r00_0_3 : aspis_statement.poseidon2.mat4_lazy_values 736660429#u32 1074178728#u32 1451789699#u32 939883807#u32 = .ok (Array.make 4#usize [645079607#u32,1737819848#u32,1091619035#u32,173266387#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 736660429#u32 1074178728#u32 1451789699#u32 939883807#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r00_0_3
theorem mat_00_r00_1_3 : aspis_statement.poseidon2.mat4_lazy_values 692585440#u32 1640685314#u32 899947175#u32 1969658055#u32 = .ok (Array.make 4#usize [586897464#u32,53521060#u32,1452204681#u32,2115253978#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 692585440#u32 1640685314#u32 899947175#u32 1969658055#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r00_1_3
theorem mat_00_r00_2_3 : aspis_statement.poseidon2.mat4_lazy_values 275460380#u32 1544665175#u32 2095855039#u32 1640914777#u32 = .ok (Array.make 4#usize [331751513#u32,555852389#u32,197161729#u32,1306279967#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 275460380#u32 1544665175#u32 2095855039#u32 1640914777#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r00_2_3
theorem mat_00_r00_3_3 : aspis_statement.poseidon2.mat4_lazy_values 1008203663#u32 528313886#u32 409763953#u32 1635569433#u32 = .ok (Array.make 4#usize [1351715076#u32,634725433#u32,820302813#u32,791376753#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 1008203663#u32 528313886#u32 409763953#u32 1635569433#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r00_3_3
theorem mat_00_r01_0_3 : aspis_statement.poseidon2.mat4_lazy_values 2116440155#u32 1234903094#u32 1074157955#u32 1288785826#u32 = .ok (Array.make 4#usize [1710598785#u32,507571446#u32,776082049#u32,498534931#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 2116440155#u32 1234903094#u32 1074157955#u32 1288785826#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r01_0_3
theorem mat_00_r01_1_3 : aspis_statement.poseidon2.mat4_lazy_values 1848291441#u32 2011615248#u32 1746034145#u32 858558101#u32 = .ok (Array.make 4#usize [1598602637#u32,1230764238#u32,1337714694#u32,282221683#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 1848291441#u32 2011615248#u32 1746034145#u32 858558101#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r01_1_3
theorem mat_00_r01_2_3 : aspis_statement.poseidon2.mat4_lazy_values 687464750#u32 32568950#u32 471406775#u32 1289316635#u32 = .ok (Array.make 4#usize [1085876113#u32,1308655963#u32,1235829861#u32,850035951#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 687464750#u32 32568950#u32 471406775#u32 1289316635#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r01_2_3
theorem mat_00_r01_3_3 : aspis_statement.poseidon2.mat4_lazy_values 1566981251#u32 1875372189#u32 2080475198#u32 999840808#u32 = .ok (Array.make 4#usize [1102976840#u32,1821573796#u32,2012891672#u32,2066538168#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 1566981251#u32 1875372189#u32 2080475198#u32 999840808#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r01_3_3
theorem mat_00_r02_0_3 : aspis_statement.poseidon2.mat4_lazy_values 526467114#u32 4037864#u32 1305074363#u32 1437712888#u32 = .ok (Array.make 4#usize [1660351424#u32,1592511525#u32,1011341427#u32,1468972051#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 526467114#u32 4037864#u32 1305074363#u32 1437712888#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r02_0_3
theorem mat_00_r02_1_3 : aspis_statement.poseidon2.mat4_lazy_values 1414098602#u32 1568056358#u32 1728671435#u32 1015061802#u32 = .ok (Array.make 4#usize [1686164927#u32,13869190#u32,894748648#u32,979212615#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 1414098602#u32 1568056358#u32 1728671435#u32 1015061802#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r02_1_3
theorem mat_00_r02_2_3 : aspis_statement.poseidon2.mat4_lazy_values 1527627955#u32 1756933502#u32 365181442#u32 380259858#u32 = .ok (Array.make 4#usize [481563128#u32,74848202#u32,860736621#u32,1023067584#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 1527627955#u32 1756933502#u32 365181442#u32 380259858#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r02_2_3
theorem mat_00_r02_3_3 : aspis_statement.poseidon2.mat4_lazy_values 829017595#u32 138429068#u32 1751236521#u32 2091353486#u32 = .ok (Array.make 4#usize [1620945107#u32,2008487839#u32,6561928#u32,2116974405#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 829017595#u32 138429068#u32 1751236521#u32 2091353486#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r02_3_3
theorem mat_00_r03_0_3 : aspis_statement.poseidon2.mat4_lazy_values 1418163674#u32 1115789614#u32 873270735#u32 462663357#u32 = .ok (Array.make 4#usize [1077179341#u32,289767523#u32,1373517535#u32,726427144#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 1418163674#u32 1115789614#u32 873270735#u32 462663357#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r03_0_3
theorem mat_00_r03_1_3 : aspis_statement.poseidon2.mat4_lazy_values 445836621#u32 1251430387#u32 1541732447#u32 1450548097#u32 = .ok (Array.make 4#usize [1195794006#u32,434508245#u32,542441605#u32,589317950#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 445836621#u32 1251430387#u32 1541732447#u32 1450548097#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r03_1_3
theorem mat_00_r03_2_3 : aspis_statement.poseidon2.mat4_lazy_values 1780556928#u32 2142350429#u32 2013903788#u32 1373890116#u32 = .ok (Array.make 4#usize [491057165#u32,595957384#u32,1334967046#u32,1508286998#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 1780556928#u32 2142350429#u32 2013903788#u32 1373890116#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r03_2_3
theorem mat_00_r03_3_3 : aspis_statement.poseidon2.mat4_lazy_values 584911370#u32 1075348264#u32 1729331700#u32 1656970743#u32 = .ok (Array.make 4#usize [1339719034#u32,990639153#u32,1499900675#u32,1430904619#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 584911370#u32 1075348264#u32 1729331700#u32 1656970743#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r03_3_3
theorem mat_00_r18_0_3 : aspis_statement.poseidon2.mat4_lazy_values 320454822#u32 713242656#u32 199805948#u32 131786862#u32 = .ok (Array.make 4#usize [964746775#u32,330661193#u32,1828669960#u32,2137986794#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 320454822#u32 713242656#u32 199805948#u32 131786862#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r18_0_3
theorem mat_00_r18_1_3 : aspis_statement.poseidon2.mat4_lazy_values 1442592736#u32 6651305#u32 1921560967#u32 1234626498#u32 = .ok (Array.make 4#usize [1766359558#u32,2012753804#u32,406310881#u32,135308888#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 1442592736#u32 6651305#u32 1921560967#u32 1234626498#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r18_1_3
theorem mat_00_r18_2_3 : aspis_statement.poseidon2.mat4_lazy_values 78757840#u32 1630205918#u32 789933877#u32 833707665#u32 = .ok (Array.make 4#usize [229324035#u32,100228031#u32,1494987213#u32,28861351#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 78757840#u32 1630205918#u32 789933877#u32 833707665#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r18_2_3
theorem mat_00_r18_3_3 : aspis_statement.poseidon2.mat4_lazy_values 2096389367#u32 1561284665#u32 1837705949#u32 1466788444#u32 = .ok (Array.make 4#usize [1443708887#u32,1461446753#u32,996033027#u32,1884317368#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 2096389367#u32 1561284665#u32 1837705949#u32 1466788444#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r18_3_3
theorem mat_00_r19_0_3 : aspis_statement.poseidon2.mat4_lazy_values 693885416#u32 24634696#u32 847053851#u32 1370494562#u32 = .ok (Array.make 4#usize [1531739686#u32,359843629#u32,81660559#u32,1399366625#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 693885416#u32 24634696#u32 847053851#u32 1370494562#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r19_0_3
theorem mat_00_r19_1_3 : aspis_statement.poseidon2.mat4_lazy_values 528346256#u32 1251388492#u32 71954037#u32 913950149#u32 = .ok (Array.make 4#usize [1501794880#u32,2013451853#u32,370525975#u32,441314301#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 528346256#u32 1251388492#u32 71954037#u32 913950149#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r19_1_3
theorem mat_00_r19_2_3 : aspis_statement.poseidon2.mat4_lazy_values 1957056025#u32 1342115619#u32 1938410879#u32 1178350020#u32 = .ok (Array.make 4#usize [319801571#u32,897451685#u32,2121108874#u32,770976378#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 1957056025#u32 1342115619#u32 1938410879#u32 1178350020#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r19_2_3
theorem mat_00_r19_3_3 : aspis_statement.poseidon2.mat4_lazy_values 666984184#u32 1824602170#u32 1679982046#u32 1788116967#u32 = .ok (Array.make 4#usize [1685939303#u32,406833394#u32,478483112#u32,491836114#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 666984184#u32 1824602170#u32 1679982046#u32 1788116967#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r19_3_3
theorem mat_00_r20_0_3 : aspis_statement.poseidon2.mat4_lazy_values 1532613776#u32 922096344#u32 1887447801#u32 1692993629#u32 = .ok (Array.make 4#usize [822023426#u32,2142208908#u32,571168374#u32,55954496#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 1532613776#u32 922096344#u32 1887447801#u32 1692993629#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r20_0_3
theorem mat_00_r20_1_3 : aspis_statement.poseidon2.mat4_lazy_values 1200093884#u32 1693756474#u32 2091918449#u32 2105912447#u32 = .ok (Array.make 4#usize [941869851#u32,84372744#u32,510522715#u32,860363234#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 1200093884#u32 1693756474#u32 2091918449#u32 2105912447#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r20_1_3
theorem mat_00_r20_2_3 : aspis_statement.poseidon2.mat4_lazy_values 1165328919#u32 1288290270#u32 1479852693#u32 597960162#u32 = .ok (Array.make 4#usize [1830890562#u32,189493112#u32,764754120#u32,1017599103#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 1165328919#u32 1288290270#u32 1479852693#u32 597960162#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r20_2_3
theorem mat_00_r20_3_3 : aspis_statement.poseidon2.mat4_lazy_values 1745023181#u32 208588786#u32 1523427080#u32 10052836#u32 = .ok (Array.make 4#usize [1354325342#u32,300083888#u32,735657341#u32,544740140#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 1745023181#u32 208588786#u32 1523427080#u32 10052836#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r20_3_3
theorem mat_00_r21_0_3 : aspis_statement.poseidon2.mat4_lazy_values 1625989309#u32 208255887#u32 468938866#u32 9392086#u32 = .ok (Array.make 4#usize [60109937#u32,1311226120#u32,652815539#u32,1278979558#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 1625989309#u32 208255887#u32 468938866#u32 9392086#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r21_0_3
theorem mat_00_r21_1_3 : aspis_statement.poseidon2.mat4_lazy_values 755085604#u32 1017084296#u32 422845192#u32 1066218195#u32 = .ok (Array.make 4#usize [1755520189#u32,829040673#u32,1521547575#u32,1542655396#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 755085604#u32 1017084296#u32 422845192#u32 1066218195#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r21_1_3
theorem mat_00_r21_2_3 : aspis_statement.poseidon2.mat4_lazy_values 1460123154#u32 853933283#u32 745456494#u32 2136351009#u32 = .ok (Array.make 4#usize [1921402719#u32,1098259270#u32,1624087864#u32,1662526669#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 1460123154#u32 853933283#u32 745456494#u32 2136351009#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r21_2_3
theorem mat_00_r21_3_3 : aspis_statement.poseidon2.mat4_lazy_values 150362295#u32 505797316#u32 1770924934#u32 495167583#u32 = .ok (Array.make 4#usize [1936725408#u32,527448371#u32,1388544934#u32,1570660654#u32]) := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 150362295#u32 505797316#u32 1770924934#u32 495167583#u32 (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms mat_00_r21_3_3
end AspisRefine.PoolHash3.Cert
end
