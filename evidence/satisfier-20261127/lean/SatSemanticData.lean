import SatDegreeCore
import SatFields

noncomputable section
namespace PTOP.Satisfier.Payment
open Aeneas Aeneas.Std ProverAspis
set_option autoImplicit false

def spPool : Array U8 32#usize :=
  Array.make 32#usize [1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8,1#u8] (by decide)

def spDeployment : Array U8 32#usize :=
  Array.make 32#usize [5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8] (by decide)

def spAnchor : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [71235157#u32,561336479#u32,2021715933#u32,831357912#u32,593948515#u32,110335229#u32,1732475008#u32,949858646#u32] (by decide)

def spNullifier : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [8526811#u32,109678668#u32,1639079956#u32,402852#u32,1893371776#u32,347120802#u32,331397657#u32,1970188241#u32] (by decide)

def spRecipient : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1443258150#u32,390107157#u32,739124880#u32,1925983251#u32,420127778#u32,800761649#u32,949547039#u32,74873928#u32] (by decide)

def spChange : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [109581603#u32,2018382657#u32,1175266929#u32,551563770#u32,389056008#u32,563172097#u32,1431420963#u32,351017421#u32] (by decide)

def spSourceRoot : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1201428963#u32,1296676114#u32,441891487#u32,1910121140#u32,602621674#u32,1294160489#u32,1878016864#u32,855887413#u32] (by decide)

def spNextRoot : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1915027034#u32,1282510897#u32,1183742216#u32,189326495#u32,737878707#u32,1491662218#u32,555560417#u32,611527247#u32] (by decide)

def spBefore0 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1438900896#u32,782233260#u32,1544844157#u32,891350894#u32,986827501#u32,300047813#u32,266092546#u32,1155026732#u32] (by decide)

def spBefore1 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [141619947#u32,1448060902#u32,524379093#u32,1944458907#u32,1832113773#u32,579270723#u32,752346270#u32,1038346536#u32] (by decide)

def spBefore2 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1119858538#u32,128294437#u32,939091034#u32,659145897#u32,1933666768#u32,903679201#u32,1182639487#u32,1398246146#u32] (by decide)

def spBefore3 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1057897051#u32,1132946363#u32,794377079#u32,1971564389#u32,1255722275#u32,926653737#u32,2031728153#u32,2024887573#u32] (by decide)

def spBefore4 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1410054462#u32,673771449#u32,940847521#u32,274330358#u32,1719505495#u32,1690439941#u32,203201419#u32,1855504616#u32] (by decide)

def spBefore5 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1442759752#u32,1540325866#u32,188964047#u32,101815282#u32,1883549730#u32,1774537487#u32,1306717763#u32,561084592#u32] (by decide)

def spBefore6 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [244193611#u32,984304317#u32,1467689208#u32,2063463197#u32,1766003332#u32,1300835127#u32,1578947755#u32,745931587#u32] (by decide)

def spBefore7 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [673192756#u32,38070812#u32,1453532835#u32,1340577407#u32,368420458#u32,1834405704#u32,270061815#u32,711700631#u32] (by decide)

def spBefore8 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [27092219#u32,1272373356#u32,998194489#u32,1458413288#u32,887470405#u32,1204987730#u32,864453460#u32,553704718#u32] (by decide)

def spBefore9 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1972918328#u32,1234090299#u32,977162835#u32,1704494754#u32,1617603773#u32,1819200880#u32,906453206#u32,1653526885#u32] (by decide)

def spBefore10 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [418360492#u32,472096212#u32,871749117#u32,98906847#u32,2026788776#u32,1504737042#u32,407274798#u32,1800828893#u32] (by decide)

def spBefore11 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [986339640#u32,660349625#u32,1012157959#u32,454024326#u32,987656904#u32,622864739#u32,1150440730#u32,1280042062#u32] (by decide)

def spBefore12 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [2118470693#u32,1706590589#u32,2128512933#u32,167263577#u32,409542414#u32,1323179656#u32,1880070613#u32,2053396184#u32] (by decide)

def spBefore13 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [260546973#u32,1375125357#u32,1584234519#u32,1097072342#u32,1685367984#u32,1070989054#u32,2113798037#u32,958210542#u32] (by decide)

def spBefore14 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1239966481#u32,992485427#u32,1397515674#u32,466658549#u32,2071909237#u32,712995354#u32,2047452742#u32,1680224983#u32] (by decide)

def spBefore15 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1796237568#u32,1862343136#u32,1954463912#u32,1190686266#u32,364700025#u32,46960257#u32,671215600#u32,1214723477#u32] (by decide)

def spBefore16 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1127845264#u32,662862400#u32,84021756#u32,995080286#u32,1419670571#u32,1966281459#u32,837284626#u32,2083375353#u32] (by decide)

def spBefore17 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1321679286#u32,782621548#u32,1415820264#u32,74436574#u32,776350425#u32,323154748#u32,429051705#u32,1299980413#u32] (by decide)

def spBefore18 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1519171444#u32,1235587172#u32,1671492368#u32,1449613582#u32,547369941#u32,1621086153#u32,266860322#u32,450526803#u32] (by decide)

def spBefore19 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [19381883#u32,1308966873#u32,251977766#u32,474343397#u32,2069732268#u32,1863820229#u32,152153379#u32,665567443#u32] (by decide)

def spBefore : Array (Array aspis_core.field.M31 8#usize) 20#usize :=
  Array.make 20#usize [spBefore0,spBefore1,spBefore2,spBefore3,spBefore4,spBefore5,spBefore6,spBefore7,spBefore8,spBefore9,spBefore10,spBefore11,spBefore12,spBefore13,spBefore14,spBefore15,spBefore16,spBefore17,spBefore18,spBefore19] (by decide)

def spAfter0 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1134794151#u32,415789335#u32,111944968#u32,1818281472#u32,628958070#u32,505282998#u32,905808425#u32,2134856457#u32] (by decide)

def spAfter1 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [141619947#u32,1448060902#u32,524379093#u32,1944458907#u32,1832113773#u32,579270723#u32,752346270#u32,1038346536#u32] (by decide)

def spAfter2 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1119858538#u32,128294437#u32,939091034#u32,659145897#u32,1933666768#u32,903679201#u32,1182639487#u32,1398246146#u32] (by decide)

def spAfter3 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1057897051#u32,1132946363#u32,794377079#u32,1971564389#u32,1255722275#u32,926653737#u32,2031728153#u32,2024887573#u32] (by decide)

def spAfter4 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1410054462#u32,673771449#u32,940847521#u32,274330358#u32,1719505495#u32,1690439941#u32,203201419#u32,1855504616#u32] (by decide)

def spAfter5 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1442759752#u32,1540325866#u32,188964047#u32,101815282#u32,1883549730#u32,1774537487#u32,1306717763#u32,561084592#u32] (by decide)

def spAfter6 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [244193611#u32,984304317#u32,1467689208#u32,2063463197#u32,1766003332#u32,1300835127#u32,1578947755#u32,745931587#u32] (by decide)

def spAfter7 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [673192756#u32,38070812#u32,1453532835#u32,1340577407#u32,368420458#u32,1834405704#u32,270061815#u32,711700631#u32] (by decide)

def spAfter8 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [27092219#u32,1272373356#u32,998194489#u32,1458413288#u32,887470405#u32,1204987730#u32,864453460#u32,553704718#u32] (by decide)

def spAfter9 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1972918328#u32,1234090299#u32,977162835#u32,1704494754#u32,1617603773#u32,1819200880#u32,906453206#u32,1653526885#u32] (by decide)

def spAfter10 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [418360492#u32,472096212#u32,871749117#u32,98906847#u32,2026788776#u32,1504737042#u32,407274798#u32,1800828893#u32] (by decide)

def spAfter11 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [986339640#u32,660349625#u32,1012157959#u32,454024326#u32,987656904#u32,622864739#u32,1150440730#u32,1280042062#u32] (by decide)

def spAfter12 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [2118470693#u32,1706590589#u32,2128512933#u32,167263577#u32,409542414#u32,1323179656#u32,1880070613#u32,2053396184#u32] (by decide)

def spAfter13 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [260546973#u32,1375125357#u32,1584234519#u32,1097072342#u32,1685367984#u32,1070989054#u32,2113798037#u32,958210542#u32] (by decide)

def spAfter14 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1239966481#u32,992485427#u32,1397515674#u32,466658549#u32,2071909237#u32,712995354#u32,2047452742#u32,1680224983#u32] (by decide)

def spAfter15 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1796237568#u32,1862343136#u32,1954463912#u32,1190686266#u32,364700025#u32,46960257#u32,671215600#u32,1214723477#u32] (by decide)

def spAfter16 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1127845264#u32,662862400#u32,84021756#u32,995080286#u32,1419670571#u32,1966281459#u32,837284626#u32,2083375353#u32] (by decide)

def spAfter17 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1321679286#u32,782621548#u32,1415820264#u32,74436574#u32,776350425#u32,323154748#u32,429051705#u32,1299980413#u32] (by decide)

def spAfter18 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1519171444#u32,1235587172#u32,1671492368#u32,1449613582#u32,547369941#u32,1621086153#u32,266860322#u32,450526803#u32] (by decide)

def spAfter19 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [19381883#u32,1308966873#u32,251977766#u32,474343397#u32,2069732268#u32,1863820229#u32,152153379#u32,665567443#u32] (by decide)

def spAfter : Array (Array aspis_core.field.M31 8#usize) 20#usize :=
  Array.make 20#usize [spAfter0,spAfter1,spAfter2,spAfter3,spAfter4,spAfter5,spAfter6,spAfter7,spAfter8,spAfter9,spAfter10,spAfter11,spAfter12,spAfter13,spAfter14,spAfter15,spAfter16,spAfter17,spAfter18,spAfter19] (by decide)

def semanticPublic : I3.DigestPublic where
  variant := .PrivateTransfer
  pool := spPool
  deployment_domain := spDeployment
  anchor := spAnchor
  nullifier := spNullifier
  asset_id := 77#u32
  recipient := some spRecipient
  change := spChange
  withdrawal_amount := none
  destination := none
  transition := { live_snapshot := {
    pool := spPool
    deployment_domain := spDeployment
    sequence := 0#u64
    next_pair_index := 0#u64
    current_root := spSourceRoot
    frontier := spBefore },
    candidate_afterstate := { next_pair_index := 1#u64,
      next_root := spNextRoot, next_frontier := spAfter } }

/-- The actual emitted terminal polynomial attached to the fixture public record. -/
def terminal := I3.terminal40 (I3.terminalTransport42 base (I3.canonicalEmbedding42 base)) semanticPublic

theorem semantic_index : semanticPublic.transition.live_snapshot.next_pair_index.val = 0 := by rfl
theorem semantic_variant : semanticPublic.variant = .PrivateTransfer := by rfl

#print axioms terminal
#print axioms semantic_index
#print axioms semantic_variant
end PTOP.Satisfier.Payment
end
