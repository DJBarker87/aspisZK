import SatDegreeCore
import SatFields

noncomputable section
namespace PTOP.Satisfier.Payment
open Aeneas Aeneas.Std ProverAspis
set_option autoImplicit false

def spPool : Array U8 32#usize :=
  Array.make 32#usize [79#u8,200#u8,213#u8,35#u8,75#u8,212#u8,35#u8,31#u8,108#u8,146#u8,126#u8,183#u8,246#u8,157#u8,56#u8,234#u8,52#u8,113#u8,96#u8,224#u8,24#u8,89#u8,23#u8,144#u8,66#u8,83#u8,241#u8,20#u8,106#u8,153#u8,129#u8,89#u8] (by decide)

def spDeployment : Array U8 32#usize :=
  Array.make 32#usize [5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8,5#u8] (by decide)

def spFeePayout : Array U8 32#usize :=
  Array.make 32#usize [170#u8,205#u8,131#u8,188#u8,153#u8,98#u8,177#u8,157#u8,210#u8,133#u8,154#u8,53#u8,165#u8,160#u8,87#u8,248#u8,76#u8,201#u8,250#u8,189#u8,238#u8,71#u8,82#u8,215#u8,166#u8,156#u8,67#u8,71#u8,99#u8,156#u8,141#u8,204#u8] (by decide)

def spDelivery : Array U8 32#usize :=
  Array.make 32#usize [63#u8,140#u8,220#u8,212#u8,34#u8,255#u8,4#u8,149#u8,148#u8,163#u8,33#u8,175#u8,107#u8,48#u8,149#u8,222#u8,247#u8,116#u8,61#u8,120#u8,113#u8,255#u8,139#u8,210#u8,64#u8,36#u8,44#u8,164#u8,106#u8,65#u8,18#u8,131#u8] (by decide)

def spAnchor : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [2059379731#u32,1417379874#u32,718417116#u32,1638506575#u32,1387621835#u32,335202640#u32,442775553#u32,1714805155#u32] (by decide)

def spNullifier : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [2105865864#u32,1114434808#u32,37598561#u32,1957142438#u32,906822242#u32,1763635415#u32,907557170#u32,374583352#u32] (by decide)

def spRecipient : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [150201529#u32,2016943842#u32,1227474155#u32,2112363975#u32,1802273340#u32,1692676002#u32,70036890#u32,1763100598#u32] (by decide)

def spChange : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1081574909#u32,1625685136#u32,1643468662#u32,267410686#u32,324801956#u32,227863808#u32,1064633986#u32,1831932785#u32] (by decide)

def spSourceRoot : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [186448409#u32,648554024#u32,1830671129#u32,688697332#u32,1619439316#u32,561880610#u32,1788086438#u32,788217916#u32] (by decide)

def spNextRoot : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [658624135#u32,1517094401#u32,1343193675#u32,1534510563#u32,1217321931#u32,1883478011#u32,405976385#u32,1068704129#u32] (by decide)

def spBefore0 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [563239216#u32,1178778958#u32,805785792#u32,551357048#u32,952635279#u32,402098192#u32,104988034#u32,1870439431#u32] (by decide)

def spBefore1 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [141619947#u32,1448060902#u32,524379093#u32,1944458907#u32,1832113773#u32,579270723#u32,752346270#u32,1038346536#u32] (by decide)

def spBefore2 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1119858538#u32,128294437#u32,939091034#u32,659145897#u32,1933666768#u32,903679201#u32,1182639487#u32,1398246146#u32] (by decide)

def spBefore3 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [636276895#u32,1895176199#u32,290946439#u32,2077215294#u32,246238298#u32,1426431202#u32,1048760007#u32,144520667#u32] (by decide)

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
  Array.make 8#usize [1438900896#u32,782233260#u32,1544844157#u32,891350894#u32,986827501#u32,300047813#u32,266092546#u32,1155026732#u32] (by decide)

def spAfter1 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1625043723#u32,987672678#u32,1323017544#u32,375641078#u32,375471340#u32,1636720959#u32,207746130#u32,1136086955#u32] (by decide)

def spAfter2 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [1119858538#u32,128294437#u32,939091034#u32,659145897#u32,1933666768#u32,903679201#u32,1182639487#u32,1398246146#u32] (by decide)

def spAfter3 : Array aspis_core.field.M31 8#usize :=
  Array.make 8#usize [636276895#u32,1895176199#u32,290946439#u32,2077215294#u32,246238298#u32,1426431202#u32,1048760007#u32,144520667#u32] (by decide)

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
  fee_amount := 37#u32
  fee_payout_token_account := spFeePayout
  delivery_digest := spDelivery
  anchor_sequence := 44#u64
  destination := none
  transition := ⟨⟨spPool,spDeployment,9#u64,9#u64,spSourceRoot,spBefore⟩,
    ⟨10#u64,spNextRoot,spAfter⟩⟩

/-- The actual emitted terminal polynomial attached to the real payment public record. -/
def terminal := I3.terminal40 (I3.terminalTransport42 base (I3.canonicalEmbedding42 base)) semanticPublic

theorem semantic_index : semanticPublic.transition.live_snapshot.next_pair_index.val = 9 := by rfl
theorem semantic_variant : semanticPublic.variant = .PrivateTransfer := by rfl
theorem semantic_fee : semanticPublic.fee_amount.val = 37 := by rfl

#print axioms terminal
#print axioms semantic_index
#print axioms semantic_variant
#print axioms semantic_fee
end PTOP.Satisfier.Payment
end
