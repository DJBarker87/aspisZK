import RplSwapInterface
import HonestCallProgrammedComposition
import AspisRRRealCoupling
import AspisRRRealHidden
import AspisRRRealStatement
import AspisRRRealAssemble

/-! Re-exports soundness-lane law/transport interface declarations
(`AspisRR.RealCoupling.OracleResample`, `AspisRR.RealHidden.CoinResample`,
`AspisRR.RealStatement.{realLog,simLog}`, `AspisRR.RealAssemble.VisibleTransportFor`)
by direct import instead of copied declarations.
(`AspisRR.BlitzGlue.ExistingWalletProductTransport` is imported directly from
`AspisRRBlitzGlueAudit` where needed, keeping `RplVisibleTransport` below the
5 GiB Lean memory cap.) -/
