import P5.Joint
import P7.Air
import P7.Balance
import P7.Campaign
import P7.Chain
import P7.Completion
import P7.Contexts
import P7.Direction
import P7.Final
import P7.Indices
import P7.Oracle
import P7.Pencil
import P7.Points
import P7.Privacy
import P7.Quadratic
import P7.Rank
import P7.Reader
import P7.Sampling
import P7.Screen
import P7.Seeds
import P7.Sites
import P7.Spend
import P7.Tables
import P7.Transfer
import P7.Unpack
import P7.Validation
import P7.Values

set_option pp.proofs true

#check @V2.Sound.RO.Exchange.oracleOffer
#print axioms V2.Sound.RO.Exchange.oracleOffer

#check @V2.Sound.RO.Exchange.responseLaw
#print axioms V2.Sound.RO.Exchange.responseLaw

#check @V2.Sound.RO.Exchange.realisation
#print axioms V2.Sound.RO.Exchange.realisation

#check @V2.ZK.Hybrid.Lazy.jointV2
#print axioms V2.ZK.Hybrid.Lazy.jointV2

#check @V2.Sound.IOP.Payment.basisDot
#print axioms V2.Sound.IOP.Payment.basisDot

#check @V2.Sound.IOP.Payment.validatedLayout
#print axioms V2.Sound.IOP.Payment.validatedLayout

#check @V2.Sound.IOP.Payment.denominator
#print axioms V2.Sound.IOP.Payment.denominator

#check @V2.Sound.IOP.Payment.clearedEndpoint
#print axioms V2.Sound.IOP.Payment.clearedEndpoint

#check @V2.Sound.IOP.Payment.endpoint
#print axioms V2.Sound.IOP.Payment.endpoint

#check @V2.ZK.Concrete.lastInactive
#print axioms V2.ZK.Concrete.lastInactive

#check @V2.ZK.Concrete.available
#print axioms V2.ZK.Concrete.available

#check @V2.ZK.Concrete.unitColumn
#print axioms V2.ZK.Concrete.unitColumn

#check @V2.ZK.Concrete.adjusted
#print axioms V2.ZK.Concrete.adjusted

#check @V2.ZK.Concrete.selectedUnchanged
#print axioms V2.ZK.Concrete.selectedUnchanged

#check @V2.ZK.Concrete.balancedLaw
#print axioms V2.ZK.Concrete.balancedLaw

#check @V2.ZK.Campaign.hybrid
#print axioms V2.ZK.Campaign.hybrid

#check @V2.ZK.Campaign.campaign
#print axioms V2.ZK.Campaign.campaign

#check @V2.ZK.Honest.appendTest
#print axioms V2.ZK.Honest.appendTest

#check @V2.ZK.Honest.specialise
#print axioms V2.ZK.Honest.specialise

#check @V2.Sound.RO.Exchange.Strict.logged
#print axioms V2.Sound.RO.Exchange.Strict.logged

#check @V2.Sound.RO.Exchange.Strict.backwards
#print axioms V2.Sound.RO.Exchange.Strict.backwards

#check @V2.Sound.RO.Exchange.Strict.fromLog
#print axioms V2.Sound.RO.Exchange.Strict.fromLog

#check @V2.Sound.RO.Exchange.Strict.checked
#print axioms V2.Sound.RO.Exchange.Strict.checked

#check @V2.Sound.RO.Exchange.Strict.sameValue
#print axioms V2.Sound.RO.Exchange.Strict.sameValue

#check @V2.ZK.Campaign.one
#print axioms V2.ZK.Campaign.one

#check @V2.ZK.Campaign.many
#print axioms V2.ZK.Campaign.many

#check @V2.Sound.IOP.Payment.testDirection
#print axioms V2.Sound.IOP.Payment.testDirection

#check @V2.Sound.IOP.Payment.candidates
#print axioms V2.Sound.IOP.Payment.candidates

#check @V2.Sound.IOP.Payment.directions
#print axioms V2.Sound.IOP.Payment.directions

#check @V2.Sound.IOP.Payment.productBound
#print axioms V2.Sound.IOP.Payment.productBound

#check @V2.Sound.IOP.Payment.recordedErrors
#print axioms V2.Sound.IOP.Payment.recordedErrors

#check @V2.Sound.IOP.Payment.finalTests
#print axioms V2.Sound.IOP.Payment.finalTests

#check @V2.Sound.RO.Exchange.Strict.requestAt
#print axioms V2.Sound.RO.Exchange.Strict.requestAt

#check @V2.Sound.RO.Exchange.Strict.record
#print axioms V2.Sound.RO.Exchange.Strict.record

#check @V2.Sound.RO.Exchange.Strict.linked
#print axioms V2.Sound.RO.Exchange.Strict.linked

#check @V2.Sound.RO.Exchange.Strict.present
#print axioms V2.Sound.RO.Exchange.Strict.present

#check @V2.Sound.RO.Exchange.Strict.selected
#print axioms V2.Sound.RO.Exchange.Strict.selected

#check @V2.Sound.RO.Exchange.Strict.earlier
#print axioms V2.Sound.RO.Exchange.Strict.earlier

#check @V2.ZK.Hybrid.Lazy.Forest.coordinates
#print axioms V2.ZK.Hybrid.Lazy.Forest.coordinates

#check @V2.ZK.Hybrid.Lazy.Forest.adaptive
#print axioms V2.ZK.Hybrid.Lazy.Forest.adaptive

#check @V2.ZK.Honest.Trial.right
#print axioms V2.ZK.Honest.Trial.right

#check @V2.ZK.Honest.Trial.pencils
#print axioms V2.ZK.Honest.Trial.pencils

#check @V2.ZK.Honest.Trial.sections
#print axioms V2.ZK.Honest.Trial.sections

#check @V2.ZK.Honest.Trial.eta
#print axioms V2.ZK.Honest.Trial.eta

#check @V2.ZK.Honest.Trial.etaHidden
#print axioms V2.ZK.Honest.Trial.etaHidden

#check @V2.ZK.Honest.Trial.helperPair
#print axioms V2.ZK.Honest.Trial.helperPair

#check @V2.ZK.Hybrid.Lazy.stoppedPrivacy
#print axioms V2.ZK.Hybrid.Lazy.stoppedPrivacy

#check @V2.Sound.IOP.Cube.linear
#print axioms V2.Sound.IOP.Cube.linear

#check @V2.Sound.IOP.Cube.start
#print axioms V2.Sound.IOP.Cube.start

#check @V2.Sound.IOP.Cube.advance
#print axioms V2.Sound.IOP.Cube.advance

#check @V2.Sound.IOP.Cube.causal
#print axioms V2.Sound.IOP.Cube.causal

#check @V2.Sound.IOP.Cube.chain
#print axioms V2.Sound.IOP.Cube.chain

#check @V2.ZK.Honest.degreeRows
#print axioms V2.ZK.Honest.degreeRows

#check @V2.ZK.Honest.rankScreen
#print axioms V2.ZK.Honest.rankScreen

#check @V2.ZK.Honest.budgets
#print axioms V2.ZK.Honest.budgets

#check @V2.Sound.RO.Exchange.Strict.drawn
#print axioms V2.Sound.RO.Exchange.Strict.drawn

#check @V2.Sound.RO.Exchange.Strict.wiring
#print axioms V2.Sound.RO.Exchange.Strict.wiring

#check @V2.ZK.Hybrid.Lazy.stopped
#print axioms V2.ZK.Hybrid.Lazy.stopped

#check @V2.ZK.Honest.later
#print axioms V2.ZK.Honest.later

#check @V2.ZK.Honest.saved
#print axioms V2.ZK.Honest.saved

#check @V2.ZK.Honest.construct
#print axioms V2.ZK.Honest.construct

#check @V2.ZK.Hybrid.Lazy.Forest.nonceMaster
#print axioms V2.ZK.Hybrid.Lazy.Forest.nonceMaster

#check @V2.ZK.Hybrid.Lazy.Forest.nonceTree
#print axioms V2.ZK.Hybrid.Lazy.Forest.nonceTree

#check @V2.ZK.Hybrid.Lazy.Forest.tagDistinct
#print axioms V2.ZK.Hybrid.Lazy.Forest.tagDistinct

#check @V2.ZK.Hybrid.Lazy.Forest.different
#print axioms V2.ZK.Hybrid.Lazy.Forest.different

#check @V2.ZK.Hybrid.Lazy.Forest.masters
#print axioms V2.ZK.Hybrid.Lazy.Forest.masters

#check @V2.ZK.Hybrid.Lazy.Forest.treeKeys
#print axioms V2.ZK.Hybrid.Lazy.Forest.treeKeys

#check @V2.ZK.Hybrid.Lazy.Forest.seeds
#print axioms V2.ZK.Hybrid.Lazy.Forest.seeds

#check @V2.ZK.Hybrid.Lazy.Forest.seedSiteInj
#print axioms V2.ZK.Hybrid.Lazy.Forest.seedSiteInj

#check @V2.ZK.Hybrid.Lazy.Forest.countOther
#print axioms V2.ZK.Hybrid.Lazy.Forest.countOther

#check @V2.ZK.Hybrid.Lazy.Forest.tapesLaw
#print axioms V2.ZK.Hybrid.Lazy.Forest.tapesLaw

#check @V2.Sound.IOP.Payment.valueAt
#print axioms V2.Sound.IOP.Payment.valueAt

#check @V2.Sound.IOP.Payment.equations
#print axioms V2.Sound.IOP.Payment.equations

#check @V2.Sound.IOP.Payment.linksAt
#print axioms V2.Sound.IOP.Payment.linksAt

#check @V2.Sound.IOP.Payment.payout
#print axioms V2.Sound.IOP.Payment.payout

#check @V2.Sound.IOP.Payment.spend
#print axioms V2.Sound.IOP.Payment.spend

#check @V2.Sound.IOP.Payment.selectedTest
#print axioms V2.Sound.IOP.Payment.selectedTest

#check @V2.Sound.IOP.Payment.contractPrefix
#print axioms V2.Sound.IOP.Payment.contractPrefix

#check @V2.Sound.IOP.Payment.erasePrefix
#print axioms V2.Sound.IOP.Payment.erasePrefix

#check @V2.Sound.IOP.Payment.firstTable
#print axioms V2.Sound.IOP.Payment.firstTable

#check @V2.Sound.IOP.Payment.tables
#print axioms V2.Sound.IOP.Payment.tables

#check @V2.Sound.RO.Exchange.Strict.paths
#print axioms V2.Sound.RO.Exchange.Strict.paths

#check @V2.Sound.RO.Exchange.Strict.completeBytes
#print axioms V2.Sound.RO.Exchange.Strict.completeBytes

#check @V2.Sound.RO.Exchange.Strict.transfer
#print axioms V2.Sound.RO.Exchange.Strict.transfer

#check @V2.Sound.RO.Exchange.Strict.paymentBound
#print axioms V2.Sound.RO.Exchange.Strict.paymentBound

#check @V2.Sound.IOP.Payment.unpack
#print axioms V2.Sound.IOP.Payment.unpack

#check @V2.Sound.IOP.Payment.binaryRange
#print axioms V2.Sound.IOP.Payment.binaryRange

#check @V2.Sound.IOP.Payment.coefficient
#print axioms V2.Sound.IOP.Payment.coefficient

#check @V2.Sound.IOP.Payment.connected
#print axioms V2.Sound.IOP.Payment.connected

#check @V2.Sound.IOP.Payment.validated
#print axioms V2.Sound.IOP.Payment.validated

#check @V2.Sound.IOP.Payment.withdrawal
#print axioms V2.Sound.IOP.Payment.withdrawal

#check @V2.Sound.IOP.Payment.frontier
#print axioms V2.Sound.IOP.Payment.frontier

#check @V2.Sound.IOP.Payment.noWrap
#print axioms V2.Sound.IOP.Payment.noWrap

#check @V2.Sound.IOP.Payment.conservationNat
#print axioms V2.Sound.IOP.Payment.conservationNat

#check @V2.Sound.IOP.Payment.binaryLow
#print axioms V2.Sound.IOP.Payment.binaryLow

#check @V2.Sound.IOP.Payment.bitsLow
#print axioms V2.Sound.IOP.Payment.bitsLow

#check @V2.Sound.IOP.Payment.amountLow
#print axioms V2.Sound.IOP.Payment.amountLow

#check @V2.Sound.IOP.Payment.consLow
#print axioms V2.Sound.IOP.Payment.consLow

#check @V2.Sound.IOP.Payment.rangeOfBits
#print axioms V2.Sound.IOP.Payment.rangeOfBits

#check @V2.Sound.IOP.Payment.amountBound
#print axioms V2.Sound.IOP.Payment.amountBound

#check @V2.Sound.IOP.Payment.restBound
#print axioms V2.Sound.IOP.Payment.restBound

#check @V2.Sound.IOP.Payment.smallCells
#print axioms V2.Sound.IOP.Payment.smallCells

#check @V2.Sound.IOP.Payment.packed
#print axioms V2.Sound.IOP.Payment.packed

#check @V2.Sound.IOP.Payment.extract
#print axioms V2.Sound.IOP.Payment.extract

#check @V2.Sound.RO.Exchange.Strict.Read.mk
#check @V2.ZK.Campaign.Context.proof
#check @V2.Sound.IOP.Payment.completeAir
#print axioms V2.Sound.IOP.Payment.completeAir
#check @V2.ZK.Honest.Trial.pointsOf
#print axioms V2.ZK.Honest.Trial.pointsOf
