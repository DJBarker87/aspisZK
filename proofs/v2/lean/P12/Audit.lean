import P12.Hashed
import P12.Liveness
import P12.Result

set_option format.width 110
set_option maxRecDepth 4096
set_option pp.proofs false

-- Allocation.lean
#check @V2.ZK.Campaign.Seeded.Online.Slots
#print axioms V2.ZK.Campaign.Seeded.Online.Slots
#check @V2.ZK.Campaign.Seeded.Online.reserve
#print axioms V2.ZK.Campaign.Seeded.Online.reserve
#check @V2.ZK.Campaign.Seeded.Online.injective
#print axioms V2.ZK.Campaign.Seeded.Online.injective
#check @V2.ZK.Campaign.Seeded.Online.coinsAt
#print axioms V2.ZK.Campaign.Seeded.Online.coinsAt
#check @V2.ZK.Campaign.Seeded.Online.apart
#print axioms V2.ZK.Campaign.Seeded.Online.apart
#check @V2.ZK.Campaign.Seeded.Online.separate
#print axioms V2.ZK.Campaign.Seeded.Online.separate
#check @V2.ZK.Campaign.Seeded.Online.allocate
#print axioms V2.ZK.Campaign.Seeded.Online.allocate

-- Assembly.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Fields
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Fields
#check @V2.ZK.Campaign.Seeded.Online.Wire.Reconstruct
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Reconstruct
#check @V2.ZK.Campaign.Seeded.Online.Wire.bundle
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.bundle
#check @V2.ZK.Campaign.Seeded.Online.Wire.tape
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.tape
#check @V2.ZK.Campaign.Seeded.Online.Wire.challenged
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.challenged
#check @V2.ZK.Campaign.Seeded.Online.Wire.nodes
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.nodes
#check @V2.ZK.Campaign.Seeded.Online.Wire.tree
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.tree
#check @V2.ZK.Campaign.Seeded.Online.Wire.leafLength
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.leafLength
#check @V2.ZK.Campaign.Seeded.Online.Wire.rowWords
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.rowWords
#check @V2.ZK.Campaign.Seeded.Online.Wire.contents
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.contents
#check @V2.ZK.Campaign.Seeded.Online.Wire.absorb
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.absorb
#check @V2.ZK.Campaign.Seeded.Online.Wire.publicLog
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.publicLog
#check @V2.ZK.Campaign.Seeded.Online.Wire.assemble
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.assemble

-- BaseOpen.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.coeffs
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.coeffs
#check @V2.ZK.Campaign.Seeded.Online.Wire.position
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.position
#check @V2.ZK.Campaign.Seeded.Online.Wire.leafEntry
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.leafEntry
#check @V2.ZK.Campaign.Seeded.Online.Wire.channels
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.channels
#check @V2.ZK.Campaign.Seeded.Online.Wire.matchNode
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.matchNode
#check @V2.ZK.Campaign.Seeded.Online.Wire.lookup
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.lookup
#check @V2.ZK.Campaign.Seeded.Online.Wire.opened
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.opened
#check @V2.ZK.Campaign.Seeded.Online.Wire.opens
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.opens

-- Basis.lean
#check @V2.ZK.Packed.Eval.BasisTo1
#print axioms V2.ZK.Packed.Eval.BasisTo1
#check @V2.ZK.Packed.Eval.BasisAt1
#print axioms V2.ZK.Packed.Eval.BasisAt1
#check @V2.ZK.Packed.Eval.BasisTo4
#print axioms V2.ZK.Packed.Eval.BasisTo4
#check @V2.ZK.Packed.Eval.BasisAt4
#print axioms V2.ZK.Packed.Eval.BasisAt4
#check @V2.ZK.Packed.Eval.BasisTo5
#print axioms V2.ZK.Packed.Eval.BasisTo5
#check @V2.ZK.Packed.Eval.BasisAt5
#print axioms V2.ZK.Packed.Eval.BasisAt5
#check @V2.ZK.Packed.Eval.BasisTo7
#print axioms V2.ZK.Packed.Eval.BasisTo7
#check @V2.ZK.Packed.Eval.BasisAt7
#print axioms V2.ZK.Packed.Eval.BasisAt7
#check @V2.ZK.Packed.Eval.BasisTo10
#print axioms V2.ZK.Packed.Eval.BasisTo10
#check @V2.ZK.Packed.Eval.BasisAt10
#print axioms V2.ZK.Packed.Eval.BasisAt10
#check @V2.ZK.Packed.Eval.BasisTo14
#print axioms V2.ZK.Packed.Eval.BasisTo14
#check @V2.ZK.Packed.Eval.BasisAt14
#print axioms V2.ZK.Packed.Eval.BasisAt14
#check @V2.ZK.Packed.Eval.BasisTo17
#print axioms V2.ZK.Packed.Eval.BasisTo17
#check @V2.ZK.Packed.Eval.BasisAt17
#print axioms V2.ZK.Packed.Eval.BasisAt17
#check @V2.ZK.Packed.Eval.BasisTo21
#print axioms V2.ZK.Packed.Eval.BasisTo21
#check @V2.ZK.Packed.Eval.BasisAt21
#print axioms V2.ZK.Packed.Eval.BasisAt21
#check @V2.ZK.Packed.Eval.BasisTo24
#print axioms V2.ZK.Packed.Eval.BasisTo24
#check @V2.ZK.Packed.Eval.BasisAt24
#print axioms V2.ZK.Packed.Eval.BasisAt24
#check @V2.ZK.Packed.Eval.BasisTo28
#print axioms V2.ZK.Packed.Eval.BasisTo28
#check @V2.ZK.Packed.Eval.BasisAt28
#print axioms V2.ZK.Packed.Eval.BasisAt28
#check @V2.ZK.Packed.Eval.BasisTo31
#print axioms V2.ZK.Packed.Eval.BasisTo31
#check @V2.ZK.Packed.Eval.BasisAt31
#print axioms V2.ZK.Packed.Eval.BasisAt31
#check @V2.ZK.Packed.Eval.BasisTo35
#print axioms V2.ZK.Packed.Eval.BasisTo35
#check @V2.ZK.Packed.Eval.BasisAt35
#print axioms V2.ZK.Packed.Eval.BasisAt35
#check @V2.ZK.Packed.Eval.BasisTo67
#print axioms V2.ZK.Packed.Eval.BasisTo67
#check @V2.ZK.Packed.Eval.BasisAt67
#print axioms V2.ZK.Packed.Eval.BasisAt67
#check @V2.ZK.Packed.Eval.BasisTo95
#print axioms V2.ZK.Packed.Eval.BasisTo95
#check @V2.ZK.Packed.Eval.BasisAt95
#print axioms V2.ZK.Packed.Eval.BasisAt95
#check @V2.ZK.Packed.Eval.BasisTo119
#print axioms V2.ZK.Packed.Eval.BasisTo119

-- Batch.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.baseWeight
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.baseWeight
#check @V2.ZK.Campaign.Seeded.Online.Wire.weighted
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.weighted
#check @V2.ZK.Campaign.Seeded.Online.Wire.baseSum
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.baseSum
#check @V2.ZK.Campaign.Seeded.Online.Wire.byComponent
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.byComponent
#check @V2.ZK.Campaign.Seeded.Online.Wire.weightRecovered
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.weightRecovered
#check @V2.ZK.Campaign.Seeded.Online.Wire.combine
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.combine
#check @V2.ZK.Campaign.Seeded.Online.Wire.batchBase
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.batchBase
#check @V2.ZK.Campaign.Seeded.Online.Wire.reference
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.reference

-- Bound.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Client
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Client
#check @V2.ZK.Campaign.Seeded.Online.Wire.client
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.client
#check @V2.ZK.Campaign.Seeded.Online.Wire.residual
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.residual
#check @V2.ZK.Campaign.Seeded.Online.Wire.available
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.available
#check @V2.ZK.Campaign.Seeded.Online.Wire.budget
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.budget

-- Campaign.lean
#check @V2.ZK.Campaign.Seeded.Online.Strategy
#print axioms V2.ZK.Campaign.Seeded.Online.Strategy
#check @V2.ZK.Campaign.Seeded.Online.instantiate
#print axioms V2.ZK.Campaign.Seeded.Online.instantiate
#check @V2.ZK.Campaign.Seeded.Online.simulator
#print axioms V2.ZK.Campaign.Seeded.Online.simulator
#check @V2.ZK.Campaign.Seeded.Online.extra
#print axioms V2.ZK.Campaign.Seeded.Online.extra
#check @V2.ZK.Campaign.Seeded.Online.average
#print axioms V2.ZK.Campaign.Seeded.Online.average
#check @V2.ZK.Campaign.Seeded.Online.online
#print axioms V2.ZK.Campaign.Seeded.Online.online
#check @V2.ZK.Campaign.Seeded.Online.start
#print axioms V2.ZK.Campaign.Seeded.Online.start
#check @V2.ZK.Campaign.Seeded.Online.campaign
#print axioms V2.ZK.Campaign.Seeded.Online.campaign
#check @V2.ZK.Campaign.Seeded.Online.adaptive
#print axioms V2.ZK.Campaign.Seeded.Online.adaptive

-- Capacity.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.absent
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.absent
#check @V2.ZK.Campaign.Seeded.Online.Wire.parents
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.parents
#check @V2.ZK.Campaign.Seeded.Online.Wire.used
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.used
#check @V2.ZK.Campaign.Seeded.Online.Wire.amount
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.amount
#check @V2.ZK.Campaign.Seeded.Online.Wire.cap
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.cap
#check @V2.ZK.Campaign.Seeded.Online.Wire.allowance
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.allowance
#check @V2.ZK.Campaign.Seeded.Online.Wire.countActive
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.countActive
#check @V2.ZK.Campaign.Seeded.Online.Wire.levels
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.levels
#check @V2.ZK.Campaign.Seeded.Online.Wire.capacities
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.capacities

-- Cells.lean
#check @V2.ZK.Packed.Eval.check
#print axioms V2.ZK.Packed.Eval.check
#check @V2.ZK.Packed.Eval.append
#print axioms V2.ZK.Packed.Eval.append
#check @V2.ZK.Packed.Eval.cells
#print axioms V2.ZK.Packed.Eval.cells

-- Certificates.lean
#check @V2.ZK.Packed.Eval.directEntries
#print axioms V2.ZK.Packed.Eval.directEntries
#check @V2.ZK.Packed.Eval.helperEntries
#print axioms V2.ZK.Packed.Eval.helperEntries
#check @V2.ZK.Packed.Eval.traceEntries
#print axioms V2.ZK.Packed.Eval.traceEntries
#check @V2.ZK.Packed.Eval.tests
#print axioms V2.ZK.Packed.Eval.tests
#check @V2.ZK.Packed.Eval.uniform
#print axioms V2.ZK.Packed.Eval.uniform

-- Circle.lean
#check @V2.ZK.Packed.Eval.Five.den
#print axioms V2.ZK.Packed.Eval.Five.den
#check @V2.ZK.Packed.Eval.Five.inverse
#print axioms V2.ZK.Packed.Eval.Five.inverse
#check @V2.ZK.Packed.Eval.Five.inverse_ok
#print axioms V2.ZK.Packed.Eval.Five.inverse_ok
#check @V2.ZK.Packed.Eval.Five.den_eq
#print axioms V2.ZK.Packed.Eval.Five.den_eq
#check @V2.ZK.Packed.Eval.Five.inv_eq
#print axioms V2.ZK.Packed.Eval.Five.inv_eq
#check @V2.ZK.Packed.Eval.Five.sq
#print axioms V2.ZK.Packed.Eval.Five.sq
#check @V2.ZK.Packed.Eval.Five.sq_eq
#print axioms V2.ZK.Packed.Eval.Five.sq_eq
#check @V2.ZK.Packed.Eval.Five.stepQ
#print axioms V2.ZK.Packed.Eval.Five.stepQ
#check @V2.ZK.Packed.Eval.Five.step_eq
#print axioms V2.ZK.Packed.Eval.Five.step_eq
#check @V2.ZK.Packed.Eval.Five.lineQ
#print axioms V2.ZK.Packed.Eval.Five.lineQ
#check @V2.ZK.Packed.Eval.Five.line_eq
#print axioms V2.ZK.Packed.Eval.Five.line_eq
#check @V2.ZK.Packed.Eval.Five.lateQ
#print axioms V2.ZK.Packed.Eval.Five.lateQ
#check @V2.ZK.Packed.Eval.Five.lateQ_eq
#print axioms V2.ZK.Packed.Eval.Five.lateQ_eq

-- Combined.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.batchRest
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.batchRest
#check @V2.ZK.Campaign.Seeded.Online.Wire.compressed
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.compressed
#check @V2.ZK.Campaign.Seeded.Online.Wire.columns
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.columns
#check @V2.ZK.Campaign.Seeded.Online.Wire.batched
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.batched

-- Decoder.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.PublicPayment
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.PublicPayment
#check @V2.ZK.Campaign.Seeded.Online.Wire.statement
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.statement
#check @V2.ZK.Campaign.Seeded.Online.Wire.statementBytes
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.statementBytes
#check @V2.ZK.Campaign.Seeded.Online.Wire.points
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.points
#check @V2.ZK.Campaign.Seeded.Online.Wire.decode
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.decode
#check @V2.ZK.Campaign.Seeded.Online.Wire.renderPayment
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.renderPayment
#check @V2.ZK.Campaign.Seeded.Online.Wire.hasSize
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.hasSize
#check @V2.ZK.Campaign.Seeded.Online.Wire.publicSimulator
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.publicSimulator
#check @V2.ZK.Campaign.Seeded.Online.Wire.simulatorSize
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.simulatorSize
#check @V2.ZK.Campaign.Seeded.Online.Wire.projectedBound
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.projectedBound
#check @V2.ZK.Campaign.Seeded.Online.Wire.campaignBound
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.campaignBound

-- Degree.lean
#check @V2.ZK.Concrete.Fibre.Four.component
#print axioms V2.ZK.Concrete.Fibre.Four.component
#check @V2.ZK.Concrete.Fibre.Four.componentValue
#print axioms V2.ZK.Concrete.Fibre.Four.componentValue
#check @V2.ZK.Concrete.Fibre.Four.project
#print axioms V2.ZK.Concrete.Fibre.Four.project
#check @V2.ZK.Concrete.Fibre.Four.multiplier
#print axioms V2.ZK.Concrete.Fibre.Four.multiplier
#check @V2.ZK.Concrete.Fibre.Four.nonzero
#print axioms V2.ZK.Concrete.Fibre.Four.nonzero
#check @V2.ZK.Concrete.Fibre.Four.cost
#print axioms V2.ZK.Concrete.Fibre.Four.cost
#check @V2.ZK.Concrete.Fibre.Four.entry
#print axioms V2.ZK.Concrete.Fibre.Four.entry
#check @V2.ZK.Concrete.Fibre.Four.degree
#print axioms V2.ZK.Concrete.Fibre.Four.degree
#check @V2.ZK.Concrete.Fibre.Four.polynomial
#print axioms V2.ZK.Concrete.Fibre.Four.polynomial

-- Direct.lean
#check @V2.ZK.Packed.Eval.DirectTo8
#print axioms V2.ZK.Packed.Eval.DirectTo8
#check @V2.ZK.Packed.Eval.DirectAt8
#print axioms V2.ZK.Packed.Eval.DirectAt8
#check @V2.ZK.Packed.Eval.DirectTo40
#print axioms V2.ZK.Packed.Eval.DirectTo40
#check @V2.ZK.Packed.Eval.DirectAt40
#print axioms V2.ZK.Packed.Eval.DirectAt40
#check @V2.ZK.Packed.Eval.DirectTo72
#print axioms V2.ZK.Packed.Eval.DirectTo72
#check @V2.ZK.Packed.Eval.DirectAt72
#print axioms V2.ZK.Packed.Eval.DirectAt72
#check @V2.ZK.Packed.Eval.DirectTo101
#print axioms V2.ZK.Packed.Eval.DirectTo101
#check @V2.ZK.Packed.Eval.DirectAt101
#print axioms V2.ZK.Packed.Eval.DirectAt101
#check @V2.ZK.Packed.Eval.DirectTo136
#print axioms V2.ZK.Packed.Eval.DirectTo136
#check @V2.ZK.Packed.Eval.DirectAt136
#print axioms V2.ZK.Packed.Eval.DirectAt136
#check @V2.ZK.Packed.Eval.DirectTo144
#print axioms V2.ZK.Packed.Eval.DirectTo144
#check @V2.ZK.Packed.Eval.DirectAt144
#print axioms V2.ZK.Packed.Eval.DirectAt144
#check @V2.ZK.Packed.Eval.DirectTo180
#print axioms V2.ZK.Packed.Eval.DirectTo180
#check @V2.ZK.Packed.Eval.DirectAt180
#print axioms V2.ZK.Packed.Eval.DirectAt180
#check @V2.ZK.Packed.Eval.DirectTo220
#print axioms V2.ZK.Packed.Eval.DirectTo220
#check @V2.ZK.Packed.Eval.DirectAt220
#print axioms V2.ZK.Packed.Eval.DirectAt220
#check @V2.ZK.Packed.Eval.DirectTo255
#print axioms V2.ZK.Packed.Eval.DirectTo255
#check @V2.ZK.Packed.Eval.DirectTo257
#print axioms V2.ZK.Packed.Eval.DirectTo257
#check @V2.ZK.Packed.Eval.DirectTo259
#print axioms V2.ZK.Packed.Eval.DirectTo259
#check @V2.ZK.Packed.Eval.DirectTo261
#print axioms V2.ZK.Packed.Eval.DirectTo261
#check @V2.ZK.Packed.Eval.DirectTo263
#print axioms V2.ZK.Packed.Eval.DirectTo263
#check @V2.ZK.Packed.Eval.DirectTo265
#print axioms V2.ZK.Packed.Eval.DirectTo265
#check @V2.ZK.Packed.Eval.DirectTo267
#print axioms V2.ZK.Packed.Eval.DirectTo267
#check @V2.ZK.Packed.Eval.DirectTo269
#print axioms V2.ZK.Packed.Eval.DirectTo269
#check @V2.ZK.Packed.Eval.DirectAt269
#print axioms V2.ZK.Packed.Eval.DirectAt269
#check @V2.ZK.Packed.Eval.DirectTo294
#print axioms V2.ZK.Packed.Eval.DirectTo294
#check @V2.ZK.Packed.Eval.DirectAt294
#print axioms V2.ZK.Packed.Eval.DirectAt294
#check @V2.ZK.Packed.Eval.DirectTo319
#print axioms V2.ZK.Packed.Eval.DirectTo319

-- Entries.lean
#check @V2.ZK.Packed.Eval.dCell
#print axioms V2.ZK.Packed.Eval.dCell
#check @V2.ZK.Packed.Eval.hPair
#print axioms V2.ZK.Packed.Eval.hPair
#check @V2.ZK.Packed.Eval.fixedD
#print axioms V2.ZK.Packed.Eval.fixedD
#check @V2.ZK.Packed.Eval.dFold
#print axioms V2.ZK.Packed.Eval.dFold
#check @V2.ZK.Packed.Eval.hFold
#print axioms V2.ZK.Packed.Eval.hFold
#check @V2.ZK.Packed.Eval.dEntry
#print axioms V2.ZK.Packed.Eval.dEntry
#check @V2.ZK.Packed.Eval.hEntry
#print axioms V2.ZK.Packed.Eval.hEntry

-- Exposure.lean
#check @V2.ZK.Campaign.Seeded.Online.request
#print axioms V2.ZK.Campaign.Seeded.Online.request
#check @V2.ZK.Campaign.Seeded.Online.Future
#print axioms V2.ZK.Campaign.Seeded.Online.Future
#check @V2.ZK.Campaign.Seeded.Online.follow
#print axioms V2.ZK.Campaign.Seeded.Online.follow
#check @V2.ZK.Campaign.Seeded.Online.law
#print axioms V2.ZK.Campaign.Seeded.Online.law
#check @V2.ZK.Campaign.Seeded.Online.exposure
#print axioms V2.ZK.Campaign.Seeded.Online.exposure
#check @V2.ZK.Campaign.Seeded.Online.risk
#print axioms V2.ZK.Campaign.Seeded.Online.risk
#check @V2.ZK.Campaign.Seeded.Online.agreement
#print axioms V2.ZK.Campaign.Seeded.Online.agreement
#check @V2.ZK.Campaign.Seeded.Online.compare
#print axioms V2.ZK.Campaign.Seeded.Online.compare

-- Fast.lean
#check @V2.ZK.Packed.Eval.shortDual
#print axioms V2.ZK.Packed.Eval.shortDual
#check @V2.ZK.Packed.Eval.shortFold
#print axioms V2.ZK.Packed.Eval.shortFold
#check @V2.ZK.Packed.Eval.fastD
#print axioms V2.ZK.Packed.Eval.fastD
#check @V2.ZK.Packed.Eval.fastH
#print axioms V2.ZK.Packed.Eval.fastH
#check @V2.ZK.Packed.Eval.short_eq
#print axioms V2.ZK.Packed.Eval.short_eq
#check @V2.ZK.Packed.Eval.fastD_eq
#print axioms V2.ZK.Packed.Eval.fastD_eq
#check @V2.ZK.Packed.Eval.fastH_eq
#print axioms V2.ZK.Packed.Eval.fastH_eq

-- Fibre.lean
#check @V2.ZK.Honest.Trial.Four.varying
#print axioms V2.ZK.Honest.Trial.Four.varying
#check @V2.ZK.Honest.Trial.Four.miss
#print axioms V2.ZK.Honest.Trial.Four.miss
#check @V2.ZK.Honest.Trial.Four.scanCost
#print axioms V2.ZK.Honest.Trial.Four.scanCost
#check @V2.ZK.Honest.Trial.Four.cost
#print axioms V2.ZK.Honest.Trial.Four.cost
#check @V2.ZK.Honest.Trial.Four.upper
#print axioms V2.ZK.Honest.Trial.Four.upper

-- FinalRounds.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.mixers
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.mixers
#check @V2.ZK.Campaign.Seeded.Online.Wire.relationWeight
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.relationWeight
#check @V2.ZK.Campaign.Seeded.Online.Wire.queryWeight
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.queryWeight
#check @V2.ZK.Campaign.Seeded.Online.Wire.foldedMessage
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.foldedMessage
#check @V2.ZK.Campaign.Seeded.Online.Wire.dot64
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.dot64
#check @V2.ZK.Campaign.Seeded.Online.Wire.claims
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.claims
#check @V2.ZK.Campaign.Seeded.Online.Wire.dualVector
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.dualVector
#check @V2.ZK.Campaign.Seeded.Online.Wire.reducePairs
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.reducePairs
#check @V2.ZK.Campaign.Seeded.Online.Wire.certificateAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.certificateAt
#check @V2.ZK.Campaign.Seeded.Online.Wire.quadratic
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.quadratic
#check @V2.ZK.Campaign.Seeded.Online.Wire.degree
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.degree
#check @V2.ZK.Campaign.Seeded.Online.Wire.wide
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.wide

-- FoldOpen.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.foldedSite
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.foldedSite
#check @V2.ZK.Campaign.Seeded.Online.Wire.asLeaf
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.asLeaf
#check @V2.ZK.Campaign.Seeded.Online.Wire.atSibling
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.atSibling
#check @V2.ZK.Campaign.Seeded.Online.Wire.opensFold
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.opensFold
#check @V2.ZK.Campaign.Seeded.Online.Wire.limb
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.limb
#check @V2.ZK.Campaign.Seeded.Online.Wire.restore
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.restore
#check @V2.ZK.Campaign.Seeded.Online.Wire.addBack
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.addBack

-- FoldValue.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.evalFold
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.evalFold
#check @V2.ZK.Campaign.Seeded.Online.Wire.basisAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.basisAt
#check @V2.ZK.Campaign.Seeded.Online.Wire.reduced
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.reduced
#check @V2.ZK.Campaign.Seeded.Online.Wire.evaluation
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.evaluation

-- Folds.lean
#check @V2.ZK.Packed.Eval.full
#print axioms V2.ZK.Packed.Eval.full
#check @V2.ZK.Packed.Eval.full_eq
#print axioms V2.ZK.Packed.Eval.full_eq
#check @V2.ZK.Packed.Eval.dualAt
#print axioms V2.ZK.Packed.Eval.dualAt
#check @V2.ZK.Packed.Eval.dualPair
#print axioms V2.ZK.Packed.Eval.dualPair
#check @V2.ZK.Packed.Eval.fold
#print axioms V2.ZK.Packed.Eval.fold
#check @V2.ZK.Packed.Eval.dualAt_eq
#print axioms V2.ZK.Packed.Eval.dualAt_eq
#check @V2.ZK.Packed.Eval.dualPair_eq
#print axioms V2.ZK.Packed.Eval.dualPair_eq
#check @V2.ZK.Packed.Eval.fold_eq
#print axioms V2.ZK.Packed.Eval.fold_eq

-- FrameSize.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.bytesIn
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.bytesIn
#check @V2.ZK.Campaign.Seeded.Online.Wire.lengthContents
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.lengthContents
#check @V2.ZK.Campaign.Seeded.Online.Wire.segment
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.segment
#check @V2.ZK.Campaign.Seeded.Online.Wire.frameSize
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.frameSize
#check @V2.ZK.Campaign.Seeded.Online.Wire.combined
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.combined
#check @V2.ZK.Campaign.Seeded.Online.Wire.rows
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.rows

-- Guard.lean
#check @V2.ZK.Campaign.Seeded.Online.Same
#print axioms V2.ZK.Campaign.Seeded.Online.Same
#check @V2.ZK.Campaign.Seeded.Online.gates
#print axioms V2.ZK.Campaign.Seeded.Online.gates
#check @V2.ZK.Campaign.Seeded.Online.presence
#print axioms V2.ZK.Campaign.Seeded.Online.presence
#check @V2.ZK.Campaign.Seeded.Online.clean
#print axioms V2.ZK.Campaign.Seeded.Online.clean
#check @V2.ZK.Campaign.Seeded.Online.update
#print axioms V2.ZK.Campaign.Seeded.Online.update
#check @V2.ZK.Campaign.Seeded.Online.synchronised
#print axioms V2.ZK.Campaign.Seeded.Online.synchronised
#check @V2.ZK.Campaign.Seeded.Online.control
#print axioms V2.ZK.Campaign.Seeded.Online.control
#check @V2.ZK.Campaign.Seeded.Online.guard
#print axioms V2.ZK.Campaign.Seeded.Online.guard

-- Hashed.lean
#check @V2.ZK.Campaign.Seeded.Online.decisions
#print axioms V2.ZK.Campaign.Seeded.Online.decisions
#check @V2.ZK.Campaign.Seeded.Online.hashed
#print axioms V2.ZK.Campaign.Seeded.Online.hashed
#check @V2.ZK.Campaign.Seeded.Online.collisions
#print axioms V2.ZK.Campaign.Seeded.Online.collisions
#check @V2.ZK.Campaign.Seeded.Online.coupled
#print axioms V2.ZK.Campaign.Seeded.Online.coupled
#check @V2.ZK.Campaign.Seeded.Online.hashedGuard
#print axioms V2.ZK.Campaign.Seeded.Online.hashedGuard

-- High.lean
#check @V2.ZK.Packed.Eval.HighTo8
#print axioms V2.ZK.Packed.Eval.HighTo8
#check @V2.ZK.Packed.Eval.HighAt8
#print axioms V2.ZK.Packed.Eval.HighAt8
#check @V2.ZK.Packed.Eval.HighTo40
#print axioms V2.ZK.Packed.Eval.HighTo40
#check @V2.ZK.Packed.Eval.HighAt40
#print axioms V2.ZK.Packed.Eval.HighAt40
#check @V2.ZK.Packed.Eval.HighTo73
#print axioms V2.ZK.Packed.Eval.HighTo73
#check @V2.ZK.Packed.Eval.HighAt73
#print axioms V2.ZK.Packed.Eval.HighAt73
#check @V2.ZK.Packed.Eval.HighTo100
#print axioms V2.ZK.Packed.Eval.HighTo100
#check @V2.ZK.Packed.Eval.HighAt100
#print axioms V2.ZK.Packed.Eval.HighAt100
#check @V2.ZK.Packed.Eval.HighTo108
#print axioms V2.ZK.Packed.Eval.HighTo108
#check @V2.ZK.Packed.Eval.HighAt108
#print axioms V2.ZK.Packed.Eval.HighAt108
#check @V2.ZK.Packed.Eval.HighTo110
#print axioms V2.ZK.Packed.Eval.HighTo110
#check @V2.ZK.Packed.Eval.HighAt110
#print axioms V2.ZK.Packed.Eval.HighAt110
#check @V2.ZK.Packed.Eval.HighTo112
#print axioms V2.ZK.Packed.Eval.HighTo112
#check @V2.ZK.Packed.Eval.HighAt112
#print axioms V2.ZK.Packed.Eval.HighAt112
#check @V2.ZK.Packed.Eval.HighTo114
#print axioms V2.ZK.Packed.Eval.HighTo114
#check @V2.ZK.Packed.Eval.HighAt114
#print axioms V2.ZK.Packed.Eval.HighAt114
#check @V2.ZK.Packed.Eval.HighTo140
#print axioms V2.ZK.Packed.Eval.HighTo140
#check @V2.ZK.Packed.Eval.HighAt140
#print axioms V2.ZK.Packed.Eval.HighAt140
#check @V2.ZK.Packed.Eval.HighTo160
#print axioms V2.ZK.Packed.Eval.HighTo160
#check @V2.ZK.Packed.Eval.HighAt160
#print axioms V2.ZK.Packed.Eval.HighAt160
#check @V2.ZK.Packed.Eval.HighTo162
#print axioms V2.ZK.Packed.Eval.HighTo162
#check @V2.ZK.Packed.Eval.HighAt162
#print axioms V2.ZK.Packed.Eval.HighAt162
#check @V2.ZK.Packed.Eval.HighTo164
#print axioms V2.ZK.Packed.Eval.HighTo164
#check @V2.ZK.Packed.Eval.HighAt164
#print axioms V2.ZK.Packed.Eval.HighAt164
#check @V2.ZK.Packed.Eval.HighTo166
#print axioms V2.ZK.Packed.Eval.HighTo166
#check @V2.ZK.Packed.Eval.HighAt166
#print axioms V2.ZK.Packed.Eval.HighAt166
#check @V2.ZK.Packed.Eval.HighTo168
#print axioms V2.ZK.Packed.Eval.HighTo168
#check @V2.ZK.Packed.Eval.HighAt168
#print axioms V2.ZK.Packed.Eval.HighAt168
#check @V2.ZK.Packed.Eval.HighTo170
#print axioms V2.ZK.Packed.Eval.HighTo170
#check @V2.ZK.Packed.Eval.HighAt170
#print axioms V2.ZK.Packed.Eval.HighAt170
#check @V2.ZK.Packed.Eval.HighTo190
#print axioms V2.ZK.Packed.Eval.HighTo190
#check @V2.ZK.Packed.Eval.HighAt190
#print axioms V2.ZK.Packed.Eval.HighAt190
#check @V2.ZK.Packed.Eval.HighTo209
#print axioms V2.ZK.Packed.Eval.HighTo209

-- Interface.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Codes
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Codes
#check @V2.ZK.Campaign.Seeded.Online.Wire.result
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.result
#check @V2.ZK.Campaign.Seeded.Online.Wire.code
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.code
#check @V2.ZK.Campaign.Seeded.Online.Wire.gather
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.gather
#check @V2.ZK.Campaign.Seeded.Online.Wire.belongs
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.belongs
#check @V2.ZK.Campaign.Seeded.Online.Wire.footprint
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.footprint
#check @V2.ZK.Campaign.Seeded.Online.Wire.interact
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.interact
#check @V2.ZK.Campaign.Seeded.Online.Wire.bindSame
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.bindSame
#check @V2.ZK.Campaign.Seeded.Online.Wire.consistent
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.consistent

-- Join.lean
#check @V2.ZK.Campaign.Seeded.Online.integrated
#print axioms V2.ZK.Campaign.Seeded.Online.integrated
#check @V2.ZK.Campaign.Seeded.Online.castIdeal
#print axioms V2.ZK.Campaign.Seeded.Online.castIdeal
#check @V2.ZK.Campaign.Seeded.Online.askIdeal
#print axioms V2.ZK.Campaign.Seeded.Online.askIdeal
#check @V2.ZK.Campaign.Seeded.Online.stepAsk
#print axioms V2.ZK.Campaign.Seeded.Online.stepAsk
#check @V2.ZK.Campaign.Seeded.Online.emit
#print axioms V2.ZK.Campaign.Seeded.Online.emit
#check @V2.ZK.Campaign.Seeded.Online.payIdeal
#print axioms V2.ZK.Campaign.Seeded.Online.payIdeal
#check @V2.ZK.Campaign.Seeded.Online.ask
#print axioms V2.ZK.Campaign.Seeded.Online.ask
#check @V2.ZK.Campaign.Seeded.Online.runPayment
#print axioms V2.ZK.Campaign.Seeded.Online.runPayment
#check @V2.ZK.Campaign.Seeded.Online.pay
#print axioms V2.ZK.Campaign.Seeded.Online.pay

-- JointOpen.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.jointPos
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.jointPos
#check @V2.ZK.Campaign.Seeded.Online.Wire.atCol
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.atCol
#check @V2.ZK.Campaign.Seeded.Online.Wire.face
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.face
#check @V2.ZK.Campaign.Seeded.Online.Wire.sub
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.sub
#check @V2.ZK.Campaign.Seeded.Online.Wire.low
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.low
#check @V2.ZK.Campaign.Seeded.Online.Wire.scatter
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.scatter
#check @V2.ZK.Campaign.Seeded.Online.Wire.scattered
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.scattered
#check @V2.ZK.Campaign.Seeded.Online.Wire.together
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.together
#check @V2.ZK.Campaign.Seeded.Online.Wire.agreement
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.agreement

-- LastD.lean
#check @V2.ZK.Packed.Eval.DirectAt255
#print axioms V2.ZK.Packed.Eval.DirectAt255
#check @V2.ZK.Packed.Eval.DirectAt257
#print axioms V2.ZK.Packed.Eval.DirectAt257
#check @V2.ZK.Packed.Eval.DirectAt259
#print axioms V2.ZK.Packed.Eval.DirectAt259
#check @V2.ZK.Packed.Eval.DirectAt261
#print axioms V2.ZK.Packed.Eval.DirectAt261
#check @V2.ZK.Packed.Eval.DirectAt263
#print axioms V2.ZK.Packed.Eval.DirectAt263
#check @V2.ZK.Packed.Eval.DirectAt265
#print axioms V2.ZK.Packed.Eval.DirectAt265
#check @V2.ZK.Packed.Eval.DirectAt267
#print axioms V2.ZK.Packed.Eval.DirectAt267

-- Layout.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.leafParts
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.leafParts
#check @V2.ZK.Campaign.Seeded.Online.Wire.unpackOpening
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.unpackOpening
#check @V2.ZK.Campaign.Seeded.Online.Wire.wellFormed
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.wellFormed

-- Leaves.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.jointOpened
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.jointOpened
#check @V2.ZK.Campaign.Seeded.Online.Wire.jointOpens
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.jointOpens
#check @V2.ZK.Campaign.Seeded.Online.Wire.first
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.first
#check @V2.ZK.Campaign.Seeded.Online.Wire.second
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.second
#check @V2.ZK.Campaign.Seeded.Online.Wire.firstCol
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.firstCol
#check @V2.ZK.Campaign.Seeded.Online.Wire.secondCol
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.secondCol
#check @V2.ZK.Campaign.Seeded.Online.Wire.firstWord
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.firstWord
#check @V2.ZK.Campaign.Seeded.Online.Wire.secondWord
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.secondWord
#check @V2.ZK.Campaign.Seeded.Online.Wire.Remaining
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Remaining
#check @V2.ZK.Campaign.Seeded.Online.Wire.Complete
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Complete
#check @V2.ZK.Campaign.Seeded.Online.Wire.recover
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.recover

-- Liveness.lean
#check @V2.ZK.Campaign.Seeded.Online.aborted
#print axioms V2.ZK.Campaign.Seeded.Online.aborted
#check @V2.ZK.Campaign.Seeded.Online.retryCeiling
#print axioms V2.ZK.Campaign.Seeded.Online.retryCeiling
#check @V2.ZK.Campaign.Seeded.Online.liveness
#print axioms V2.ZK.Campaign.Seeded.Online.liveness

-- Low.lean
#check @V2.ZK.Packed.Eval.LowTo8
#print axioms V2.ZK.Packed.Eval.LowTo8
#check @V2.ZK.Packed.Eval.LowAt8
#print axioms V2.ZK.Packed.Eval.LowAt8
#check @V2.ZK.Packed.Eval.LowTo40
#print axioms V2.ZK.Packed.Eval.LowTo40
#check @V2.ZK.Packed.Eval.LowAt40
#print axioms V2.ZK.Packed.Eval.LowAt40
#check @V2.ZK.Packed.Eval.LowTo73
#print axioms V2.ZK.Packed.Eval.LowTo73
#check @V2.ZK.Packed.Eval.LowAt73
#print axioms V2.ZK.Packed.Eval.LowAt73
#check @V2.ZK.Packed.Eval.LowTo100
#print axioms V2.ZK.Packed.Eval.LowTo100
#check @V2.ZK.Packed.Eval.LowAt100
#print axioms V2.ZK.Packed.Eval.LowAt100
#check @V2.ZK.Packed.Eval.LowTo108
#print axioms V2.ZK.Packed.Eval.LowTo108
#check @V2.ZK.Packed.Eval.LowAt108
#print axioms V2.ZK.Packed.Eval.LowAt108
#check @V2.ZK.Packed.Eval.LowTo110
#print axioms V2.ZK.Packed.Eval.LowTo110
#check @V2.ZK.Packed.Eval.LowAt110
#print axioms V2.ZK.Packed.Eval.LowAt110
#check @V2.ZK.Packed.Eval.LowTo112
#print axioms V2.ZK.Packed.Eval.LowTo112
#check @V2.ZK.Packed.Eval.LowAt112
#print axioms V2.ZK.Packed.Eval.LowAt112
#check @V2.ZK.Packed.Eval.LowTo114
#print axioms V2.ZK.Packed.Eval.LowTo114
#check @V2.ZK.Packed.Eval.LowAt114
#print axioms V2.ZK.Packed.Eval.LowAt114
#check @V2.ZK.Packed.Eval.LowTo140
#print axioms V2.ZK.Packed.Eval.LowTo140
#check @V2.ZK.Packed.Eval.LowAt140
#print axioms V2.ZK.Packed.Eval.LowAt140
#check @V2.ZK.Packed.Eval.LowTo160
#print axioms V2.ZK.Packed.Eval.LowTo160
#check @V2.ZK.Packed.Eval.LowAt160
#print axioms V2.ZK.Packed.Eval.LowAt160
#check @V2.ZK.Packed.Eval.LowTo162
#print axioms V2.ZK.Packed.Eval.LowTo162
#check @V2.ZK.Packed.Eval.LowAt162
#print axioms V2.ZK.Packed.Eval.LowAt162
#check @V2.ZK.Packed.Eval.LowTo164
#print axioms V2.ZK.Packed.Eval.LowTo164
#check @V2.ZK.Packed.Eval.LowAt164
#print axioms V2.ZK.Packed.Eval.LowAt164
#check @V2.ZK.Packed.Eval.LowTo166
#print axioms V2.ZK.Packed.Eval.LowTo166
#check @V2.ZK.Packed.Eval.LowAt166
#print axioms V2.ZK.Packed.Eval.LowAt166
#check @V2.ZK.Packed.Eval.LowTo168
#print axioms V2.ZK.Packed.Eval.LowTo168
#check @V2.ZK.Packed.Eval.LowAt168
#print axioms V2.ZK.Packed.Eval.LowAt168
#check @V2.ZK.Packed.Eval.LowTo170
#print axioms V2.ZK.Packed.Eval.LowTo170
#check @V2.ZK.Packed.Eval.LowAt170
#print axioms V2.ZK.Packed.Eval.LowAt170
#check @V2.ZK.Packed.Eval.LowTo190
#print axioms V2.ZK.Packed.Eval.LowTo190
#check @V2.ZK.Packed.Eval.LowAt190
#print axioms V2.ZK.Packed.Eval.LowAt190
#check @V2.ZK.Packed.Eval.LowTo209
#print axioms V2.ZK.Packed.Eval.LowTo209

-- Mask.lean
#check @V2.ZK.Packed.Eval.idx
#print axioms V2.ZK.Packed.Eval.idx
#check @V2.ZK.Packed.Eval.maskCell
#print axioms V2.ZK.Packed.Eval.maskCell
#check @V2.ZK.Packed.Eval.checkedMask
#print axioms V2.ZK.Packed.Eval.checkedMask
#check @V2.ZK.Packed.Eval.maskRow
#print axioms V2.ZK.Packed.Eval.maskRow
#check @V2.ZK.Packed.Eval.maskEntries
#print axioms V2.ZK.Packed.Eval.maskEntries
#check @V2.ZK.Packed.Eval.maskMinor
#print axioms V2.ZK.Packed.Eval.maskMinor

-- Nodes.lean
#check @V2.ZK.Concrete.Fibre.Four.nodeEntry
#print axioms V2.ZK.Concrete.Fibre.Four.nodeEntry
#check @V2.ZK.Concrete.Fibre.Four.reindex
#print axioms V2.ZK.Concrete.Fibre.Four.reindex
#check @V2.ZK.Concrete.Fibre.Four.move
#print axioms V2.ZK.Concrete.Fibre.Four.move
#check @V2.ZK.Concrete.Fibre.Four.allFour
#print axioms V2.ZK.Concrete.Fibre.Four.allFour
#check @V2.ZK.Concrete.Fibre.Four.reorder
#print axioms V2.ZK.Concrete.Fibre.Four.reorder
#check @V2.ZK.Concrete.Fibre.Four.testNodes
#print axioms V2.ZK.Concrete.Fibre.Four.testNodes

-- Octets.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.encoded
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.encoded
#check @V2.ZK.Campaign.Seeded.Online.Wire.offsetByte
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.offsetByte
#check @V2.ZK.Campaign.Seeded.Online.Wire.decoded
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.decoded
#check @V2.ZK.Campaign.Seeded.Online.Wire.encodedOK
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.encodedOK
#check @V2.ZK.Campaign.Seeded.Online.Wire.joinOK
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.joinOK
#check @V2.ZK.Campaign.Seeded.Online.Wire.chop
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.chop
#check @V2.ZK.Campaign.Seeded.Online.Wire.nth
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.nth

-- Oracle.lean
#check @V2.ZK.Campaign.Deferred.Store
#print axioms V2.ZK.Campaign.Deferred.Store
#check @V2.ZK.Campaign.Deferred.Table
#print axioms V2.ZK.Campaign.Deferred.Table
#check @V2.ZK.Campaign.Deferred.oracle
#print axioms V2.ZK.Campaign.Deferred.oracle
#check @V2.ZK.Campaign.Deferred.response
#print axioms V2.ZK.Campaign.Deferred.response
#check @V2.ZK.Campaign.Deferred.save
#print axioms V2.ZK.Campaign.Deferred.save
#check @V2.ZK.Campaign.Deferred.replace
#print axioms V2.ZK.Campaign.Deferred.replace
#check @V2.ZK.Campaign.Deferred.read
#print axioms V2.ZK.Campaign.Deferred.read

-- Owner.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.domain
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.domain
#check @V2.ZK.Campaign.Seeded.Online.Wire.projection
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.projection
#check @V2.ZK.Campaign.Seeded.Online.Wire.restrict
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.restrict
#check @V2.ZK.Campaign.Seeded.Online.Wire.enlarge
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.enlarge
#check @V2.ZK.Campaign.Seeded.Online.Wire.real
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.real
#check @V2.ZK.Campaign.Seeded.Online.Wire.exposureCost
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.exposureCost
#check @V2.ZK.Campaign.Seeded.Online.Wire.adaptiveView
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.adaptiveView
#check @V2.ZK.Campaign.Seeded.Online.Wire.ownerView
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.ownerView
#check @V2.ZK.Campaign.Seeded.Online.Wire.projectedView
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.projectedView

-- Pair.lean
#check @V2.ZK.Packed.Eval.Pair
#print axioms V2.ZK.Packed.Eval.Pair
#check @V2.ZK.Packed.Eval.embed
#print axioms V2.ZK.Packed.Eval.embed
#check @V2.ZK.Packed.Eval.real
#print axioms V2.ZK.Packed.Eval.real
#check @V2.ZK.Packed.Eval.times
#print axioms V2.ZK.Packed.Eval.times
#check @V2.ZK.Packed.Eval.power
#print axioms V2.ZK.Packed.Eval.power
#check @V2.ZK.Packed.Eval.square
#print axioms V2.ZK.Packed.Eval.square
#check @V2.ZK.Packed.Eval.embReal
#print axioms V2.ZK.Packed.Eval.embReal
#check @V2.ZK.Packed.Eval.embAdd
#print axioms V2.ZK.Packed.Eval.embAdd
#check @V2.ZK.Packed.Eval.embTimes
#print axioms V2.ZK.Packed.Eval.embTimes
#check @V2.ZK.Packed.Eval.embPow
#print axioms V2.ZK.Packed.Eval.embPow
#check @V2.ZK.Packed.Eval.sum
#print axioms V2.ZK.Packed.Eval.sum
#check @V2.ZK.Packed.Eval.embSum
#print axioms V2.ZK.Packed.Eval.embSum
#check @V2.ZK.Packed.Eval.quarter
#print axioms V2.ZK.Packed.Eval.quarter
#check @V2.ZK.Packed.Eval.embQuarter
#print axioms V2.ZK.Packed.Eval.embQuarter
#check @V2.ZK.Packed.Eval.part
#print axioms V2.ZK.Packed.Eval.part
#check @V2.ZK.Packed.Eval.coordinate
#print axioms V2.ZK.Packed.Eval.coordinate

-- Parameters.lean
#check @V2.ZK.Packed.Eval.Five.param
#print axioms V2.ZK.Packed.Eval.Five.param
#check @V2.ZK.Packed.Eval.Five.field
#print axioms V2.ZK.Packed.Eval.Five.field
#check @V2.ZK.Packed.Eval.Five.xx
#print axioms V2.ZK.Packed.Eval.Five.xx
#check @V2.ZK.Packed.Eval.Five.tt
#print axioms V2.ZK.Packed.Eval.Five.tt
#check @V2.ZK.Packed.Eval.Five.prodQ
#print axioms V2.ZK.Packed.Eval.Five.prodQ
#check @V2.ZK.Packed.Eval.Five.prod_eq
#print axioms V2.ZK.Packed.Eval.Five.prod_eq
#check @V2.ZK.Packed.Eval.Five.earlyAt
#print axioms V2.ZK.Packed.Eval.Five.earlyAt
#check @V2.ZK.Packed.Eval.Five.earlyQ
#print axioms V2.ZK.Packed.Eval.Five.earlyQ
#check @V2.ZK.Packed.Eval.Five.earlyAt_eq
#print axioms V2.ZK.Packed.Eval.Five.earlyAt_eq
#check @V2.ZK.Packed.Eval.Five.earlyQ_eq
#print axioms V2.ZK.Packed.Eval.Five.earlyQ_eq
#check @V2.ZK.Packed.Eval.Five.maskQ
#print axioms V2.ZK.Packed.Eval.Five.maskQ
#check @V2.ZK.Packed.Eval.Five.maskQ_eq
#print axioms V2.ZK.Packed.Eval.Five.maskQ_eq

-- Partial.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.polynomial
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.polynomial
#check @V2.ZK.Campaign.Seeded.Online.Wire.recoverRounds
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.recoverRounds

-- Probe.lean
#check @V2.ZK.Packed.Eval.terminal
#print axioms V2.ZK.Packed.Eval.terminal
#check @V2.ZK.Packed.Eval.initial
#print axioms V2.ZK.Packed.Eval.initial
#check @V2.ZK.Packed.Eval.helper
#print axioms V2.ZK.Packed.Eval.helper

-- ProofSize.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.locate
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.locate
#check @V2.ZK.Campaign.Seeded.Online.Wire.index
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.index
#check @V2.ZK.Campaign.Seeded.Online.Wire.retained
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.retained
#check @V2.ZK.Campaign.Seeded.Online.Wire.dataLength
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.dataLength
#check @V2.ZK.Campaign.Seeded.Online.Wire.proofSize
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.proofSize
#check @V2.ZK.Campaign.Seeded.Online.Wire.Fits
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Fits
#check @V2.ZK.Campaign.Seeded.Online.Wire.assembled
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.assembled

-- Public.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.projectedCampaign
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.projectedCampaign
#check @V2.ZK.Campaign.Seeded.Online.Wire.projectedPrivacy
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.projectedPrivacy
#check @V2.ZK.Campaign.Seeded.Online.Wire.shape
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.shape

-- Publication.lean
#check @V2.ZK.Honest.Trial.Four.Tests
#print axioms V2.ZK.Honest.Trial.Four.Tests
#check @V2.ZK.Honest.Trial.Four.failure
#print axioms V2.ZK.Honest.Trial.Four.failure
#check @V2.ZK.Honest.Trial.Four.publication
#print axioms V2.ZK.Honest.Trial.Four.publication

-- Quintic.lean
#check @V2.ZK.Packed.Eval.Five.Q
#print axioms V2.ZK.Packed.Eval.Five.Q
#check @V2.ZK.Packed.Eval.Five.one
#print axioms V2.ZK.Packed.Eval.Five.one
#check @V2.ZK.Packed.Eval.Five.mul
#print axioms V2.ZK.Packed.Eval.Five.mul
#check @V2.ZK.Packed.Eval.Five.inj
#print axioms V2.ZK.Packed.Eval.Five.inj
#check @V2.ZK.Packed.Eval.Five.relation
#print axioms V2.ZK.Packed.Eval.Five.relation
#check @V2.ZK.Packed.Eval.Five.unit
#print axioms V2.ZK.Packed.Eval.Five.unit
#check @V2.ZK.Packed.Eval.Five.plus
#print axioms V2.ZK.Packed.Eval.Five.plus
#check @V2.ZK.Packed.Eval.Five.minus
#print axioms V2.ZK.Packed.Eval.Five.minus
#check @V2.ZK.Packed.Eval.Five.times
#print axioms V2.ZK.Packed.Eval.Five.times
#check @V2.ZK.Packed.Eval.Five.digitAt
#print axioms V2.ZK.Packed.Eval.Five.digitAt
#check @V2.ZK.Packed.Eval.Five.expansion
#print axioms V2.ZK.Packed.Eval.Five.expansion
#check @V2.ZK.Packed.Eval.Five.extract
#print axioms V2.ZK.Packed.Eval.Five.extract

-- Replay.lean
#check @V2.ZK.Campaign.Seeded.Online.replaySlots
#print axioms V2.ZK.Campaign.Seeded.Online.replaySlots
#check @V2.ZK.Campaign.Seeded.Online.defer
#print axioms V2.ZK.Campaign.Seeded.Online.defer
#check @V2.ZK.Campaign.Seeded.Online.dryDrive
#print axioms V2.ZK.Campaign.Seeded.Online.dryDrive
#check @V2.ZK.Campaign.Seeded.Online.wholeAt
#print axioms V2.ZK.Campaign.Seeded.Online.wholeAt
#check @V2.ZK.Campaign.Seeded.Online.deferredDrive
#print axioms V2.ZK.Campaign.Seeded.Online.deferredDrive
#check @V2.ZK.Campaign.Seeded.Online.whole
#print axioms V2.ZK.Campaign.Seeded.Online.whole
#check @V2.ZK.Campaign.Seeded.Online.deferredIssue
#print axioms V2.ZK.Campaign.Seeded.Online.deferredIssue

-- Report.lean
#check @V2.ZK.Campaign.Seeded.Online.Renderer
#print axioms V2.ZK.Campaign.Seeded.Online.Renderer
#check @V2.ZK.Campaign.Seeded.Online.Input
#print axioms V2.ZK.Campaign.Seeded.Online.Input
#check @V2.ZK.Campaign.Seeded.Online.Witness
#print axioms V2.ZK.Campaign.Seeded.Online.Witness
#check @V2.ZK.Campaign.Seeded.Online.failed
#print axioms V2.ZK.Campaign.Seeded.Online.failed
#check @V2.ZK.Campaign.Seeded.Online.projected
#print axioms V2.ZK.Campaign.Seeded.Online.projected
#check @V2.ZK.Campaign.Seeded.Online.report
#print axioms V2.ZK.Campaign.Seeded.Online.report
#check @V2.ZK.Campaign.Seeded.Online.generate
#print axioms V2.ZK.Campaign.Seeded.Online.generate
#check @V2.ZK.Campaign.Seeded.Online.simulate
#print axioms V2.ZK.Campaign.Seeded.Online.simulate
#check @V2.ZK.Campaign.Seeded.Online.conditional
#print axioms V2.ZK.Campaign.Seeded.Online.conditional
#check @V2.ZK.Campaign.Seeded.Online.masked
#print axioms V2.ZK.Campaign.Seeded.Online.masked
#check @V2.ZK.Campaign.Seeded.Online.released
#print axioms V2.ZK.Campaign.Seeded.Online.released
#check @V2.ZK.Campaign.Seeded.Online.publish
#print axioms V2.ZK.Campaign.Seeded.Online.publish

-- Result.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Format
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Format
#check @V2.ZK.Campaign.Seeded.Online.Wire.rendered
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.rendered
#check @V2.ZK.Campaign.Seeded.Online.Wire.simulatorFormat
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.simulatorFormat
#check @V2.ZK.Campaign.Seeded.Online.Wire.paymentTotal
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.paymentTotal

-- Semantic.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.answerAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.answerAt
#check @V2.ZK.Campaign.Seeded.Online.Wire.scalar
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.scalar
#check @V2.ZK.Campaign.Seeded.Online.Wire.endValue
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.endValue
#check @V2.ZK.Campaign.Seeded.Online.Wire.positive
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.positive
#check @V2.ZK.Campaign.Seeded.Online.Wire.backward
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.backward
#check @V2.ZK.Campaign.Seeded.Online.Wire.constantAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.constantAt
#check @V2.ZK.Campaign.Seeded.Online.Wire.sentAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.sentAt
#check @V2.ZK.Campaign.Seeded.Online.Wire.unwind
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.unwind
#check @V2.ZK.Campaign.Seeded.Online.Wire.semanticExact
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.semanticExact

-- Siblings.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.nextX
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.nextX
#check @V2.ZK.Campaign.Seeded.Online.Wire.twice
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.twice
#check @V2.ZK.Campaign.Seeded.Online.Wire.periodic
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.periodic
#check @V2.ZK.Campaign.Seeded.Online.Wire.fourth
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.fourth
#check @V2.ZK.Campaign.Seeded.Online.Wire.siblingLine
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.siblingLine

-- Support.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.scope
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.scope
#check @V2.ZK.Campaign.Seeded.Online.Wire.agree
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.agree
#check @V2.ZK.Campaign.Seeded.Online.Wire.equalAnswers
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.equalAnswers
#check @V2.ZK.Campaign.Seeded.Online.Wire.localReal
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.localReal

-- Trace.lean
#check @V2.ZK.Packed.Eval.Five.weight
#print axioms V2.ZK.Packed.Eval.Five.weight
#check @V2.ZK.Packed.Eval.Five.weight_eq
#print axioms V2.ZK.Packed.Eval.Five.weight_eq
#check @V2.ZK.Packed.Eval.Five.base
#print axioms V2.ZK.Packed.Eval.Five.base
#check @V2.ZK.Packed.Eval.Five.base_eq
#print axioms V2.ZK.Packed.Eval.Five.base_eq
#check @V2.ZK.Packed.Eval.Five.trCell
#print axioms V2.ZK.Packed.Eval.Five.trCell
#check @V2.ZK.Packed.Eval.Five.trEntry
#print axioms V2.ZK.Packed.Eval.Five.trEntry

-- TraceSample.lean
#check @V2.ZK.Packed.Eval.firstTrace
#print axioms V2.ZK.Packed.Eval.firstTrace
#check @V2.ZK.Packed.Eval.firstCircle
#print axioms V2.ZK.Packed.Eval.firstCircle

-- Weights.lean
#check @V2.ZK.Packed.Eval.product
#print axioms V2.ZK.Packed.Eval.product
#check @V2.ZK.Packed.Eval.product_eq
#print axioms V2.ZK.Packed.Eval.product_eq
#check @V2.ZK.Packed.Eval.iterate
#print axioms V2.ZK.Packed.Eval.iterate
#check @V2.ZK.Packed.Eval.basisAt
#print axioms V2.ZK.Packed.Eval.basisAt
#check @V2.ZK.Packed.Eval.basis_eq
#print axioms V2.ZK.Packed.Eval.basis_eq
#check @V2.ZK.Packed.Eval.mapped
#print axioms V2.ZK.Packed.Eval.mapped
#check @V2.ZK.Packed.Eval.x
#print axioms V2.ZK.Packed.Eval.x
#check @V2.ZK.Packed.Eval.shift
#print axioms V2.ZK.Packed.Eval.shift
#check @V2.ZK.Packed.Eval.early
#print axioms V2.ZK.Packed.Eval.early
#check @V2.ZK.Packed.Eval.Fixed
#print axioms V2.ZK.Packed.Eval.Fixed
#check @V2.ZK.Packed.Eval.testFixed
#print axioms V2.ZK.Packed.Eval.testFixed
#check @V2.ZK.Packed.Eval.shift_eq
#print axioms V2.ZK.Packed.Eval.shift_eq
#check @V2.ZK.Packed.Eval.early_eq
#print axioms V2.ZK.Packed.Eval.early_eq
#check @V2.ZK.Packed.Eval.late
#print axioms V2.ZK.Packed.Eval.late
#check @V2.ZK.Packed.Eval.late_eq
#print axioms V2.ZK.Packed.Eval.late_eq
#check @V2.ZK.Packed.Eval.channel
#print axioms V2.ZK.Packed.Eval.channel
#check @V2.ZK.Packed.Eval.front
#print axioms V2.ZK.Packed.Eval.front
#check @V2.ZK.Packed.Eval.front_eq
#print axioms V2.ZK.Packed.Eval.front_eq

-- WeightsTable.lean
#check @V2.ZK.Packed.Eval.table
#print axioms V2.ZK.Packed.Eval.table
#check @V2.ZK.Packed.Eval.fetch
#print axioms V2.ZK.Packed.Eval.fetch
#check @V2.ZK.Packed.Eval.bandOK
#print axioms V2.ZK.Packed.Eval.bandOK
#check @V2.ZK.Packed.Eval.bandOK0
#print axioms V2.ZK.Packed.Eval.bandOK0
#check @V2.ZK.Packed.Eval.bandOK1
#print axioms V2.ZK.Packed.Eval.bandOK1
#check @V2.ZK.Packed.Eval.bandOK2
#print axioms V2.ZK.Packed.Eval.bandOK2
#check @V2.ZK.Packed.Eval.bandOK3
#print axioms V2.ZK.Packed.Eval.bandOK3
#check @V2.ZK.Packed.Eval.bandOK4
#print axioms V2.ZK.Packed.Eval.bandOK4
#check @V2.ZK.Packed.Eval.bandOK5
#print axioms V2.ZK.Packed.Eval.bandOK5
#check @V2.ZK.Packed.Eval.bandOK6
#print axioms V2.ZK.Packed.Eval.bandOK6
#check @V2.ZK.Packed.Eval.bandOK7
#print axioms V2.ZK.Packed.Eval.bandOK7
#check @V2.ZK.Packed.Eval.bandOK8
#print axioms V2.ZK.Packed.Eval.bandOK8
#check @V2.ZK.Packed.Eval.bandOK9
#print axioms V2.ZK.Packed.Eval.bandOK9
#check @V2.ZK.Packed.Eval.bandOK10
#print axioms V2.ZK.Packed.Eval.bandOK10
#check @V2.ZK.Packed.Eval.bandOK11
#print axioms V2.ZK.Packed.Eval.bandOK11
#check @V2.ZK.Packed.Eval.bandOK12
#print axioms V2.ZK.Packed.Eval.bandOK12
#check @V2.ZK.Packed.Eval.bandOK13
#print axioms V2.ZK.Packed.Eval.bandOK13
#check @V2.ZK.Packed.Eval.bandOK14
#print axioms V2.ZK.Packed.Eval.bandOK14
#check @V2.ZK.Packed.Eval.bandOK15
#print axioms V2.ZK.Packed.Eval.bandOK15
#check @V2.ZK.Packed.Eval.checked
#print axioms V2.ZK.Packed.Eval.checked
#check @V2.ZK.Packed.Eval.cached
#print axioms V2.ZK.Packed.Eval.cached
#check @V2.ZK.Packed.Eval.cached_eq
#print axioms V2.ZK.Packed.Eval.cached_eq

-- Wire.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.keyAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.keyAt
#check @V2.ZK.Campaign.Seeded.Online.Wire.indices
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.indices
#check @V2.ZK.Campaign.Seeded.Online.Wire.covers
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.covers
#check @V2.ZK.Campaign.Seeded.Online.Wire.heap
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.heap
#check @V2.ZK.Campaign.Seeded.Online.Wire.dataAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.dataAt
#check @V2.ZK.Campaign.Seeded.Online.Wire.opening
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.opening
#check @V2.ZK.Campaign.Seeded.Online.Wire.layer
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.layer
#check @V2.ZK.Campaign.Seeded.Online.Wire.missing
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.missing
#check @V2.ZK.Campaign.Seeded.Online.Wire.pad
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.pad
#check @V2.ZK.Campaign.Seeded.Online.Wire.hintsAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.hintsAt
#check @V2.ZK.Campaign.Seeded.Online.Wire.frame
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.frame
#check @V2.ZK.Campaign.Seeded.Online.Wire.semantic
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.semantic
#check @V2.ZK.Campaign.Seeded.Online.Wire.folding
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.folding
#check @V2.ZK.Campaign.Seeded.Online.Wire.certificate
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.certificate
#check @V2.ZK.Campaign.Seeded.Online.Wire.headerBytes
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.headerBytes
#check @V2.ZK.Campaign.Seeded.Online.Wire.encode
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.encode
#check @V2.ZK.Campaign.Seeded.Online.Wire.lengthOf
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.lengthOf
#check @V2.ZK.Campaign.Seeded.Online.Wire.padding
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.padding
#check @V2.ZK.Campaign.Seeded.Online.Wire.size
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.size
#check @V2.ZK.Campaign.Seeded.Online.Wire.Result
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Result
#check @V2.ZK.Campaign.Seeded.Online.Wire.serialise
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.serialise
