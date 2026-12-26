import P9.Binding
import P9.Payment
import P9.Publication
import P9.Repeated

set_option pp.proofs false

-- Absorption.lean
#check @V2.Sound.RO.Exchange.Strict.Sequential.cutAt
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.cutAt
#check @V2.Sound.RO.Exchange.Strict.Sequential.allFrames
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.allFrames
#check @V2.Sound.RO.Exchange.Strict.Sequential.fourth
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.fourth
#check @V2.Sound.RO.Exchange.Strict.Sequential.folds
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.folds
#check @V2.Sound.RO.Exchange.Strict.Sequential.semantic
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.semantic
#check @V2.Sound.RO.Exchange.Strict.Sequential.certificate
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.certificate

-- Agreement.lean
#check @V2.Sound.RO.Exchange.Strict.Sequential.remembered
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.remembered
#check @V2.Sound.RO.Exchange.Strict.Sequential.semCoin
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.semCoin
#check @V2.Sound.RO.Exchange.Strict.Sequential.lastCoin
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.lastCoin
#check @V2.Sound.RO.Exchange.Strict.Sequential.pastCoin
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.pastCoin
#check @V2.Sound.RO.Exchange.Strict.Sequential.agreement
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.agreement

-- Allocation.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.cancel
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.cancel
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.surplus
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.surplus
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.rows
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.rows
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blocks
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blocks
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.coordinates
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.coordinates
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.queries
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.queries
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.alloc
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.alloc

-- Binding.lean
#check @V2.Sound.RO.Exchange.Strict.Sequential.prefixSize
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.prefixSize
#check @V2.Sound.RO.Exchange.Strict.Sequential.bodyRead
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.bodyRead
#check @V2.Sound.RO.Exchange.Strict.Sequential.boundBody
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.boundBody
#check @V2.Sound.RO.Exchange.Strict.Sequential.claimBytes
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.claimBytes

-- BlockKeys.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockLen
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockLen
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockRange
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockRange
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.fRow
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.fRow
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockInj
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockInj
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedLength
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedLength
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedRange
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedRange
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedInj
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedInj

-- Bound.lean
#check @V2.Sound.RO.Exchange.Strict.Sequential.restore
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.restore
#check @V2.Sound.RO.Exchange.Strict.Sequential.paymentBound
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.paymentBound

-- Cache.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.small
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.small
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.fresh
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.fresh
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.cached
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.cached
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.disjoint
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.disjoint
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.real
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.real

-- Channels.lean
#check @V2.ZK.Concrete.Dependence.lift
#print axioms V2.ZK.Concrete.Dependence.lift
#check @V2.ZK.Concrete.Dependence.low
#print axioms V2.ZK.Concrete.Dependence.low
#check @V2.ZK.Concrete.Dependence.high
#print axioms V2.ZK.Concrete.Dependence.high
#check @V2.ZK.Concrete.Dependence.splitLine
#print axioms V2.ZK.Concrete.Dependence.splitLine
#check @V2.ZK.Concrete.Dependence.origin
#print axioms V2.ZK.Concrete.Dependence.origin
#check @V2.ZK.Concrete.Dependence.original
#print axioms V2.ZK.Concrete.Dependence.original
#check @V2.ZK.Concrete.Dependence.channel
#print axioms V2.ZK.Concrete.Dependence.channel
#check @V2.ZK.Concrete.Dependence.finalEntry
#print axioms V2.ZK.Concrete.Dependence.finalEntry
#check @V2.ZK.Concrete.Dependence.applyDot
#print axioms V2.ZK.Concrete.Dependence.applyDot
#check @V2.ZK.Concrete.Dependence.isolated
#print axioms V2.ZK.Concrete.Dependence.isolated
#check @V2.ZK.Concrete.Dependence.firstLine
#print axioms V2.ZK.Concrete.Dependence.firstLine
#check @V2.ZK.Concrete.Dependence.secondLine
#print axioms V2.ZK.Concrete.Dependence.secondLine
#check @V2.ZK.Concrete.Dependence.read
#print axioms V2.ZK.Concrete.Dependence.read

-- Circles.lean
#check @V2.ZK.Honest.Trial.Sampling.atomCost
#print axioms V2.ZK.Honest.Trial.Sampling.atomCost
#check @V2.ZK.Honest.Trial.Sampling.agreed
#print axioms V2.ZK.Honest.Trial.Sampling.agreed
#check @V2.ZK.Honest.Trial.Sampling.noneFirst
#print axioms V2.ZK.Honest.Trial.Sampling.noneFirst
#check @V2.ZK.Honest.Trial.Sampling.fillMass
#print axioms V2.ZK.Honest.Trial.Sampling.fillMass

-- Distinct.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.transcriptCase
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.transcriptCase
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.which
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.which
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.distinctKeys
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.distinctKeys

-- Domains.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.defaultCase
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.defaultCase
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.regular
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.regular
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.shortKey
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.shortKey
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.baseCase
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.baseCase
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedsCase
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedsCase
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blocksCase
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blocksCase

-- Expanders.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.causalSeed
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.causalSeed
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.sourceFirst
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.sourceFirst
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockPin
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.blockPin
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedPin
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedPin
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.counterUnique
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.counterUnique

-- Fibre.lean
#check @V2.ZK.Honest.Trial.Lines.rootCost
#print axioms V2.ZK.Honest.Trial.Lines.rootCost
#check @V2.ZK.Honest.Trial.Lines.rational
#print axioms V2.ZK.Honest.Trial.Lines.rational
#check @V2.ZK.Honest.Trial.Lines.fixed
#print axioms V2.ZK.Honest.Trial.Lines.fixed
#check @V2.ZK.Honest.Trial.Lines.varying
#print axioms V2.ZK.Honest.Trial.Lines.varying

-- First.lean
#check @V2.ZK.Honest.Trial.Lines.first
#print axioms V2.ZK.Honest.Trial.Lines.first

-- Folds.lean
#check @V2.ZK.Concrete.Dependence.boundary
#print axioms V2.ZK.Concrete.Dependence.boundary
#check @V2.ZK.Concrete.Dependence.specialise
#print axioms V2.ZK.Concrete.Dependence.specialise
#check @V2.ZK.Concrete.Dependence.cEntry
#print axioms V2.ZK.Concrete.Dependence.cEntry
#check @V2.ZK.Concrete.Dependence.eEntry
#print axioms V2.ZK.Concrete.Dependence.eEntry
#check @V2.ZK.Concrete.Dependence.cValue
#print axioms V2.ZK.Concrete.Dependence.cValue
#check @V2.ZK.Concrete.Dependence.eValue
#print axioms V2.ZK.Concrete.Dependence.eValue
#check @V2.ZK.Concrete.Dependence.firstBoundary
#print axioms V2.ZK.Concrete.Dependence.firstBoundary
#check @V2.ZK.Concrete.Dependence.secondBoundary
#print axioms V2.ZK.Concrete.Dependence.secondBoundary
#check @V2.ZK.Concrete.Dependence.finalEvaluation
#print axioms V2.ZK.Concrete.Dependence.finalEvaluation

-- Forest.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.causalRead
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.causalRead
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.saltKey
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.saltKey
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.nodeKey
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.nodeKey
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.embed
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.embed
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.distinct
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.distinct
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.read
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.read
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.circuit
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.circuit

-- ForestLaw.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.recovered
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.recovered
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.rareKey
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.rareKey
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.freshRead
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.freshRead
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.coupledWords
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.coupledWords
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.compute
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.compute

-- Frames.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.shapeLen
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.shapeLen
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.frame
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.frame
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.rangeOf
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.rangeOf
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.classes
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.classes

-- Guide.lean
#check @V2.Sound.RO.Exchange.Strict.Sequential.truthChain
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.truthChain
#check @V2.Sound.RO.Exchange.Strict.Sequential.sameHistory
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.sameHistory
#check @V2.Sound.RO.Exchange.Strict.Sequential.cutFixed
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.cutFixed
#check @V2.Sound.RO.Exchange.Strict.Sequential.cutEq
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.cutEq
#check @V2.Sound.RO.Exchange.Strict.Sequential.sameListAt
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.sameListAt
#check @V2.Sound.RO.Exchange.Strict.Sequential.blockGuide
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.blockGuide
#check @V2.Sound.RO.Exchange.Strict.Sequential.maskedGuide
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.maskedGuide
#check @V2.Sound.RO.Exchange.Strict.Sequential.endGuide
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.endGuide
#check @V2.Sound.RO.Exchange.Strict.Sequential.actualTruth
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.actualTruth
#check @V2.Sound.RO.Exchange.Strict.Sequential.full
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.full
#check @V2.Sound.RO.Exchange.Strict.Sequential.guide
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.guide

-- History.lean
#check @V2.Sound.RO.Exchange.Strict.Sequential.frame
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.frame
#check @V2.Sound.RO.Exchange.Strict.Sequential.foundEarlier
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.foundEarlier
#check @V2.Sound.RO.Exchange.Strict.Sequential.located
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.located
#check @V2.Sound.RO.Exchange.Strict.Sequential.seen
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.seen
#check @V2.Sound.RO.Exchange.Strict.Sequential.ordered
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.ordered

-- Joint.lean
#check @V2.ZK.Campaign.jointView
#print axioms V2.ZK.Campaign.jointView

-- Lines.lean
#check @V2.ZK.Honest.Trial.Lines.predict21
#print axioms V2.ZK.Honest.Trial.Lines.predict21
#check @V2.ZK.Honest.Trial.Lines.screen21
#print axioms V2.ZK.Honest.Trial.Lines.screen21
#check @V2.ZK.Honest.Trial.Lines.nodes
#print axioms V2.ZK.Honest.Trial.Lines.nodes

-- Locate.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.affine
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.affine
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.scan
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.scan
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.last
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.last
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.valid
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.valid

-- Locator.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.triple
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.triple
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.early
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.early
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.outside
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.outside

-- Messages.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.sameOp
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.sameOp
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.sourceEq
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.sourceEq
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.messageInj
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.messageInj

-- Minors.lean
#check @V2.ZK.Concrete.Dependence.helperUpper
#print axioms V2.ZK.Concrete.Dependence.helperUpper
#check @V2.ZK.Concrete.Dependence.maskUpper
#print axioms V2.ZK.Concrete.Dependence.maskUpper
#check @V2.ZK.Concrete.Dependence.lower
#print axioms V2.ZK.Concrete.Dependence.lower
#check @V2.ZK.Concrete.Dependence.exactRanks
#print axioms V2.ZK.Concrete.Dependence.exactRanks

-- Next.lean
#check @V2.ZK.Honest.Trial.Lines.next
#print axioms V2.ZK.Honest.Trial.Lines.next

-- Node.lean
#check @V2.ZK.Honest.Trial.Domain.revAdd
#print axioms V2.ZK.Honest.Trial.Domain.revAdd
#check @V2.ZK.Honest.Trial.Domain.revMod
#print axioms V2.ZK.Honest.Trial.Domain.revMod
#check @V2.ZK.Honest.Trial.Domain.generator
#print axioms V2.ZK.Honest.Trial.Domain.generator
#check @V2.ZK.Honest.Trial.Domain.powerAdd
#print axioms V2.ZK.Honest.Trial.Domain.powerAdd
#check @V2.ZK.Honest.Trial.Domain.onCircle
#print axioms V2.ZK.Honest.Trial.Domain.onCircle
#check @V2.ZK.Honest.Trial.Domain.tables
#print axioms V2.ZK.Honest.Trial.Domain.tables
#check @V2.ZK.Honest.Trial.Domain.double
#print axioms V2.ZK.Honest.Trial.Domain.double
#check @V2.ZK.Honest.Trial.Domain.selected
#print axioms V2.ZK.Honest.Trial.Domain.selected

-- Nodes.lean
#check @V2.ZK.Honest.Trial.Domain.revBound
#print axioms V2.ZK.Honest.Trial.Domain.revBound
#check @V2.ZK.Honest.Trial.Domain.revInj
#print axioms V2.ZK.Honest.Trial.Domain.revInj
#check @V2.ZK.Honest.Trial.Domain.inv
#print axioms V2.ZK.Honest.Trial.Domain.inv
#check @V2.ZK.Honest.Trial.Domain.exponents
#print axioms V2.ZK.Honest.Trial.Domain.exponents
#check @V2.ZK.Honest.Trial.Domain.cosines
#print axioms V2.ZK.Honest.Trial.Domain.cosines
#check @V2.ZK.Honest.Trial.Domain.injective
#print axioms V2.ZK.Honest.Trial.Domain.injective

-- Observation.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.restrict
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.restrict
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.joint
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.joint
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.jointCost
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.jointCost

-- Order.lean
#check @V2.ZK.Honest.Trial.Domain.squareStep
#print axioms V2.ZK.Honest.Trial.Domain.squareStep
#check @V2.ZK.Honest.Trial.Domain.half
#print axioms V2.ZK.Honest.Trial.Domain.half
#check @V2.ZK.Honest.Trial.Domain.full
#print axioms V2.ZK.Honest.Trial.Domain.full
#check @V2.ZK.Honest.Trial.Domain.repeatUnit
#print axioms V2.ZK.Honest.Trial.Domain.repeatUnit
#check @V2.ZK.Honest.Trial.Domain.period
#print axioms V2.ZK.Honest.Trial.Domain.period

-- Packet.lean
#check @V2.Sound.RO.Exchange.Strict.Sequential.semPrefix
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.semPrefix
#check @V2.Sound.RO.Exchange.Strict.Sequential.lastPrefix
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.lastPrefix
#check @V2.Sound.RO.Exchange.Strict.Sequential.prefixEq
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.prefixEq
#check @V2.Sound.RO.Exchange.Strict.Sequential.foldRound
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.foldRound
#check @V2.Sound.RO.Exchange.Strict.Sequential.messages
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.messages

-- Payment.lean
#check @V2.ZK.Campaign.paymentForest
#print axioms V2.ZK.Campaign.paymentForest

-- Positions.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.marking
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.marking
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.oldFirst
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.oldFirst
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.earlier
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.earlier
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.sibling
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.sibling
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.written
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.written

-- Predict.lean
#check @V2.ZK.Honest.Trial.Sampling.slice
#print axioms V2.ZK.Honest.Trial.Sampling.slice
#check @V2.ZK.Honest.Trial.Sampling.whole
#print axioms V2.ZK.Honest.Trial.Sampling.whole
#check @V2.ZK.Honest.Trial.Sampling.toReal
#print axioms V2.ZK.Honest.Trial.Sampling.toReal
#check @V2.ZK.Honest.Trial.Sampling.predict18
#print axioms V2.ZK.Honest.Trial.Sampling.predict18
#check @V2.ZK.Honest.Trial.Sampling.screens18
#print axioms V2.ZK.Honest.Trial.Sampling.screens18
#check @V2.ZK.Honest.Trial.Sampling.draw
#print axioms V2.ZK.Honest.Trial.Sampling.draw

-- Program.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.causal
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.causal
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.pinAt
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.pinAt
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.program
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.program

-- Projection.lean
#check @V2.ZK.Concrete.Dependence.kept
#print axioms V2.ZK.Concrete.Dependence.kept
#check @V2.ZK.Concrete.Dependence.fixed
#print axioms V2.ZK.Concrete.Dependence.fixed
#check @V2.ZK.Concrete.Dependence.nonconstant
#print axioms V2.ZK.Concrete.Dependence.nonconstant
#check @V2.ZK.Concrete.Dependence.concentrated
#print axioms V2.ZK.Concrete.Dependence.concentrated
#check @V2.ZK.Concrete.Dependence.zeroDot
#print axioms V2.ZK.Concrete.Dependence.zeroDot
#check @V2.ZK.Concrete.Dependence.channels
#print axioms V2.ZK.Concrete.Dependence.channels
#check @V2.ZK.Concrete.Dependence.firstZero
#print axioms V2.ZK.Concrete.Dependence.firstZero
#check @V2.ZK.Concrete.Dependence.twoFree
#print axioms V2.ZK.Concrete.Dependence.twoFree
#check @V2.ZK.Concrete.Dependence.secondZero
#print axioms V2.ZK.Concrete.Dependence.secondZero

-- Publication.lean
#check @V2.ZK.Honest.Trial.fromPolynomials
#print axioms V2.ZK.Honest.Trial.fromPolynomials

-- Registration.lean
#check @V2.Sound.RO.Exchange.Strict.Sequential.aligned
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.aligned
#check @V2.Sound.RO.Exchange.Strict.Sequential.registration
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.registration

-- Repeated.lean
#check @V2.ZK.Campaign.Stopped.budget
#print axioms V2.ZK.Campaign.Stopped.budget
#check @V2.ZK.Campaign.Stopped.single
#print axioms V2.ZK.Campaign.Stopped.single
#check @V2.ZK.Campaign.Stopped.repeated
#print axioms V2.ZK.Campaign.Stopped.repeated

-- Retain.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.atTree
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.atTree
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.atHash
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.atHash
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.retain
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.retain
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.publicEntry
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.publicEntry
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.hidden
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.hidden
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.saved
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.saved

-- Rounds.lean
#check @V2.Sound.IOP.Sequential.uniqueLinear
#print axioms V2.Sound.IOP.Sequential.uniqueLinear
#check @V2.Sound.IOP.Sequential.restored
#print axioms V2.Sound.IOP.Sequential.restored
#check @V2.Sound.IOP.Sequential.uniqueFourth
#print axioms V2.Sound.IOP.Sequential.uniqueFourth
#check @V2.Sound.IOP.Sequential.causal
#print axioms V2.Sound.IOP.Sequential.causal
#check @V2.Sound.IOP.Sequential.boundaries
#print axioms V2.Sound.IOP.Sequential.boundaries

-- Schedule.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.earlier
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.earlier
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.beforeBlock
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.beforeBlock
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.beforeCall
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.beforeCall
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.counts
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.counts

-- Sequence.lean
#check @V2.ZK.Honest.Trial.Lines.space
#print axioms V2.ZK.Honest.Trial.Lines.space
#check @V2.ZK.Honest.Trial.Lines.contains
#print axioms V2.ZK.Honest.Trial.Lines.contains
#check @V2.ZK.Honest.Trial.Lines.count
#print axioms V2.ZK.Honest.Trial.Lines.count
#check @V2.ZK.Honest.Trial.Lines.exactSet
#print axioms V2.ZK.Honest.Trial.Lines.exactSet

-- Session.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.afterQueries
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.afterQueries
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.session
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.session
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.full
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.full
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.wiring
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.wiring

-- Slots.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.ordinaryRange
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.ordinaryRange
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.ordinaryInj
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.ordinaryInj
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.numberInj
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.numberInj
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.selectedInj
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.selectedInj
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.squeezeSlots
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.squeezeSlots

-- Split.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.retryInput
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.retryInput
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.fixedRetry
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.fixedRetry
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.incompatible
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.incompatible

-- Stopped.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.noOverlap
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.noOverlap
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.restricted
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.restricted
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.independent
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.independent
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.compareStopped
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.compareStopped

-- Tagged.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.tagByte
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.tagByte
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.recoverExtra
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.recoverExtra
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.extraLength
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.extraLength
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.extraDistinct
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.extraDistinct
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.apart
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.apart
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.forestLength
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.forestLength

-- Trace.lean
#check @V2.ZK.Honest.Trial.Sampling.density
#print axioms V2.ZK.Honest.Trial.Sampling.density
#check @V2.ZK.Honest.Trial.Sampling.guessBase
#print axioms V2.ZK.Honest.Trial.Sampling.guessBase
#check @V2.ZK.Honest.Trial.Sampling.predict65
#print axioms V2.ZK.Honest.Trial.Sampling.predict65
#check @V2.ZK.Honest.Trial.Sampling.coords
#print axioms V2.ZK.Honest.Trial.Sampling.coords

-- Transcript.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.backwards
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.backwards
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.before
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.before
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.initLength
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.initLength
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.recoverOp
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.recoverOp

-- Upper.lean
#check @V2.ZK.Concrete.Dependence.injective
#print axioms V2.ZK.Concrete.Dependence.injective
#check @V2.ZK.Concrete.Dependence.unrestrictedUpper
#print axioms V2.ZK.Concrete.Dependence.unrestrictedUpper
#check @V2.ZK.Concrete.Dependence.interval
#print axioms V2.ZK.Concrete.Dependence.interval
#check @V2.ZK.Concrete.Dependence.certified
#print axioms V2.ZK.Concrete.Dependence.certified

-- Visible.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.oldHidden
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.oldHidden
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.tagHidden
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.tagHidden
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedHidden
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.seedHidden
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.cover
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.cover
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.keep
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.keep
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.hashKeep
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.hashKeep
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.treeKeep
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.treeKeep

-- Wire.lean
#check @V2.Sound.RO.Exchange.Strict.Sequential.offsets
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.offsets
#check @V2.Sound.RO.Exchange.Strict.Sequential.absorbedBefore
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.absorbedBefore
#check @V2.Sound.RO.Exchange.Strict.Sequential.byteOracle
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.byteOracle
#check @V2.Sound.RO.Exchange.Strict.Sequential.parseProof
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.parseProof
#check @V2.Sound.RO.Exchange.Strict.Sequential.wireFailure
#print axioms V2.Sound.RO.Exchange.Strict.Sequential.wireFailure
