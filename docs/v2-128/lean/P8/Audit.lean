import P8.TreeInputs
import P8.Agreement
import P8.Interactive
import P8.ReaderGap
import P8.Context
import P8.Publication
import P5.Joint

set_option pp.proofs false

-- Poseidon
#check @V2.Sound.IOP.Payment.localSelector
#print axioms V2.Sound.IOP.Payment.localSelector
#check @V2.Sound.IOP.Payment.blockSelector
#print axioms V2.Sound.IOP.Payment.blockSelector
#check @V2.Sound.IOP.Payment.block
#print axioms V2.Sound.IOP.Payment.block
#check @V2.Sound.IOP.Payment.extRC
#print axioms V2.Sound.IOP.Payment.extRC
#check @V2.Sound.IOP.Payment.intRC
#print axioms V2.Sound.IOP.Payment.intRC
#check @V2.Sound.IOP.Payment.fullRC
#print axioms V2.Sound.IOP.Payment.fullRC
#check @V2.Sound.IOP.Payment.quadRC
#print axioms V2.Sound.IOP.Payment.quadRC
#check @V2.Sound.IOP.Payment.doubleRC
#print axioms V2.Sound.IOP.Payment.doubleRC
#check @V2.Sound.IOP.Payment.externalRound
#print axioms V2.Sound.IOP.Payment.externalRound
#check @V2.Sound.IOP.Payment.internalRound
#print axioms V2.Sound.IOP.Payment.internalRound
#check @V2.Sound.IOP.Payment.fourRounds
#print axioms V2.Sound.IOP.Payment.fourRounds
#check @V2.Sound.IOP.Payment.twoRounds
#print axioms V2.Sound.IOP.Payment.twoRounds
#check @V2.Sound.IOP.Payment.evaluatePoseidon24Quad
#print axioms V2.Sound.IOP.Payment.evaluatePoseidon24Quad
#check @V2.Sound.IOP.Payment.oneHot
#print axioms V2.Sound.IOP.Payment.oneHot

-- Agreement
#check @V2.Sound.IOP.Payment.probePoint
#print axioms V2.Sound.IOP.Payment.probePoint
#check @V2.Sound.IOP.Payment.readState
#print axioms V2.Sound.IOP.Payment.readState
#check @V2.Sound.IOP.Payment.poseidonAt
#print axioms V2.Sound.IOP.Payment.poseidonAt
#check @V2.Sound.IOP.Payment.highZero
#print axioms V2.Sound.IOP.Payment.highZero
#check @V2.Sound.IOP.Payment.firstResidual
#print axioms V2.Sound.IOP.Payment.firstResidual
#check @V2.Sound.IOP.Payment.f5_air_atPoint_poseidon_agreement
#print axioms V2.Sound.IOP.Payment.f5_air_atPoint_poseidon_agreement

-- Partial
#check @V2.Sound.IOP.Payment.Point
#print axioms V2.Sound.IOP.Payment.Point
#check @V2.Sound.IOP.Payment.bitPoint
#print axioms V2.Sound.IOP.Payment.bitPoint
#check @V2.Sound.IOP.Payment.splice
#print axioms V2.Sound.IOP.Payment.splice
#check @V2.Sound.IOP.Payment.remainingSum
#print axioms V2.Sound.IOP.Payment.remainingSum
#check @V2.Sound.IOP.Payment.flipAt
#print axioms V2.Sound.IOP.Payment.flipAt
#check @V2.Sound.IOP.Payment.flipped
#print axioms V2.Sound.IOP.Payment.flipped
#check @V2.Sound.IOP.Payment.splitBit
#print axioms V2.Sound.IOP.Payment.splitBit
#check @V2.Sound.IOP.Payment.spliceUpdate
#print axioms V2.Sound.IOP.Payment.spliceUpdate
#check @V2.Sound.IOP.Payment.sumBoundary
#print axioms V2.Sound.IOP.Payment.sumBoundary
#check @V2.Sound.IOP.Payment.Degree
#print axioms V2.Sound.IOP.Payment.Degree
#check @V2.Sound.IOP.Payment.Individual
#print axioms V2.Sound.IOP.Payment.Individual
#check @V2.Sound.IOP.Payment.sliceSum
#print axioms V2.Sound.IOP.Payment.sliceSum
#check @V2.Sound.IOP.Payment.partialPoly
#print axioms V2.Sound.IOP.Payment.partialPoly
#check @V2.Sound.IOP.Payment.partialEval
#print axioms V2.Sound.IOP.Payment.partialEval
#check @V2.Sound.IOP.Payment.partialChain
#print axioms V2.Sound.IOP.Payment.partialChain

-- Degree
#check @V2.Sound.IOP.Payment.Degree.const
#print axioms V2.Sound.IOP.Payment.Degree.const
#check @V2.Sound.IOP.Payment.Degree.variableX
#print axioms V2.Sound.IOP.Payment.Degree.variableX
#check @V2.Sound.IOP.Payment.Degree.weaken
#print axioms V2.Sound.IOP.Payment.Degree.weaken
#check @V2.Sound.IOP.Payment.Degree.add
#print axioms V2.Sound.IOP.Payment.Degree.add
#check @V2.Sound.IOP.Payment.Degree.sub
#print axioms V2.Sound.IOP.Payment.Degree.sub
#check @V2.Sound.IOP.Payment.Degree.mul
#print axioms V2.Sound.IOP.Payment.Degree.mul
#check @V2.Sound.IOP.Payment.Degree.scale
#print axioms V2.Sound.IOP.Payment.Degree.scale
#check @V2.Sound.IOP.Payment.Degree.right
#print axioms V2.Sound.IOP.Payment.Degree.right
#check @V2.Sound.IOP.Payment.Degree.pow
#print axioms V2.Sound.IOP.Payment.Degree.pow
#check @V2.Sound.IOP.Payment.Degree.sum
#print axioms V2.Sound.IOP.Payment.Degree.sum
#check @V2.Sound.IOP.Payment.Degree.prod
#print axioms V2.Sound.IOP.Payment.Degree.prod
#check @V2.Sound.IOP.Payment.Degree.oneVariable
#print axioms V2.Sound.IOP.Payment.Degree.oneVariable
#check @V2.Sound.IOP.Payment.Degree.atVar
#print axioms V2.Sound.IOP.Payment.Degree.atVar
#check @V2.Sound.IOP.Payment.Degree.chooseSide
#print axioms V2.Sound.IOP.Payment.Degree.chooseSide
#check @V2.Sound.IOP.Payment.Degree.sel
#print axioms V2.Sound.IOP.Payment.Degree.sel

-- RoundDegree
#check @V2.Sound.IOP.Payment.Degree.Vector
#print axioms V2.Sound.IOP.Payment.Degree.Vector
#check @V2.Sound.IOP.Payment.Degree.packD
#print axioms V2.Sound.IOP.Payment.Degree.packD
#check @V2.Sound.IOP.Payment.Degree.externalD
#print axioms V2.Sound.IOP.Payment.Degree.externalD
#check @V2.Sound.IOP.Payment.Degree.extStep
#print axioms V2.Sound.IOP.Payment.Degree.extStep
#check @V2.Sound.IOP.Payment.Degree.intStep
#print axioms V2.Sound.IOP.Payment.Degree.intStep
#check @V2.Sound.IOP.Payment.Degree.widen
#print axioms V2.Sound.IOP.Payment.Degree.widen
#check @V2.Sound.IOP.Payment.Degree.quadD
#print axioms V2.Sound.IOP.Payment.Degree.quadD
#check @V2.Sound.IOP.Payment.Degree.localD
#print axioms V2.Sound.IOP.Payment.Degree.localD
#check @V2.Sound.IOP.Payment.Degree.blockD
#print axioms V2.Sound.IOP.Payment.Degree.blockD
#check @V2.Sound.IOP.Payment.Degree.roundD
#print axioms V2.Sound.IOP.Payment.Degree.roundD

-- PaymentDegree
#check @V2.Sound.IOP.Payment.Degree.branch
#print axioms V2.Sound.IOP.Payment.Degree.branch
#check @V2.Sound.IOP.Payment.Degree.binaryD
#print axioms V2.Sound.IOP.Payment.Degree.binaryD
#check @V2.Sound.IOP.Payment.Degree.bitsD
#print axioms V2.Sound.IOP.Payment.Degree.bitsD
#check @V2.Sound.IOP.Payment.Degree.amountD
#print axioms V2.Sound.IOP.Payment.Degree.amountD
#check @V2.Sound.IOP.Payment.Degree.conservationD
#print axioms V2.Sound.IOP.Payment.Degree.conservationD
#check @V2.Sound.IOP.Payment.Degree.paymentD
#print axioms V2.Sound.IOP.Payment.Degree.paymentD

-- TerminalDegree
#check @V2.Sound.IOP.Payment.Degree.batched
#print axioms V2.Sound.IOP.Payment.Degree.batched
#check @V2.Sound.IOP.Payment.Degree.activeD
#print axioms V2.Sound.IOP.Payment.Degree.activeD
#check @V2.Sound.IOP.Payment.Degree.patternD
#print axioms V2.Sound.IOP.Payment.Degree.patternD
#check @V2.Sound.IOP.Payment.Degree.slotD
#print axioms V2.Sound.IOP.Payment.Degree.slotD
#check @V2.Sound.IOP.Payment.Degree.helperD
#print axioms V2.Sound.IOP.Payment.Degree.helperD
#check @V2.Sound.IOP.Payment.Degree.laneD
#print axioms V2.Sound.IOP.Payment.Degree.laneD
#check @V2.Sound.IOP.Payment.Degree.terminalD
#print axioms V2.Sound.IOP.Payment.Degree.terminalD

-- Opening
#check @V2.Sound.IOP.Payment.pts
#print axioms V2.Sound.IOP.Payment.pts
#check @V2.Sound.IOP.Payment.openedAt
#print axioms V2.Sound.IOP.Payment.openedAt
#check @V2.Sound.IOP.Payment.summand
#print axioms V2.Sound.IOP.Payment.summand
#check @V2.Sound.IOP.Payment.answersAt
#print axioms V2.Sound.IOP.Payment.answersAt
#check @V2.Sound.IOP.Payment.Degree.carryD
#print axioms V2.Sound.IOP.Payment.Degree.carryD
#check @V2.Sound.IOP.Payment.Degree.successorD
#print axioms V2.Sound.IOP.Payment.Degree.successorD
#check @V2.Sound.IOP.Payment.Degree.shiftedD
#print axioms V2.Sound.IOP.Payment.Degree.shiftedD
#check @V2.Sound.IOP.Payment.Degree.stateD
#print axioms V2.Sound.IOP.Payment.Degree.stateD
#check @V2.Sound.IOP.Payment.Degree.nextD
#print axioms V2.Sound.IOP.Payment.Degree.nextD
#check @V2.Sound.IOP.Payment.Degree.maskD
#print axioms V2.Sound.IOP.Payment.Degree.maskD
#check @V2.Sound.IOP.Payment.individual
#print axioms V2.Sound.IOP.Payment.individual

-- Boolean
#check @V2.Sound.IOP.Payment.binary
#print axioms V2.Sound.IOP.Payment.binary
#check @V2.Sound.IOP.Payment.distinctBits
#print axioms V2.Sound.IOP.Payment.distinctBits
#check @V2.Sound.IOP.Payment.bitOrder
#print axioms V2.Sound.IOP.Payment.bitOrder
#check @V2.Sound.IOP.Payment.rowOrder
#print axioms V2.Sound.IOP.Payment.rowOrder
#check @V2.Sound.IOP.Payment.booleanRows
#print axioms V2.Sound.IOP.Payment.booleanRows
#check @V2.Sound.IOP.Payment.cubePt
#print axioms V2.Sound.IOP.Payment.cubePt
#check @V2.Sound.IOP.Payment.indicator
#print axioms V2.Sound.IOP.Payment.indicator
#check @V2.Sound.IOP.Payment.selBit
#print axioms V2.Sound.IOP.Payment.selBit
#check @V2.Sound.IOP.Payment.lowBit
#print axioms V2.Sound.IOP.Payment.lowBit
#check @V2.Sound.IOP.Payment.blockBit
#print axioms V2.Sound.IOP.Payment.blockBit
#check @V2.Sound.IOP.Payment.poseidonBit
#print axioms V2.Sound.IOP.Payment.poseidonBit

-- Shifts
#check @V2.Sound.IOP.Payment.wrap
#print axioms V2.Sound.IOP.Payment.wrap
#check @V2.Sound.IOP.Payment.bitWrap
#print axioms V2.Sound.IOP.Payment.bitWrap
#check @V2.Sound.IOP.Payment.carryBit
#print axioms V2.Sound.IOP.Payment.carryBit
#check @V2.Sound.IOP.Payment.advanceBit
#print axioms V2.Sound.IOP.Payment.advanceBit
#check @V2.Sound.IOP.Payment.flippedBit
#print axioms V2.Sound.IOP.Payment.flippedBit
#check @V2.Sound.IOP.Payment.rowNumber
#print axioms V2.Sound.IOP.Payment.rowNumber
#check @V2.Sound.IOP.Payment.onRow
#print axioms V2.Sound.IOP.Payment.onRow
#check @V2.Sound.IOP.Payment.here
#print axioms V2.Sound.IOP.Payment.here

-- RowIdentity
#check @V2.Sound.IOP.Payment.selSum
#print axioms V2.Sound.IOP.Payment.selSum
#check @V2.Sound.IOP.Payment.actBit
#print axioms V2.Sound.IOP.Payment.actBit
#check @V2.Sound.IOP.Payment.patternBit
#print axioms V2.Sound.IOP.Payment.patternBit
#check @V2.Sound.IOP.Payment.slotBit
#print axioms V2.Sound.IOP.Payment.slotBit
#check @V2.Sound.IOP.Payment.helperBit
#print axioms V2.Sound.IOP.Payment.helperBit
#check @V2.Sound.IOP.Payment.stateAt
#print axioms V2.Sound.IOP.Payment.stateAt
#check @V2.Sound.IOP.Payment.stateBit
#print axioms V2.Sound.IOP.Payment.stateBit
#check @V2.Sound.IOP.Payment.rowIdentity
#print axioms V2.Sound.IOP.Payment.rowIdentity

-- Mask
#check @V2.Sound.IOP.Payment.maskValue
#print axioms V2.Sound.IOP.Payment.maskValue
#check @V2.Sound.IOP.Payment.powers
#print axioms V2.Sound.IOP.Payment.powers
#check @V2.Sound.IOP.Payment.maskSum
#print axioms V2.Sound.IOP.Payment.maskSum

-- Interp
#check @V2.Sound.IOP.Payment.weightAt
#print axioms V2.Sound.IOP.Payment.weightAt
#check @V2.Sound.IOP.Payment.expandContract
#print axioms V2.Sound.IOP.Payment.expandContract
#check @V2.Sound.IOP.Payment.interpolation
#print axioms V2.Sound.IOP.Payment.interpolation

-- Total
#check @V2.Sound.IOP.Payment.helperTerm
#print axioms V2.Sound.IOP.Payment.helperTerm
#check @V2.Sound.IOP.Payment.helperSum
#print axioms V2.Sound.IOP.Payment.helperSum
#check @V2.Sound.IOP.Payment.rowTerm
#print axioms V2.Sound.IOP.Payment.rowTerm
#check @V2.Sound.IOP.Payment.rowSum
#print axioms V2.Sound.IOP.Payment.rowSum
#check @V2.Sound.IOP.Payment.helperEval
#print axioms V2.Sound.IOP.Payment.helperEval
#check @V2.Sound.IOP.Payment.booleanTotal
#print axioms V2.Sound.IOP.Payment.booleanTotal

-- Adaptive
#check @V2.Sound.IOP.Payment.adaptiveStrategy
#print axioms V2.Sound.IOP.Payment.adaptiveStrategy
#check @V2.Sound.IOP.Payment.earlierHistory
#print axioms V2.Sound.IOP.Payment.earlierHistory
#check @V2.Sound.IOP.Payment.earlierCoin
#print axioms V2.Sound.IOP.Payment.earlierCoin
#check @V2.Sound.IOP.Payment.sameStage
#print axioms V2.Sound.IOP.Payment.sameStage
#check @V2.Sound.IOP.Payment.adaptiveFinal
#print axioms V2.Sound.IOP.Payment.adaptiveFinal
#check @V2.Sound.IOP.Payment.adaptiveTables
#print axioms V2.Sound.IOP.Payment.adaptiveTables

-- Strategy
#check @V2.Sound.IOP.Payment.truthAt
#print axioms V2.Sound.IOP.Payment.truthAt
#check @V2.Sound.IOP.Payment.strategy
#print axioms V2.Sound.IOP.Payment.strategy
#check @V2.Sound.IOP.Payment.sameList
#print axioms V2.Sound.IOP.Payment.sameList
#check @V2.Sound.IOP.Payment.semanticChain
#print axioms V2.Sound.IOP.Payment.semanticChain
#check @V2.Sound.IOP.Payment.registration
#print axioms V2.Sound.IOP.Payment.registration

-- Interactive
#check @V2.Sound.IOP.Payment.interactive
#print axioms V2.Sound.IOP.Payment.interactive

-- ReaderGap
#check @V2.Sound.RO.Exchange.Strict.different
#print axioms V2.Sound.RO.Exchange.Strict.different
#check @V2.Sound.RO.Exchange.Strict.differs
#print axioms V2.Sound.RO.Exchange.Strict.differs
#check @V2.Sound.RO.Exchange.Strict.changed
#print axioms V2.Sound.RO.Exchange.Strict.changed
#check @V2.Sound.RO.Exchange.Strict.unchanged
#print axioms V2.Sound.RO.Exchange.Strict.unchanged
#check @V2.Sound.RO.Exchange.Strict.incompatible
#print axioms V2.Sound.RO.Exchange.Strict.incompatible

-- Derivation
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Slot
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Slot
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Tape
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.order
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.order
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.text
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.text
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.retry
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.retry
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.nonce
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.nonce
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.entropy
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.entropy
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.secret
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.secret
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.pre
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.pre
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.bindDomain
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.bindDomain
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.descriptor
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.descriptor
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.values
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.values
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.fixture
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.fixture
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.tree
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.tree
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.request
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.request
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.position
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.position
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.causal
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.causal
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.program
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.program
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.salts
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.salts
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.accepts
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.accepts
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.derive
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.derive
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.prior
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.prior

-- Pin
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.size
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.size
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.positionInKey
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.positionInKey
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.source
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.source
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.lengths
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.lengths
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.recoverNonce
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.recoverNonce
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.protects
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.protects
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.sameKind
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.sameKind

-- SeedLaw
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.PairLt
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.PairLt
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Bad
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Bad
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.atAttempt
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.atAttempt
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.hit
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.hit
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.small
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.small
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.retryKey
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.retryKey
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.uniqueRequest
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.uniqueRequest
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.fresh
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.fresh
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.cached
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.cached

-- TreeInputs
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.treeIndex
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.treeIndex
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.treeIndexInj
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.treeIndexInj
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.treeRequest
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.treeRequest
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.treeLaw
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.treeLaw
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Outputs
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Outputs
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.label
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.label
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.saltInput
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.saltInput
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.differentDomain
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.differentDomain
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.inputs
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.inputs
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.jointSeparation
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.jointSeparation

-- SeedSchedule
#check @V2.ZK.Hybrid.Lazy.PrivateDraws.Row
#print axioms V2.ZK.Hybrid.Lazy.PrivateDraws.Row
#check @V2.ZK.Hybrid.Lazy.PrivateDraws.gate
#print axioms V2.ZK.Hybrid.Lazy.PrivateDraws.gate
#check @V2.ZK.Hybrid.Lazy.PrivateDraws.gateLaw
#print axioms V2.ZK.Hybrid.Lazy.PrivateDraws.gateLaw
#check @V2.ZK.Hybrid.Lazy.PrivateDraws.averageBlocks
#print axioms V2.ZK.Hybrid.Lazy.PrivateDraws.averageBlocks
#check @V2.ZK.Hybrid.Lazy.PrivateDraws.runRows
#print axioms V2.ZK.Hybrid.Lazy.PrivateDraws.runRows
#check @V2.ZK.Hybrid.Lazy.PrivateDraws.rowLaw
#print axioms V2.ZK.Hybrid.Lazy.PrivateDraws.rowLaw
#check @V2.ZK.Hybrid.Lazy.PrivateDraws.reshape
#print axioms V2.ZK.Hybrid.Lazy.PrivateDraws.reshape
#check @V2.ZK.Hybrid.Lazy.PrivateDraws.seeded
#print axioms V2.ZK.Hybrid.Lazy.PrivateDraws.seeded
#check @V2.ZK.Hybrid.Lazy.PrivateDraws.seededLaw
#print axioms V2.ZK.Hybrid.Lazy.PrivateDraws.seededLaw
#check @V2.ZK.Hybrid.Lazy.PrivateDraws.seededCache
#print axioms V2.ZK.Hybrid.Lazy.PrivateDraws.seededCache

-- SeedPrivacy
#check @V2.ZK.Hybrid.Lazy.cachedStopped
#print axioms V2.ZK.Hybrid.Lazy.cachedStopped

-- Affine
#check @V2.Sound.IOP.Payment.scaleAt
#print axioms V2.Sound.IOP.Payment.scaleAt
#check @V2.Sound.IOP.Payment.laneChange
#print axioms V2.Sound.IOP.Payment.laneChange
#check @V2.Sound.IOP.Payment.changeAt
#print axioms V2.Sound.IOP.Payment.changeAt
#check @V2.Sound.IOP.Payment.fixedBase
#print axioms V2.Sound.IOP.Payment.fixedBase
#check @V2.Sound.IOP.Payment.diff
#print axioms V2.Sound.IOP.Payment.diff
#check @V2.Sound.IOP.Payment.helperChange
#print axioms V2.Sound.IOP.Payment.helperChange
#check @V2.Sound.IOP.Payment.laneDiff
#print axioms V2.Sound.IOP.Payment.laneDiff
#check @V2.Sound.IOP.Payment.terminalDiff
#print axioms V2.Sound.IOP.Payment.terminalDiff

-- Coefficients
#check @V2.Sound.IOP.Payment.node28
#print axioms V2.Sound.IOP.Payment.node28
#check @V2.Sound.IOP.Payment.distinct28
#print axioms V2.Sound.IOP.Payment.distinct28
#check @V2.Sound.IOP.Payment.samples
#print axioms V2.Sound.IOP.Payment.samples
#check @V2.Sound.IOP.Payment.roundAt
#print axioms V2.Sound.IOP.Payment.roundAt
#check @V2.Sound.IOP.Payment.coefficients
#print axioms V2.Sound.IOP.Payment.coefficients
#check @V2.Sound.IOP.Payment.recovers
#print axioms V2.Sound.IOP.Payment.recovers
#check @V2.Sound.IOP.Payment.response
#print axioms V2.Sound.IOP.Payment.response
#check @V2.Sound.IOP.Payment.affineCoefficients
#print axioms V2.Sound.IOP.Payment.affineCoefficients

-- MaskResponse
#check @V2.Sound.IOP.Payment.mono
#print axioms V2.Sound.IOP.Payment.mono
#check @V2.Sound.IOP.Payment.constantSamples
#print axioms V2.Sound.IOP.Payment.constantSamples
#check @V2.Sound.IOP.Payment.otherRound
#print axioms V2.Sound.IOP.Payment.otherRound
#check @V2.Sound.IOP.Payment.thisRound
#print axioms V2.Sound.IOP.Payment.thisRound
#check @V2.Sound.IOP.Payment.maskFunction
#print axioms V2.Sound.IOP.Payment.maskFunction
#check @V2.Sound.IOP.Payment.maskResponse
#print axioms V2.Sound.IOP.Payment.maskResponse

-- Coordinates
#check @V2.ZK.Concrete.pb
#print axioms V2.ZK.Concrete.pb
#check @V2.ZK.Concrete.dimTwo
#print axioms V2.ZK.Concrete.dimTwo
#check @V2.ZK.Concrete.extension
#print axioms V2.ZK.Concrete.extension
#check @V2.ZK.Concrete.pair
#print axioms V2.ZK.Concrete.pair
#check @V2.ZK.Concrete.unpack
#print axioms V2.ZK.Concrete.unpack
#check @V2.ZK.Concrete.recover
#print axioms V2.ZK.Concrete.recover
#check @V2.ZK.Concrete.pairInj
#print axioms V2.ZK.Concrete.pairInj
#check @V2.ZK.Concrete.unpackInj
#print axioms V2.ZK.Concrete.unpackInj
#check @V2.ZK.Concrete.basisPair
#print axioms V2.ZK.Concrete.basisPair
#check @V2.ZK.Concrete.helperPairOnto
#print axioms V2.ZK.Concrete.helperPairOnto

-- Compression
#check @V2.ZK.Concrete.JointSpace
#print axioms V2.ZK.Concrete.JointSpace
#check @V2.ZK.Concrete.entry
#print axioms V2.ZK.Concrete.entry
#check @V2.ZK.Concrete.collapse
#print axioms V2.ZK.Concrete.collapse
#check @V2.ZK.Concrete.third
#print axioms V2.ZK.Concrete.third
#check @V2.ZK.Concrete.faithful
#print axioms V2.ZK.Concrete.faithful
#check @V2.ZK.Concrete.unrestricted
#print axioms V2.ZK.Concrete.unrestricted
#check @V2.ZK.Concrete.groupOf
#print axioms V2.ZK.Concrete.groupOf
#check @V2.ZK.Concrete.withinCol
#print axioms V2.ZK.Concrete.withinCol
#check @V2.ZK.Concrete.collapsed
#print axioms V2.ZK.Concrete.collapsed

-- RankBounds
#check @V2.ZK.Concrete.maskW
#print axioms V2.ZK.Concrete.maskW
#check @V2.ZK.Concrete.thirdCol
#print axioms V2.ZK.Concrete.thirdCol
#check @V2.ZK.Concrete.S
#print axioms V2.ZK.Concrete.S
#check @V2.ZK.Concrete.projectD
#print axioms V2.ZK.Concrete.projectD
#check @V2.ZK.Concrete.projectH
#print axioms V2.ZK.Concrete.projectH
#check @V2.ZK.Concrete.spareEntry
#print axioms V2.ZK.Concrete.spareEntry
#check @V2.ZK.Concrete.dImage
#print axioms V2.ZK.Concrete.dImage
#check @V2.ZK.Concrete.hCol
#print axioms V2.ZK.Concrete.hCol
#check @V2.ZK.Concrete.hImage
#print axioms V2.ZK.Concrete.hImage
#check @V2.ZK.Concrete.spareLower
#print axioms V2.ZK.Concrete.spareLower

-- Upper
#check @V2.ZK.Concrete.U
#print axioms V2.ZK.Concrete.U
#check @V2.ZK.Concrete.J
#print axioms V2.ZK.Concrete.J
#check @V2.ZK.Concrete.inFull
#print axioms V2.ZK.Concrete.inFull
#check @V2.ZK.Concrete.compressed
#print axioms V2.ZK.Concrete.compressed
#check @V2.ZK.Concrete.jointUpper
#print axioms V2.ZK.Concrete.jointUpper
#check @V2.ZK.Concrete.rankInterval
#print axioms V2.ZK.Concrete.rankInterval

-- Publication
#check @V2.ZK.Honest.Trial.predictWords
#print axioms V2.ZK.Honest.Trial.predictWords
#check @V2.ZK.Honest.Trial.ranks
#print axioms V2.ZK.Honest.Trial.ranks
#check @V2.ZK.Honest.Trial.ready
#print axioms V2.ZK.Honest.Trial.ready
#check @V2.ZK.Honest.Trial.fromRanks
#print axioms V2.ZK.Honest.Trial.fromRanks

-- Offset
#check @V2.ZK.Concrete.both
#print axioms V2.ZK.Concrete.both
#check @V2.ZK.Concrete.wholeCol
#print axioms V2.ZK.Concrete.wholeCol
#check @V2.ZK.Concrete.liftFull
#print axioms V2.ZK.Concrete.liftFull
#check @V2.ZK.Concrete.outputW
#print axioms V2.ZK.Concrete.outputW
#check @V2.ZK.Concrete.sectionW
#print axioms V2.ZK.Concrete.sectionW
#check @V2.ZK.Concrete.residual
#print axioms V2.ZK.Concrete.residual
#check @V2.ZK.Concrete.residualZero
#print axioms V2.ZK.Concrete.residualZero
#check @V2.ZK.Concrete.baseDelta
#print axioms V2.ZK.Concrete.baseDelta
#check @V2.ZK.Concrete.deltaValue
#print axioms V2.ZK.Concrete.deltaValue

-- Batch
#check @V2.ZK.Concrete.activeOnly
#print axioms V2.ZK.Concrete.activeOnly
#check @V2.ZK.Concrete.activeBalanced
#print axioms V2.ZK.Concrete.activeBalanced
#check @V2.ZK.Concrete.displacement
#print axioms V2.ZK.Concrete.displacement
#check @V2.ZK.Concrete.offsetLaw
#print axioms V2.ZK.Concrete.offsetLaw

-- Computation
#check @V2.ZK.Honest.Trial.padding
#print axioms V2.ZK.Honest.Trial.padding
#check @V2.ZK.Honest.Trial.variationAt
#print axioms V2.ZK.Honest.Trial.variationAt
#check @V2.ZK.Honest.Trial.slope
#print axioms V2.ZK.Honest.Trial.slope
#check @V2.ZK.Honest.Trial.vary
#print axioms V2.ZK.Honest.Trial.vary
#check @V2.ZK.Honest.Trial.message
#print axioms V2.ZK.Honest.Trial.message
#check @V2.ZK.Honest.Trial.fixedPart
#print axioms V2.ZK.Honest.Trial.fixedPart
#check @V2.ZK.Honest.Trial.messageLaw
#print axioms V2.ZK.Honest.Trial.messageLaw
#check @V2.ZK.Honest.Trial.Family
#print axioms V2.ZK.Honest.Trial.Family
#check @V2.ZK.Honest.Trial.payment
#print axioms V2.ZK.Honest.Trial.payment
#check @V2.ZK.Honest.Trial.paymentDirections
#print axioms V2.ZK.Honest.Trial.paymentDirections

-- Observer
#check @V2.ZK.Hybrid.Lazy.Observer.Expansion
#print axioms V2.ZK.Hybrid.Lazy.Observer.Expansion
#check @V2.ZK.Hybrid.Lazy.Observer.Sample
#print axioms V2.ZK.Hybrid.Lazy.Observer.Sample
#check @V2.ZK.Hybrid.Lazy.Observer.Bundle
#print axioms V2.ZK.Hybrid.Lazy.Observer.Bundle
#check @V2.ZK.Hybrid.Lazy.Observer.readVec
#print axioms V2.ZK.Hybrid.Lazy.Observer.readVec
#check @V2.ZK.Hybrid.Lazy.Observer.observe
#print axioms V2.ZK.Hybrid.Lazy.Observer.observe
#check @V2.ZK.Hybrid.Lazy.Observer.observation
#print axioms V2.ZK.Hybrid.Lazy.Observer.observation
#check @V2.ZK.Hybrid.Lazy.Observer.law
#print axioms V2.ZK.Hybrid.Lazy.Observer.law

-- Allocation
#check @V2.ZK.Hybrid.Lazy.Observer.High
#print axioms V2.ZK.Hybrid.Lazy.Observer.High
#check @V2.ZK.Hybrid.Lazy.Observer.Draw
#print axioms V2.ZK.Hybrid.Lazy.Observer.Draw
#check @V2.ZK.Hybrid.Lazy.Observer.remainingSlots
#print axioms V2.ZK.Hybrid.Lazy.Observer.remainingSlots
#check @V2.ZK.Hybrid.Lazy.Observer.scanSize
#print axioms V2.ZK.Hybrid.Lazy.Observer.scanSize
#check @V2.ZK.Hybrid.Lazy.Observer.expanderCount
#print axioms V2.ZK.Hybrid.Lazy.Observer.expanderCount
#check @V2.ZK.Hybrid.Lazy.Observer.allocation
#print axioms V2.ZK.Hybrid.Lazy.Observer.allocation
#check @V2.ZK.Hybrid.Lazy.Observer.canAllocate
#print axioms V2.ZK.Hybrid.Lazy.Observer.canAllocate

-- Context
#check @V2.ZK.Campaign.paymentCircuit
#print axioms V2.ZK.Campaign.paymentCircuit
#check @V2.ZK.Campaign.observeLaw
#print axioms V2.ZK.Campaign.observeLaw
#check @V2.ZK.Campaign.paymentContext
#print axioms V2.ZK.Campaign.paymentContext
#check @V2.ZK.Campaign.seedComparison
#print axioms V2.ZK.Campaign.seedComparison

-- Crossings
#check @V2.ZK.Campaign.fieldSize
#print axioms V2.ZK.Campaign.fieldSize
#check @V2.ZK.Campaign.ceiling
#print axioms V2.ZK.Campaign.ceiling
#check @V2.ZK.Campaign.remainder
#print axioms V2.ZK.Campaign.remainder
#check @V2.ZK.Campaign.exactBound
#print axioms V2.ZK.Campaign.exactBound
#check @V2.ZK.Campaign.exactFormula
#print axioms V2.ZK.Campaign.exactFormula
#check @V2.ZK.Campaign.crossings
#print axioms V2.ZK.Campaign.crossings

-- Earlier interfaces
#check @V2.Sound.IOP.Payment.atPoint
#print axioms V2.Sound.IOP.Payment.atPoint
#check @V2.Sound.IOP.Payment.completeAir
#print axioms V2.Sound.IOP.Payment.completeAir
#check @V2.Sound.IOP.Payment.endpoint
#print axioms V2.Sound.IOP.Payment.endpoint
#check @V2.Sound.IOP.Payment.tables
#print axioms V2.Sound.IOP.Payment.tables
#check @V2.Sound.RO.Exchange.Strict.paymentBound
#print axioms V2.Sound.RO.Exchange.Strict.paymentBound
#check @V2.ZK.Concrete.correctionSite
#print axioms V2.ZK.Concrete.correctionSite
#check @V2.ZK.Concrete.balancedLaw
#print axioms V2.ZK.Concrete.balancedLaw
#check @V2.ZK.Hybrid.Lazy.trialProjection
#print axioms V2.ZK.Hybrid.Lazy.trialProjection
#check @V2.ZK.Hybrid.Lazy.stoppedPrivacy
#print axioms V2.ZK.Hybrid.Lazy.stoppedPrivacy
#check @V2.ZK.Hybrid.Lazy.jointV2
#print axioms V2.ZK.Hybrid.Lazy.jointV2
#check @V2.ZK.Campaign.Context.proof
#print axioms V2.ZK.Campaign.Context.proof
#check @V2.ZK.Campaign.many
#print axioms V2.ZK.Campaign.many

#check @V2.ZK.Honest.Trial.Fixed.mk
#print axioms V2.ZK.Honest.Trial.Fixed.mk
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Public.mk
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Public.mk
#check @V2.ZK.Hybrid.Lazy.Wiring.mk
#print axioms V2.ZK.Hybrid.Lazy.Wiring.mk
#check @V2.Sound.IOP.SemanticTests.mk
#print axioms V2.Sound.IOP.SemanticTests.mk
