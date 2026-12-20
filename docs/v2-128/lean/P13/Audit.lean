import P13.Ceiling
import P13.Values

set_option format.width 110
set_option maxRecDepth 4096
set_option pp.proofs false

-- Bound.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.Failure
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.Failure
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.bad
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.bad
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.cost
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.cost
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.atomBound
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.atomBound
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.transfer
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.transfer
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.estimate
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.estimate
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.independence
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.independence

-- Buckets.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Bucket
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Bucket
#check @V2.ZK.Campaign.Seeded.Online.Wire.Offset
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Offset
#check @V2.ZK.Campaign.Seeded.Online.Wire.layout
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.layout
#check @V2.ZK.Campaign.Seeded.Online.Wire.bucket
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.bucket
#check @V2.ZK.Campaign.Seeded.Online.Wire.blank
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.blank
#check @V2.ZK.Campaign.Seeded.Online.Wire.readSalt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.readSalt
#check @V2.ZK.Campaign.Seeded.Online.Wire.unique
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.unique
#check @V2.ZK.Campaign.Seeded.Online.Wire.meanMono
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.meanMono
#check @V2.ZK.Campaign.Seeded.Online.Wire.constantMean
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.constantMean
#check @V2.ZK.Campaign.Seeded.Online.Wire.sumMean
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.sumMean
#check @V2.ZK.Campaign.Seeded.Online.Wire.coverMean
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.coverMean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Clash
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Clash
#check @V2.ZK.Campaign.Seeded.Online.Wire.conflict
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.conflict
#check @V2.ZK.Campaign.Seeded.Online.Wire.sparse
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.sparse

-- Campaign.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.larger
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.larger
#check @V2.ZK.Campaign.Seeded.Online.Wire.tailCost
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.tailCost
#check @V2.ZK.Campaign.Seeded.Online.Wire.accumulated
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.accumulated
#check @V2.ZK.Campaign.Seeded.Online.Wire.bill
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.bill
#check @V2.ZK.Campaign.Seeded.Online.Wire.obstruction
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.obstruction

-- Ceiling.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.nonnegative
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.nonnegative
#check @V2.ZK.Campaign.Seeded.Online.Wire.remaining
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.remaining
#check @V2.ZK.Campaign.Seeded.Online.Wire.prefixCost
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.prefixCost
#check @V2.ZK.Campaign.Seeded.Online.Wire.prefixObstruction
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.prefixObstruction
#check @V2.ZK.Campaign.Seeded.Online.Wire.ceiling
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.ceiling

-- Client.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.reads
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.reads
#check @V2.ZK.Campaign.Seeded.Online.Wire.castReads
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.castReads
#check @V2.ZK.Campaign.Seeded.Online.Wire.readAsk
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.readAsk
#check @V2.ZK.Campaign.Seeded.Online.Wire.readDrive
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.readDrive
#check @V2.ZK.Campaign.Seeded.Online.Wire.visitPay
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.visitPay
#check @V2.ZK.Campaign.Seeded.Online.Wire.visitAsk
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.visitAsk
#check @V2.ZK.Campaign.Seeded.Online.Wire.batchQueries
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.batchQueries
#check @V2.ZK.Campaign.Seeded.Online.Wire.repeatPay
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.repeatPay
#check @V2.ZK.Campaign.Seeded.Online.Wire.query
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.query
#check @V2.ZK.Campaign.Seeded.Online.Wire.fixedClient
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.fixedClient
#check @V2.ZK.Campaign.Seeded.Online.Wire.allQueries
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.allQueries
#check @V2.ZK.Campaign.Seeded.Online.Wire.allPayments
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.allPayments
#check @V2.ZK.Campaign.Seeded.Online.Wire.completeQueries
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.completeQueries

-- Comparison.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.raw
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.raw
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.fromLabels
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.fromLabels
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.onlineAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.onlineAt
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.sameDecision
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.sameDecision
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.salted
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.salted
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.reading
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.reading
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.compareFirst
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.compareFirst

-- Constant.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.silent
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.silent
#check @V2.ZK.Campaign.Seeded.Online.Wire.silentCast
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.silentCast
#check @V2.ZK.Campaign.Seeded.Online.Wire.silentDrive
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.silentDrive
#check @V2.ZK.Campaign.Seeded.Online.Wire.silentPay
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.silentPay
#check @V2.ZK.Campaign.Seeded.Online.Wire.silentAsk
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.silentAsk
#check @V2.ZK.Campaign.Seeded.Online.Wire.constantResult
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.constantResult
#check @V2.ZK.Campaign.Seeded.Online.Wire.queriesConstant
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.queriesConstant
#check @V2.ZK.Campaign.Seeded.Online.Wire.paymentsConstant
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.paymentsConstant
#check @V2.ZK.Campaign.Seeded.Online.Wire.zeroAdvantage
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.zeroAdvantage

-- Cost.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.coversStore
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.coversStore
#check @V2.ZK.Campaign.Seeded.Online.Wire.manyBuckets
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.manyBuckets
#check @V2.ZK.Campaign.Seeded.Online.Wire.scaled
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.scaled
#check @V2.ZK.Campaign.Seeded.Online.Wire.paymentCost
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.paymentCost

-- Decision.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.signal
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.signal
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.decidePool
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.decidePool
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.enabledAll
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.enabledAll
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.fields
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.fields
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.modelEq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.modelEq
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.stoppedDecision
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.stoppedDecision

-- Disclosure.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.disclosed
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.disclosed
#check @V2.ZK.Campaign.Seeded.Online.Wire.seen
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.seen
#check @V2.ZK.Campaign.Seeded.Online.Wire.emptyAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.emptyAt
#check @V2.ZK.Campaign.Seeded.Online.Wire.Addresses
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Addresses
#check @V2.ZK.Campaign.Seeded.Online.Wire.addressAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.addressAt
#check @V2.ZK.Campaign.Seeded.Online.Wire.smallLog
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.smallLog
#check @V2.ZK.Campaign.Seeded.Online.Wire.firstSeen
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.firstSeen

-- Distribution.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.hashedTrial
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.hashedTrial
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.poolTrial
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.poolTrial
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.tableLaw
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.tableLaw
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.independentSalts
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.independentSalts
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.realLaw
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.realLaw
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.rawLaw
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.rawLaw

-- First.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.drawLoss
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.drawLoss
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.firstProof
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.firstProof
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.liveSignal
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.liveSignal
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.success
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.success
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.passed
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.passed
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.succeeds
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.succeeds
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.firstResult
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.firstResult

-- Folded.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.Inactive
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.Inactive
#check @V2.ZK.Campaign.Seeded.Online.Wire.padLeaf
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.padLeaf
#check @V2.ZK.Campaign.Seeded.Online.Wire.saltSlot
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.saltSlot
#check @V2.ZK.Campaign.Seeded.Online.Wire.top
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.top
#check @V2.ZK.Campaign.Seeded.Online.Wire.bottom
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.bottom
#check @V2.ZK.Campaign.Seeded.Online.Wire.saltInj
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.saltInj
#check @V2.ZK.Campaign.Seeded.Online.Wire.times
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.times
#check @V2.ZK.Campaign.Seeded.Online.Wire.noRead
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.noRead
#check @V2.ZK.Campaign.Seeded.Online.Wire.parked
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.parked
#check @V2.ZK.Campaign.Seeded.Online.Wire.paddingKey
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.paddingKey
#check @V2.ZK.Campaign.Seeded.Online.Wire.fixed
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.fixed
#check @V2.ZK.Campaign.Seeded.Online.Wire.absentBefore
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.absentBefore

-- Frames.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.shapeOK
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.shapeOK
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.lengths
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.lengths
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.pack
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.pack
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.frameOK
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.frameOK

-- Frequency.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.observeRoot
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.observeRoot
#check @V2.ZK.Campaign.Seeded.Online.Wire.firstTrial
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.firstTrial
#check @V2.ZK.Campaign.Seeded.Online.Wire.frequent
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.frequent
#check @V2.ZK.Campaign.Seeded.Online.Wire.typical
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.typical

-- Gate.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.earliestLe
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.earliestLe
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.past
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.past
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.scanned
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.scanned
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.agreeTo
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.agreeTo
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.scanPast
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.scanPast
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.trigger
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.trigger
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.enabled
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.enabled
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.tripleEq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.tripleEq
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.enabledPast
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.enabledPast
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.openSlot
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.openSlot
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.alwaysOpen
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.alwaysOpen
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.openPast
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.openPast

-- HashStep.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.source
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.source
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.callStep
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.callStep
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.nextStep
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.nextStep

-- HashTree.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.labels
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.labels
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.salts
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.salts
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.stepOK
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.stepOK
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.neededIff
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.neededIff
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.treeStep
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.treeStep

-- Limit.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.ownerObstruction
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.ownerObstruction
#check @V2.ZK.Campaign.Seeded.Online.Wire.leak
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.leak
#check @V2.ZK.Campaign.Seeded.Online.Wire.replaceArithmetic
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.replaceArithmetic
#check @V2.ZK.Campaign.Seeded.Online.Wire.leakProbe
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.leakProbe
#check @V2.ZK.Campaign.Seeded.Online.Wire.lower
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.lower
#check @V2.ZK.Campaign.Seeded.Online.Wire.crossing
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.crossing
#check @V2.ZK.Campaign.Seeded.Online.Wire.necessary
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.necessary

-- Mismatch.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.half
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.half
#check @V2.ZK.Campaign.Seeded.Online.Wire.visited
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.visited
#check @V2.ZK.Campaign.Seeded.Online.Wire.mismatch
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.mismatch

-- Origin.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.capKey
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.capKey
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.offsets
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.offsets
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.fieldAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.fieldAt
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.marked
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.marked
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.origin
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.origin
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.markSize
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.markSize
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.identified
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.identified
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.originInj
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.originInj
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.pinned
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.pinned

-- Outside.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.unequal
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.unequal
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.found
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.found
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.aligned
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.aligned
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.blockDraw
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.blockDraw
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.ready
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.ready
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.inOrder
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.inOrder
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.allBlocks
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.allBlocks
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.allReady
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.allReady
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.tripleMap
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.tripleMap
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.tripleCongr
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.tripleCongr
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.sameCircle
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.sameCircle

-- Payment.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.resultBit
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.resultBit
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.runBit
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.runBit
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.testBit
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.testBit
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.matchesBit
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.matchesBit
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.observeFirst
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.observeFirst
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.done
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.done
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.paymentLaw
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.paymentLaw
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.paymentClose
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.paymentClose
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.observer
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.observer
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.realBit
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.realBit
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.oneCost
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.oneCost
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.singlePayment
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.singlePayment
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.exactPublication
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.exactPublication
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.oneSmall
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.oneSmall
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.realPublication
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.realPublication
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.realIndependence
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.realIndependence

-- Prefix.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.rank
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.rank
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.call
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.call
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.twig
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.twig
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.whenTree
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.whenTree
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.beforeGuard
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.beforeGuard
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.callTime
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.callTime
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.treeTime
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.treeTime
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.earlierCall
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.earlierCall
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.earlierTree
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.earlierTree
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.early
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.early
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.stage
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.stage
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.active
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.active
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.stable
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.stable
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.parentOpen
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.parentOpen

-- Publication.lean
#check @V2.ZK.Honest.Trial.Four.slack
#print axioms V2.ZK.Honest.Trial.Four.slack
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.imageOf
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.imageOf
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.boundedLists
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.boundedLists
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.universeExists
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.universeExists
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.publishes
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.publishes
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.poolSuccess
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.poolSuccess
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.exactLower
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.exactLower
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.publication
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.publication

-- Retention.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.off
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.off
#check @V2.ZK.Campaign.Seeded.Online.Wire.skipped
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.skipped
#check @V2.ZK.Campaign.Seeded.Online.Wire.usedTree
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.usedTree

-- Sampler.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.failedDraw
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.failedDraw
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.readAll
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.readAll
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.firstError
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.firstError
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.noFailure
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.noFailure
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.samplerLoss
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.samplerLoss

-- Saved.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.keptAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.keptAt
#check @V2.ZK.Campaign.Seeded.Online.Wire.stored
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.stored

-- Scan.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.firstDifference
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.firstDifference
#check @V2.ZK.Campaign.Seeded.Online.Wire.block
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.block
#check @V2.ZK.Campaign.Seeded.Online.Wire.wordEq
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.wordEq
#check @V2.ZK.Campaign.Seeded.Online.Wire.stoppedEarly
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.stoppedEarly
#check @V2.ZK.Campaign.Seeded.Online.Wire.scanStable
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.scanStable
#check @V2.ZK.Campaign.Seeded.Online.Wire.assembledScan
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.assembledScan

-- Trace.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.clearAt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.clearAt
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.complete
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.complete
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.advance
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.advance
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.replay
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.replay

-- Unconditional.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.attempt
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.attempt
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.samplePool
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.samplePool
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.reference
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.reference
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.replayBound
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.replayBound
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.privateLoss
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.privateLoss
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.comparison
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.comparison
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.twoInputs
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.twoInputs

-- Values.lean
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.values
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.values
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.valuesAgree
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.valuesAgree
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.readValues
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.readValues
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.viaTable
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.viaTable
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.derived
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.derived
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.independent
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.independent
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.valueLaw
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.valueLaw
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.commonValues
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.commonValues
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.valuesClose
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.valuesClose
#check @V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.valuesIndependent
#print axioms V2.ZK.Campaign.Seeded.Online.Wire.TrialHash.valuesIndependent
