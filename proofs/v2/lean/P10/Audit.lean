import P10.Calls
import P10.Retained
import P10.Sequential
import P10.Products

set_option format.width 112
set_option pp.fullNames true

-- Adaptive.lean
#check @V2.ZK.Hybrid.Lazy.Secret.Play
#print axioms V2.ZK.Hybrid.Lazy.Secret.Play
#check @V2.ZK.Hybrid.Lazy.Secret.dry
#print axioms V2.ZK.Hybrid.Lazy.Secret.dry
#check @V2.ZK.Hybrid.Lazy.Secret.keys
#print axioms V2.ZK.Hybrid.Lazy.Secret.keys
#check @V2.ZK.Hybrid.Lazy.Secret.localised
#print axioms V2.ZK.Hybrid.Lazy.Secret.localised
#check @V2.ZK.Hybrid.Lazy.Secret.suffix
#print axioms V2.ZK.Hybrid.Lazy.Secret.suffix
#check @V2.ZK.Hybrid.Lazy.Secret.ideal
#print axioms V2.ZK.Hybrid.Lazy.Secret.ideal
#check @V2.ZK.Hybrid.Lazy.Secret.simulation
#print axioms V2.ZK.Hybrid.Lazy.Secret.simulation
#check @V2.ZK.Hybrid.Lazy.Secret.payIdeal
#print axioms V2.ZK.Hybrid.Lazy.Secret.payIdeal
#check @V2.ZK.Hybrid.Lazy.Secret.mix
#print axioms V2.ZK.Hybrid.Lazy.Secret.mix
#check @V2.ZK.Hybrid.Lazy.Secret.simulate
#print axioms V2.ZK.Hybrid.Lazy.Secret.simulate

-- Base.lean
#check @V2.ZK.Concrete.Fibre.Base.substitution
#print axioms V2.ZK.Concrete.Fibre.Base.substitution
#check @V2.ZK.Concrete.Fibre.Base.Vec
#print axioms V2.ZK.Concrete.Fibre.Base.Vec
#check @V2.ZK.Concrete.Fibre.Base.Pol
#print axioms V2.ZK.Concrete.Fibre.Base.Pol
#check @V2.ZK.Concrete.Fibre.Base.pb
#print axioms V2.ZK.Concrete.Fibre.Base.pb
#check @V2.ZK.Concrete.Fibre.Base.dim
#print axioms V2.ZK.Concrete.Fibre.Base.dim
#check @V2.ZK.Concrete.Fibre.Base.index
#print axioms V2.ZK.Concrete.Fibre.Base.index
#check @V2.ZK.Concrete.Fibre.Base.basis
#print axioms V2.ZK.Concrete.Fibre.Base.basis
#check @V2.ZK.Concrete.Fibre.Base.proj
#print axioms V2.ZK.Concrete.Fibre.Base.proj
#check @V2.ZK.Concrete.Fibre.Base.component
#print axioms V2.ZK.Concrete.Fibre.Base.component
#check @V2.ZK.Concrete.Fibre.Base.unpack
#print axioms V2.ZK.Concrete.Fibre.Base.unpack
#check @V2.ZK.Concrete.Fibre.Base.coefficient
#print axioms V2.ZK.Concrete.Fibre.Base.coefficient
#check @V2.ZK.Concrete.Fibre.Base.variableAt
#print axioms V2.ZK.Concrete.Fibre.Base.variableAt
#check @V2.ZK.Concrete.Fibre.Base.linear
#print axioms V2.ZK.Concrete.Fibre.Base.linear
#check @V2.ZK.Concrete.Fibre.Base.vector
#print axioms V2.ZK.Concrete.Fibre.Base.vector
#check @V2.ZK.Concrete.Fibre.Base.sample
#print axioms V2.ZK.Concrete.Fibre.Base.sample
#check @V2.ZK.Concrete.Fibre.Base.valid
#print axioms V2.ZK.Concrete.Fibre.Base.valid
#check @V2.ZK.Concrete.Fibre.Base.entry
#print axioms V2.ZK.Concrete.Fibre.Base.entry

-- Calls.lean
#check @V2.ZK.Campaign.Seeded.Request
#print axioms V2.ZK.Campaign.Seeded.Request
#check @V2.ZK.Campaign.Seeded.Calls
#print axioms V2.ZK.Campaign.Seeded.Calls
#check @V2.ZK.Campaign.Seeded.issue
#print axioms V2.ZK.Campaign.Seeded.issue
#check @V2.ZK.Campaign.Seeded.compile
#print axioms V2.ZK.Campaign.Seeded.compile
#check @V2.ZK.Campaign.Seeded.emptyHistory
#print axioms V2.ZK.Campaign.Seeded.emptyHistory
#check @V2.ZK.Campaign.Seeded.many
#print axioms V2.ZK.Campaign.Seeded.many

-- Circle.lean
#check @V2.ZK.Concrete.Fibre.Circle.den
#print axioms V2.ZK.Concrete.Fibre.Circle.den
#check @V2.ZK.Concrete.Fibre.Circle.abscissa
#print axioms V2.ZK.Concrete.Fibre.Circle.abscissa
#check @V2.ZK.Concrete.Fibre.Circle.next
#print axioms V2.ZK.Concrete.Fibre.Circle.next
#check @V2.ZK.Concrete.Fibre.Circle.noPole
#print axioms V2.ZK.Concrete.Fibre.Circle.noPole
#check @V2.ZK.Concrete.Fibre.Circle.Input
#print axioms V2.ZK.Concrete.Fibre.Circle.Input
#check @V2.ZK.Concrete.Fibre.Circle.Has
#print axioms V2.ZK.Concrete.Fibre.Circle.Has
#check @V2.ZK.Concrete.Fibre.Circle.Has.const
#print axioms V2.ZK.Concrete.Fibre.Circle.Has.const
#check @V2.ZK.Concrete.Fibre.Circle.Has.mono
#print axioms V2.ZK.Concrete.Fibre.Circle.Has.mono
#check @V2.ZK.Concrete.Fibre.Circle.Has.mul
#print axioms V2.ZK.Concrete.Fibre.Circle.Has.mul
#check @V2.ZK.Concrete.Fibre.Circle.Has.sub
#print axioms V2.ZK.Concrete.Fibre.Circle.Has.sub
#check @V2.ZK.Concrete.Fibre.Circle.Has.pow
#print axioms V2.ZK.Concrete.Fibre.Circle.Has.pow
#check @V2.ZK.Concrete.Fibre.Circle.coord
#print axioms V2.ZK.Concrete.Fibre.Circle.coord
#check @V2.ZK.Concrete.Fibre.Circle.denominator
#print axioms V2.ZK.Concrete.Fibre.Circle.denominator
#check @V2.ZK.Concrete.Fibre.Circle.iterate
#print axioms V2.ZK.Concrete.Fibre.Circle.iterate
#check @V2.ZK.Concrete.Fibre.Circle.product
#print axioms V2.ZK.Concrete.Fibre.Circle.product
#check @V2.ZK.Concrete.Fibre.Circle.numerator
#print axioms V2.ZK.Concrete.Fibre.Circle.numerator
#check @V2.ZK.Concrete.Fibre.Circle.weight
#print axioms V2.ZK.Concrete.Fibre.Circle.weight

-- Clearing.lean
#check @V2.ZK.Concrete.Fibre.descend
#print axioms V2.ZK.Concrete.Fibre.descend
#check @V2.ZK.Concrete.Fibre.Cleared
#print axioms V2.ZK.Concrete.Fibre.Cleared
#check @V2.ZK.Concrete.Fibre.testValue
#print axioms V2.ZK.Concrete.Fibre.testValue
#check @V2.ZK.Concrete.Fibre.screen
#print axioms V2.ZK.Concrete.Fibre.screen

-- Clock.lean
#check @V2.Sound.RO.Exchange.Strict.Run.tick
#print axioms V2.Sound.RO.Exchange.Strict.Run.tick
#check @V2.Sound.RO.Exchange.Strict.Run.earlier
#print axioms V2.Sound.RO.Exchange.Strict.Run.earlier
#check @V2.Sound.RO.Exchange.Strict.Run.Steps
#print axioms V2.Sound.RO.Exchange.Strict.Run.Steps
#check @V2.Sound.RO.Exchange.Strict.Run.schedule
#print axioms V2.Sound.RO.Exchange.Strict.Run.schedule
#check @V2.Sound.RO.Exchange.Strict.Run.findSlot
#print axioms V2.Sound.RO.Exchange.Strict.Run.findSlot
#check @V2.Sound.RO.Exchange.Strict.Run.found
#print axioms V2.Sound.RO.Exchange.Strict.Run.found
#check @V2.Sound.RO.Exchange.Strict.Run.Recorded
#print axioms V2.Sound.RO.Exchange.Strict.Run.Recorded
#check @V2.Sound.RO.Exchange.Strict.Run.script
#print axioms V2.Sound.RO.Exchange.Strict.Run.script
#check @V2.Sound.RO.Exchange.Strict.Run.ledger
#print axioms V2.Sound.RO.Exchange.Strict.Run.ledger

-- Degrees.lean
#check @V2.ZK.Concrete.Fibre.Form.weighted
#print axioms V2.ZK.Concrete.Fibre.Form.weighted
#check @V2.ZK.Concrete.Fibre.rowCost
#print axioms V2.ZK.Concrete.Fibre.rowCost
#check @V2.ZK.Concrete.Fibre.successor
#print axioms V2.ZK.Concrete.Fibre.successor
#check @V2.ZK.Concrete.Fibre.sharp
#print axioms V2.ZK.Concrete.Fibre.sharp

-- Draws.lean
#check @V2.Sound.RO.Exchange.Strict.Run.probe
#print axioms V2.Sound.RO.Exchange.Strict.Run.probe
#check @V2.Sound.RO.Exchange.Strict.Run.get
#print axioms V2.Sound.RO.Exchange.Strict.Run.get
#check @V2.Sound.RO.Exchange.Strict.Run.readStream
#print axioms V2.Sound.RO.Exchange.Strict.Run.readStream
#check @V2.Sound.RO.Exchange.Strict.Run.oodWord
#print axioms V2.Sound.RO.Exchange.Strict.Run.oodWord
#check @V2.Sound.RO.Exchange.Strict.Run.complete
#print axioms V2.Sound.RO.Exchange.Strict.Run.complete
#check @V2.Sound.RO.Exchange.Strict.Run.packValue
#print axioms V2.Sound.RO.Exchange.Strict.Run.packValue
#check @V2.Sound.RO.Exchange.Strict.Run.whole
#print axioms V2.Sound.RO.Exchange.Strict.Run.whole
#check @V2.Sound.RO.Exchange.Strict.Run.RoundOrder
#print axioms V2.Sound.RO.Exchange.Strict.Run.RoundOrder
#check @V2.Sound.RO.Exchange.Strict.Run.semantic
#print axioms V2.Sound.RO.Exchange.Strict.Run.semantic
#check @V2.Sound.RO.Exchange.Strict.Run.finalRound
#print axioms V2.Sound.RO.Exchange.Strict.Run.finalRound

-- Entries.lean
#check @V2.ZK.Concrete.Fibre.step
#print axioms V2.ZK.Concrete.Fibre.step
#check @V2.ZK.Concrete.Fibre.basis
#print axioms V2.ZK.Concrete.Fibre.basis
#check @V2.ZK.Concrete.Fibre.power
#print axioms V2.ZK.Concrete.Fibre.power
#check @V2.ZK.Concrete.Fibre.degree
#print axioms V2.ZK.Concrete.Fibre.degree
#check @V2.ZK.Concrete.Fibre.value
#print axioms V2.ZK.Concrete.Fibre.value
#check @V2.ZK.Concrete.Fibre.atNodes
#print axioms V2.ZK.Concrete.Fibre.atNodes
#check @V2.ZK.Concrete.Fibre.basisEntry
#print axioms V2.ZK.Concrete.Fibre.basisEntry
#check @V2.ZK.Concrete.Fibre.leafEntry
#print axioms V2.ZK.Concrete.Fibre.leafEntry
#check @V2.ZK.Concrete.Fibre.embedded
#print axioms V2.ZK.Concrete.Fibre.embedded
#check @V2.ZK.Concrete.Fibre.lifted
#print axioms V2.ZK.Concrete.Fibre.lifted
#check @V2.ZK.Concrete.Fibre.weightEntry
#print axioms V2.ZK.Concrete.Fibre.weightEntry
#check @V2.ZK.Concrete.Fibre.dualSame
#print axioms V2.ZK.Concrete.Fibre.dualSame
#check @V2.ZK.Concrete.Fibre.foldedEntry
#print axioms V2.ZK.Concrete.Fibre.foldedEntry
#check @V2.ZK.Concrete.Fibre.trace
#print axioms V2.ZK.Concrete.Fibre.trace
#check @V2.ZK.Concrete.Fibre.helper
#print axioms V2.ZK.Concrete.Fibre.helper
#check @V2.ZK.Concrete.Fibre.mask
#print axioms V2.ZK.Concrete.Fibre.mask

-- Fibre.lean
#check @V2.ZK.Honest.Trial.polynomial
#print axioms V2.ZK.Honest.Trial.polynomial
#check @V2.ZK.Honest.Trial.replaceScan
#print axioms V2.ZK.Honest.Trial.replaceScan
#check @V2.ZK.Honest.Trial.specialisation
#print axioms V2.ZK.Honest.Trial.specialisation
#check @V2.ZK.Honest.Trial.fibre
#print axioms V2.ZK.Honest.Trial.fibre
#check @V2.ZK.Honest.Trial.fromSpecialisation
#print axioms V2.ZK.Honest.Trial.fromSpecialisation

-- Fold.lean
#check @V2.ZK.Concrete.Fibre.dualW
#print axioms V2.ZK.Concrete.Fibre.dualW
#check @V2.ZK.Concrete.Fibre.dualL
#print axioms V2.ZK.Concrete.Fibre.dualL
#check @V2.ZK.Concrete.Fibre.factor
#print axioms V2.ZK.Concrete.Fibre.factor
#check @V2.ZK.Concrete.Fibre.factorNZ
#print axioms V2.ZK.Concrete.Fibre.factorNZ
#check @V2.ZK.Concrete.Fibre.foldDegree
#print axioms V2.ZK.Concrete.Fibre.foldDegree
#check @V2.ZK.Concrete.Fibre.foldLast
#print axioms V2.ZK.Concrete.Fibre.foldLast
#check @V2.ZK.Concrete.Fibre.hdeg
#print axioms V2.ZK.Concrete.Fibre.hdeg
#check @V2.ZK.Concrete.Fibre.helperEntry
#print axioms V2.ZK.Concrete.Fibre.helperEntry

-- Groups.lean
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Group
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Group
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.countGroups
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.countGroups
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.position
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.position
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.readField
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.readField
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.checkWord
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.checkWord
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.concealed
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.concealed
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.classify
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.classify
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.privatePart
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.privatePart
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.protectedKey
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.protectedKey
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.separated
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.separated

-- Helper.lean
#check @V2.ZK.Concrete.Fibre.helperBudget
#print axioms V2.ZK.Concrete.Fibre.helperBudget
#check @V2.ZK.Concrete.Fibre.helperPolynomial
#print axioms V2.ZK.Concrete.Fibre.helperPolynomial

-- Lift.lean
#check @V2.ZK.Concrete.Fibre.GForm
#print axioms V2.ZK.Concrete.Fibre.GForm
#check @V2.ZK.Concrete.Fibre.GForm.const
#print axioms V2.ZK.Concrete.Fibre.GForm.const
#check @V2.ZK.Concrete.Fibre.GForm.mono
#print axioms V2.ZK.Concrete.Fibre.GForm.mono
#check @V2.ZK.Concrete.Fibre.GForm.add
#print axioms V2.ZK.Concrete.Fibre.GForm.add
#check @V2.ZK.Concrete.Fibre.GForm.mul
#print axioms V2.ZK.Concrete.Fibre.GForm.mul
#check @V2.ZK.Concrete.Fibre.GForm.pow
#print axioms V2.ZK.Concrete.Fibre.GForm.pow
#check @V2.ZK.Concrete.Fibre.GForm.sum
#print axioms V2.ZK.Concrete.Fibre.GForm.sum
#check @V2.ZK.Concrete.Fibre.liftEval
#print axioms V2.ZK.Concrete.Fibre.liftEval
#check @V2.ZK.Concrete.Fibre.baseChange
#print axioms V2.ZK.Concrete.Fibre.baseChange
#check @V2.ZK.Concrete.Fibre.Form.extend
#print axioms V2.ZK.Concrete.Fibre.Form.extend
#check @V2.ZK.Concrete.Fibre.denom
#print axioms V2.ZK.Concrete.Fibre.denom
#check @V2.ZK.Concrete.Fibre.denomNZ
#print axioms V2.ZK.Concrete.Fibre.denomNZ
#check @V2.ZK.Concrete.Fibre.scaleForm
#print axioms V2.ZK.Concrete.Fibre.scaleForm
#check @V2.ZK.Concrete.Fibre.uniformW
#print axioms V2.ZK.Concrete.Fibre.uniformW
#check @V2.ZK.Concrete.Fibre.kappaForm
#print axioms V2.ZK.Concrete.Fibre.kappaForm
#check @V2.ZK.Concrete.Fibre.pairForm
#print axioms V2.ZK.Concrete.Fibre.pairForm
#check @V2.ZK.Concrete.Fibre.alphaForm
#print axioms V2.ZK.Concrete.Fibre.alphaForm
#check @V2.ZK.Concrete.Fibre.betaForm
#print axioms V2.ZK.Concrete.Fibre.betaForm

-- Mask.lean
#check @V2.ZK.Concrete.Fibre.deg
#print axioms V2.ZK.Concrete.Fibre.deg
#check @V2.ZK.Concrete.Fibre.scale
#print axioms V2.ZK.Concrete.Fibre.scale
#check @V2.ZK.Concrete.Fibre.scaleNZ
#print axioms V2.ZK.Concrete.Fibre.scaleNZ
#check @V2.ZK.Concrete.Fibre.wEntry
#print axioms V2.ZK.Concrete.Fibre.wEntry
#check @V2.ZK.Concrete.Fibre.budget
#print axioms V2.ZK.Concrete.Fibre.budget
#check @V2.ZK.Concrete.Fibre.maskPolynomial
#print axioms V2.ZK.Concrete.Fibre.maskPolynomial

-- Merkle.lean
#check @V2.Sound.RO.Exchange.Strict.Run.path
#print axioms V2.Sound.RO.Exchange.Strict.Run.path
#check @V2.Sound.RO.Exchange.Strict.Run.Locations
#print axioms V2.Sound.RO.Exchange.Strict.Run.Locations
#check @V2.Sound.RO.Exchange.Strict.Run.Layers
#print axioms V2.Sound.RO.Exchange.Strict.Run.Layers
#check @V2.Sound.RO.Exchange.Strict.Run.active
#print axioms V2.Sound.RO.Exchange.Strict.Run.active
#check @V2.Sound.RO.Exchange.Strict.Run.sibling
#print axioms V2.Sound.RO.Exchange.Strict.Run.sibling
#check @V2.Sound.RO.Exchange.Strict.Run.siblings
#print axioms V2.Sound.RO.Exchange.Strict.Run.siblings
#check @V2.Sound.RO.Exchange.Strict.Run.area
#print axioms V2.Sound.RO.Exchange.Strict.Run.area
#check @V2.Sound.RO.Exchange.Strict.Run.Merge
#print axioms V2.Sound.RO.Exchange.Strict.Run.Merge
#check @V2.Sound.RO.Exchange.Strict.Run.ascend
#print axioms V2.Sound.RO.Exchange.Strict.Run.ascend
#check @V2.Sound.RO.Exchange.Strict.Run.authenticate
#print axioms V2.Sound.RO.Exchange.Strict.Run.authenticate
#check @V2.Sound.RO.Exchange.Strict.Run.divisor
#print axioms V2.Sound.RO.Exchange.Strict.Run.divisor
#check @V2.Sound.RO.Exchange.Strict.Run.hint
#print axioms V2.Sound.RO.Exchange.Strict.Run.hint
#check @V2.Sound.RO.Exchange.Strict.Run.hints
#print axioms V2.Sound.RO.Exchange.Strict.Run.hints
#check @V2.Sound.RO.Exchange.Strict.Run.inverse
#print axioms V2.Sound.RO.Exchange.Strict.Run.inverse

-- Numerics.lean
#check @V2.ZK.Campaign.Seeded.loss
#print axioms V2.ZK.Campaign.Seeded.loss
#check @V2.ZK.Campaign.Seeded.limit
#print axioms V2.ZK.Campaign.Seeded.limit
#check @V2.ZK.Campaign.Seeded.total
#print axioms V2.ZK.Campaign.Seeded.total
#check @V2.ZK.Campaign.Seeded.floorValue
#print axioms V2.ZK.Campaign.Seeded.floorValue
#check @V2.ZK.Campaign.Seeded.monotone
#print axioms V2.ZK.Campaign.Seeded.monotone
#check @V2.ZK.Campaign.Seeded.evaluation
#print axioms V2.ZK.Campaign.Seeded.evaluation
#check @V2.ZK.Campaign.Seeded.boundary
#print axioms V2.ZK.Campaign.Seeded.boundary
#check @V2.ZK.Campaign.Seeded.largest
#print axioms V2.ZK.Campaign.Seeded.largest
#check @V2.ZK.Campaign.Seeded.oracleOnly
#print axioms V2.ZK.Campaign.Seeded.oracleOnly

-- Path.lean
#check @V2.Sound.RO.Exchange.Strict.Run.replay
#print axioms V2.Sound.RO.Exchange.Strict.Run.replay
#check @V2.Sound.RO.Exchange.Strict.Run.prefixReplay
#print axioms V2.Sound.RO.Exchange.Strict.Run.prefixReplay
#check @V2.Sound.RO.Exchange.Strict.Run.links
#print axioms V2.Sound.RO.Exchange.Strict.Run.links
#check @V2.Sound.RO.Exchange.Strict.Run.descending
#print axioms V2.Sound.RO.Exchange.Strict.Run.descending
#check @V2.Sound.RO.Exchange.Strict.Run.Ledger
#print axioms V2.Sound.RO.Exchange.Strict.Run.Ledger
#check @V2.Sound.RO.Exchange.Strict.Run.frame
#print axioms V2.Sound.RO.Exchange.Strict.Run.frame
#check @V2.Sound.RO.Exchange.Strict.Run.priorPath
#print axioms V2.Sound.RO.Exchange.Strict.Run.priorPath
#check @V2.Sound.RO.Exchange.Strict.Run.inOrder
#print axioms V2.Sound.RO.Exchange.Strict.Run.inOrder
#check @V2.Sound.RO.Exchange.Strict.Run.precedesZero
#print axioms V2.Sound.RO.Exchange.Strict.Run.precedesZero

-- Payment.lean
#check @V2.ZK.Campaign.Seeded.simulatedCall
#print axioms V2.ZK.Campaign.Seeded.simulatedCall
#check @V2.ZK.Campaign.Seeded.law
#print axioms V2.ZK.Campaign.Seeded.law
#check @V2.ZK.Campaign.Seeded.Play
#print axioms V2.ZK.Campaign.Seeded.Play
#check @V2.ZK.Campaign.Seeded.payment
#print axioms V2.ZK.Campaign.Seeded.payment
#check @V2.ZK.Campaign.Seeded.campaign
#print axioms V2.ZK.Campaign.Seeded.campaign

-- Permutation.lean
#check @V2.ZK.Honest.Trial.Lines.reorder
#print axioms V2.ZK.Honest.Trial.Lines.reorder
#check @V2.ZK.Concrete.Fibre.lane
#print axioms V2.ZK.Concrete.Fibre.lane
#check @V2.ZK.Concrete.Fibre.bounds
#print axioms V2.ZK.Concrete.Fibre.bounds
#check @V2.ZK.Concrete.Fibre.moveLeaf
#print axioms V2.ZK.Concrete.Fibre.moveLeaf
#check @V2.ZK.Concrete.Fibre.shift
#print axioms V2.ZK.Concrete.Fibre.shift
#check @V2.ZK.Concrete.Fibre.moveTrace
#print axioms V2.ZK.Concrete.Fibre.moveTrace
#check @V2.ZK.Concrete.Fibre.moveW
#print axioms V2.ZK.Concrete.Fibre.moveW
#check @V2.ZK.Concrete.Fibre.moveL
#print axioms V2.ZK.Concrete.Fibre.moveL
#check @V2.ZK.Concrete.Fibre.rowBound
#print axioms V2.ZK.Concrete.Fibre.rowBound
#check @V2.ZK.Concrete.Fibre.reindexH
#print axioms V2.ZK.Concrete.Fibre.reindexH
#check @V2.ZK.Concrete.Fibre.moveHelper
#print axioms V2.ZK.Concrete.Fibre.moveHelper
#check @V2.ZK.Concrete.Fibre.moveMinor
#print axioms V2.ZK.Concrete.Fibre.moveMinor
#check @V2.ZK.Concrete.Fibre.transfer
#print axioms V2.ZK.Concrete.Fibre.transfer

-- Prefix.lean
#check @V2.Sound.RO.Exchange.Partial.outside
#print axioms V2.Sound.RO.Exchange.Partial.outside
#check @V2.Sound.RO.Exchange.Partial.outside_ok
#print axioms V2.Sound.RO.Exchange.Partial.outside_ok
#check @V2.Sound.RO.Exchange.Partial.scan
#print axioms V2.Sound.RO.Exchange.Partial.scan
#check @V2.Sound.RO.Exchange.Partial.scan_ok
#print axioms V2.Sound.RO.Exchange.Partial.scan_ok
#check @V2.Sound.RO.Exchange.Partial.unpack
#print axioms V2.Sound.RO.Exchange.Partial.unpack
#check @V2.Sound.RO.Exchange.Partial.unpack_ok
#print axioms V2.Sound.RO.Exchange.Partial.unpack_ok

-- Products.lean
#check @V2.ZK.Concrete.Fibre.Base.Products
#print axioms V2.ZK.Concrete.Fibre.Base.Products
#check @V2.ZK.Concrete.Fibre.Base.certified
#print axioms V2.ZK.Concrete.Fibre.Base.certified
#check @V2.ZK.Concrete.Fibre.Base.products
#print axioms V2.ZK.Concrete.Fibre.Base.products

-- Projection.lean
#check @V2.ZK.Concrete.Fibre.Nodes
#print axioms V2.ZK.Concrete.Fibre.Nodes
#check @V2.ZK.Concrete.Fibre.Poly
#print axioms V2.ZK.Concrete.Fibre.Poly
#check @V2.ZK.Concrete.Fibre.Entry
#print axioms V2.ZK.Concrete.Fibre.Entry
#check @V2.ZK.Concrete.Fibre.constant
#print axioms V2.ZK.Concrete.Fibre.constant
#check @V2.ZK.Concrete.Fibre.projectDet
#print axioms V2.ZK.Concrete.Fibre.projectDet
#check @V2.ZK.Concrete.Fibre.witness
#print axioms V2.ZK.Concrete.Fibre.witness

-- Public.lean
#check @V2.Sound.RO.Exchange.Strict.Run.Envelope
#print axioms V2.Sound.RO.Exchange.Strict.Run.Envelope
#check @V2.Sound.RO.Exchange.Strict.Run.addr
#print axioms V2.Sound.RO.Exchange.Strict.Run.addr
#check @V2.Sound.RO.Exchange.Strict.Run.u64
#print axioms V2.Sound.RO.Exchange.Strict.Run.u64
#check @V2.Sound.RO.Exchange.Strict.Run.encodeWords
#print axioms V2.Sound.RO.Exchange.Strict.Run.encodeWords
#check @V2.Sound.RO.Exchange.Strict.Run.encodedLength
#print axioms V2.Sound.RO.Exchange.Strict.Run.encodedLength
#check @V2.Sound.RO.Exchange.Strict.Run.state
#print axioms V2.Sound.RO.Exchange.Strict.Run.state
#check @V2.Sound.RO.Exchange.Strict.Run.payment
#print axioms V2.Sound.RO.Exchange.Strict.Run.payment
#check @V2.Sound.RO.Exchange.Strict.Run.publicBytes
#print axioms V2.Sound.RO.Exchange.Strict.Run.publicBytes
#check @V2.Sound.RO.Exchange.Strict.Run.sizes
#print axioms V2.Sound.RO.Exchange.Strict.Run.sizes

-- Publication.lean
#check @V2.ZK.Honest.Trial.fixedNodes
#print axioms V2.ZK.Honest.Trial.fixedNodes
#check @V2.ZK.Honest.Trial.circleOK
#print axioms V2.ZK.Honest.Trial.circleOK
#check @V2.ZK.Honest.Trial.fixedPoints
#print axioms V2.ZK.Honest.Trial.fixedPoints
#check @V2.ZK.Honest.Trial.TraceData
#print axioms V2.ZK.Honest.Trial.TraceData
#check @V2.ZK.Honest.Trial.HelperData
#print axioms V2.ZK.Honest.Trial.HelperData
#check @V2.ZK.Honest.Trial.MaskData
#print axioms V2.ZK.Honest.Trial.MaskData
#check @V2.ZK.Honest.Trial.certificates
#print axioms V2.ZK.Honest.Trial.certificates
#check @V2.ZK.Honest.Trial.fromRows
#print axioms V2.ZK.Honest.Trial.fromRows

-- Read.lean
#check @V2.Sound.RO.Exchange.Strict.Run.finalWords
#print axioms V2.Sound.RO.Exchange.Strict.Run.finalWords
#check @V2.Sound.RO.Exchange.Strict.Run.Execution
#print axioms V2.Sound.RO.Exchange.Strict.Run.Execution
#check @V2.Sound.RO.Exchange.Strict.Run.read
#print axioms V2.Sound.RO.Exchange.Strict.Run.read

-- Retained.lean
#check @V2.ZK.Hybrid.Lazy.compareSaved
#print axioms V2.ZK.Hybrid.Lazy.compareSaved
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Events
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.Events
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.eventAt
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.eventAt
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.eventBound
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.eventBound
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.retainedAgreement
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.retainedAgreement
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.groupedAfter
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.groupedAfter

-- Secret.lean
#check @V2.ZK.Hybrid.Lazy.Secret.Batch
#print axioms V2.ZK.Hybrid.Lazy.Secret.Batch
#check @V2.ZK.Hybrid.Lazy.Secret.Tail
#print axioms V2.ZK.Hybrid.Lazy.Secret.Tail
#check @V2.ZK.Hybrid.Lazy.Secret.Risk
#print axioms V2.ZK.Hybrid.Lazy.Secret.Risk
#check @V2.ZK.Hybrid.Lazy.Secret.hit
#print axioms V2.ZK.Hybrid.Lazy.Secret.hit
#check @V2.ZK.Hybrid.Lazy.Secret.small
#print axioms V2.ZK.Hybrid.Lazy.Secret.small
#check @V2.ZK.Hybrid.Lazy.Secret.answers
#print axioms V2.ZK.Hybrid.Lazy.Secret.answers
#check @V2.ZK.Hybrid.Lazy.Secret.extended
#print axioms V2.ZK.Hybrid.Lazy.Secret.extended
#check @V2.ZK.Hybrid.Lazy.Secret.agree
#print axioms V2.ZK.Hybrid.Lazy.Secret.agree
#check @V2.ZK.Hybrid.Lazy.Secret.cost
#print axioms V2.ZK.Hybrid.Lazy.Secret.cost
#check @V2.ZK.Hybrid.Lazy.Secret.one
#print axioms V2.ZK.Hybrid.Lazy.Secret.one

-- Sequential.lean
#check @V2.Sound.RO.Exchange.Strict.Run.Online.collect
#print axioms V2.Sound.RO.Exchange.Strict.Run.Online.collect
#check @V2.Sound.RO.Exchange.Strict.Run.Online.collected
#print axioms V2.Sound.RO.Exchange.Strict.Run.Online.collected
#check @V2.Sound.RO.Exchange.Strict.Run.Online.issued
#print axioms V2.Sound.RO.Exchange.Strict.Run.Online.issued
#check @V2.Sound.RO.Exchange.Strict.Run.Online.readCoins
#print axioms V2.Sound.RO.Exchange.Strict.Run.Online.readCoins
#check @V2.Sound.RO.Exchange.Strict.Run.Online.attempt
#print axioms V2.Sound.RO.Exchange.Strict.Run.Online.attempt
#check @V2.Sound.RO.Exchange.Strict.Run.Online.execution
#print axioms V2.Sound.RO.Exchange.Strict.Run.Online.execution
#check @V2.Sound.RO.Exchange.Strict.Run.Online.checked
#print axioms V2.Sound.RO.Exchange.Strict.Run.Online.checked
#check @V2.Sound.RO.Exchange.Strict.Run.Online.accepted
#print axioms V2.Sound.RO.Exchange.Strict.Run.Online.accepted
#check @V2.Sound.RO.Exchange.Strict.Run.Online.wireFailure
#print axioms V2.Sound.RO.Exchange.Strict.Run.Online.wireFailure
#check @V2.Sound.RO.Exchange.Strict.Run.Online.byteOracle
#print axioms V2.Sound.RO.Exchange.Strict.Run.Online.byteOracle

-- Shared.lean
#check @V2.ZK.Hybrid.Lazy.Secret.resume
#print axioms V2.ZK.Hybrid.Lazy.Secret.resume
#check @V2.ZK.Hybrid.Lazy.Secret.real
#print axioms V2.ZK.Hybrid.Lazy.Secret.real
#check @V2.ZK.Hybrid.Lazy.Secret.changeOne
#print axioms V2.ZK.Hybrid.Lazy.Secret.changeOne
#check @V2.ZK.Hybrid.Lazy.Secret.cost_mono
#print axioms V2.ZK.Hybrid.Lazy.Secret.cost_mono
#check @V2.ZK.Hybrid.Lazy.Secret.erase
#print axioms V2.ZK.Hybrid.Lazy.Secret.erase
#check @V2.ZK.Hybrid.Lazy.Secret.many
#print axioms V2.ZK.Hybrid.Lazy.Secret.many

-- Split.lean
#check @V2.ZK.Hybrid.Lazy.Observer.sanitise
#print axioms V2.ZK.Hybrid.Lazy.Observer.sanitise
#check @V2.ZK.Hybrid.Lazy.Observer.unchanged
#print axioms V2.ZK.Hybrid.Lazy.Observer.unchanged
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.exposedOnly
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.exposedOnly
#check @V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.batch
#print axioms V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule.batch

-- Tests.lean
#check @V2.ZK.Honest.Trial.test
#print axioms V2.ZK.Honest.Trial.test
#check @V2.ZK.Honest.Trial.passes
#print axioms V2.ZK.Honest.Trial.passes
#check @V2.ZK.Honest.Trial.twoTests
#print axioms V2.ZK.Honest.Trial.twoTests
#check @V2.ZK.Honest.Trial.fromTests
#print axioms V2.ZK.Honest.Trial.fromTests

-- Trace.lean
#check @V2.ZK.Concrete.Fibre.Base.degreeAt
#print axioms V2.ZK.Concrete.Fibre.Base.degreeAt
#check @V2.ZK.Concrete.Fibre.Base.traceCost
#print axioms V2.ZK.Concrete.Fibre.Base.traceCost
#check @V2.ZK.Concrete.Fibre.Base.clearedForm
#print axioms V2.ZK.Concrete.Fibre.Base.clearedForm
#check @V2.ZK.Concrete.Fibre.Base.matrixForm
#print axioms V2.ZK.Concrete.Fibre.Base.matrixForm
#check @V2.ZK.Concrete.Fibre.Base.passesTrace
#print axioms V2.ZK.Concrete.Fibre.Base.passesTrace
#check @V2.ZK.Concrete.Fibre.Base.tracePolynomial
#print axioms V2.ZK.Concrete.Fibre.Base.tracePolynomial
#check @V2.ZK.Concrete.Fibre.Base.fromThree
#print axioms V2.ZK.Concrete.Fibre.Base.fromThree

-- Transform.lean
#check @V2.ZK.Concrete.Fibre.Base.cleared
#print axioms V2.ZK.Concrete.Fibre.Base.cleared
#check @V2.ZK.Concrete.Fibre.Base.matrix
#print axioms V2.ZK.Concrete.Fibre.Base.matrix
#check @V2.ZK.Concrete.Fibre.Base.pos
#print axioms V2.ZK.Concrete.Fibre.Base.pos
#check @V2.ZK.Concrete.Fibre.Base.transform
#print axioms V2.ZK.Concrete.Fibre.Base.transform
#check @V2.ZK.Concrete.Fibre.Base.recover
#print axioms V2.ZK.Concrete.Fibre.Base.recover
#check @V2.ZK.Concrete.Fibre.Base.expansion
#print axioms V2.ZK.Concrete.Fibre.Base.expansion
#check @V2.ZK.Concrete.Fibre.Base.identity
#print axioms V2.ZK.Concrete.Fibre.Base.identity
#check @V2.ZK.Concrete.Fibre.Base.traceMinor
#print axioms V2.ZK.Concrete.Fibre.Base.traceMinor
#check @V2.ZK.Concrete.Fibre.Base.agrees
#print axioms V2.ZK.Concrete.Fibre.Base.agrees

-- Weights.lean
#check @V2.ZK.Concrete.Fibre.Inputs
#print axioms V2.ZK.Concrete.Fibre.Inputs
#check @V2.ZK.Concrete.Fibre.good
#print axioms V2.ZK.Concrete.Fibre.good
#check @V2.ZK.Concrete.Fibre.draw
#print axioms V2.ZK.Concrete.Fibre.draw
#check @V2.ZK.Concrete.Fibre.artificial
#print axioms V2.ZK.Concrete.Fibre.artificial
#check @V2.ZK.Concrete.Fibre.point
#print axioms V2.ZK.Concrete.Fibre.point
#check @V2.ZK.Concrete.Fibre.Form
#print axioms V2.ZK.Concrete.Fibre.Form
#check @V2.ZK.Concrete.Fibre.Form.const
#print axioms V2.ZK.Concrete.Fibre.Form.const
#check @V2.ZK.Concrete.Fibre.Form.mono
#print axioms V2.ZK.Concrete.Fibre.Form.mono
#check @V2.ZK.Concrete.Fibre.Form.add
#print axioms V2.ZK.Concrete.Fibre.Form.add
#check @V2.ZK.Concrete.Fibre.Form.sub
#print axioms V2.ZK.Concrete.Fibre.Form.sub
#check @V2.ZK.Concrete.Fibre.Form.mul
#print axioms V2.ZK.Concrete.Fibre.Form.mul
#check @V2.ZK.Concrete.Fibre.Form.pow
#print axioms V2.ZK.Concrete.Fibre.Form.pow
#check @V2.ZK.Concrete.Fibre.Form.sum
#print axioms V2.ZK.Concrete.Fibre.Form.sum
#check @V2.ZK.Concrete.Fibre.Form.prod
#print axioms V2.ZK.Concrete.Fibre.Form.prod
#check @V2.ZK.Concrete.Fibre.coordinate
#print axioms V2.ZK.Concrete.Fibre.coordinate
#check @V2.ZK.Concrete.Fibre.circleForm
#print axioms V2.ZK.Concrete.Fibre.circleForm
#check @V2.ZK.Concrete.Fibre.nodeFixed
#print axioms V2.ZK.Concrete.Fibre.nodeFixed
#check @V2.ZK.Concrete.Fibre.shiftDegree
#print axioms V2.ZK.Concrete.Fibre.shiftDegree
#check @V2.ZK.Concrete.Fibre.smallWeights
#print axioms V2.ZK.Concrete.Fibre.smallWeights

-- Wire.lean
#check @V2.Sound.RO.Exchange.Strict.Run.inRounds
#print axioms V2.Sound.RO.Exchange.Strict.Run.inRounds
#check @V2.Sound.RO.Exchange.Strict.Run.orderSpec
#print axioms V2.Sound.RO.Exchange.Strict.Run.orderSpec
#check @V2.Sound.RO.Exchange.Strict.Run.rowIndex
#print axioms V2.Sound.RO.Exchange.Strict.Run.rowIndex
#check @V2.Sound.RO.Exchange.Strict.Run.loc
#print axioms V2.Sound.RO.Exchange.Strict.Run.loc
#check @V2.Sound.RO.Exchange.Strict.Run.foldedLoc
#print axioms V2.Sound.RO.Exchange.Strict.Run.foldedLoc
#check @V2.Sound.RO.Exchange.Strict.Run.Nodes
#print axioms V2.Sound.RO.Exchange.Strict.Run.Nodes
#check @V2.Sound.RO.Exchange.Strict.Run.Paths
#print axioms V2.Sound.RO.Exchange.Strict.Run.Paths
#check @V2.Sound.RO.Exchange.Strict.Run.openings
#print axioms V2.Sound.RO.Exchange.Strict.Run.openings
#check @V2.Sound.RO.Exchange.Strict.Run.accepts
#print axioms V2.Sound.RO.Exchange.Strict.Run.accepts
#check @V2.Sound.RO.Exchange.Strict.Run.wireFailure
#print axioms V2.Sound.RO.Exchange.Strict.Run.wireFailure
#check @V2.Sound.RO.Exchange.Strict.Run.byteOracle
#print axioms V2.Sound.RO.Exchange.Strict.Run.byteOracle
