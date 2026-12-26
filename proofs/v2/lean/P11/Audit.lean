import P11.Online
import P11.Publication
import P11.Minors

set_option format.width 112
set_option pp.fullNames true
set_option pp.proofs false

-- Cache.lean
#check @V2.ZK.Campaign.Seeded.Online.CacheAt
#print axioms V2.ZK.Campaign.Seeded.Online.CacheAt
#check @V2.ZK.Campaign.Seeded.Online.Game
#print axioms V2.ZK.Campaign.Seeded.Online.Game
#check @V2.ZK.Campaign.Seeded.Online.Kept
#print axioms V2.ZK.Campaign.Seeded.Online.Kept
#check @V2.ZK.Campaign.Seeded.Online.Retains
#print axioms V2.ZK.Campaign.Seeded.Online.Retains
#check @V2.ZK.Campaign.Seeded.Online.add
#print axioms V2.ZK.Campaign.Seeded.Online.add
#check @V2.ZK.Campaign.Seeded.Online.laterRead
#print axioms V2.ZK.Campaign.Seeded.Online.laterRead
#check @V2.ZK.Campaign.Seeded.Online.still
#print axioms V2.ZK.Campaign.Seeded.Online.still
#check @V2.ZK.Campaign.Seeded.Online.laterPayment
#print axioms V2.ZK.Campaign.Seeded.Online.laterPayment
#check @V2.ZK.Campaign.Seeded.Online.askKey
#print axioms V2.ZK.Campaign.Seeded.Online.askKey
#check @V2.ZK.Campaign.Seeded.Online.drive
#print axioms V2.ZK.Campaign.Seeded.Online.drive
#check @V2.ZK.Campaign.Seeded.Online.fill
#print axioms V2.ZK.Campaign.Seeded.Online.fill
#check @V2.ZK.Campaign.Seeded.Online.retainStep
#print axioms V2.ZK.Campaign.Seeded.Online.retainStep
#check @V2.ZK.Campaign.Seeded.Online.recorded
#print axioms V2.ZK.Campaign.Seeded.Online.recorded

-- Campaign.lean
#check @V2.ZK.Campaign.Seeded.Strict.simulatedCall
#print axioms V2.ZK.Campaign.Seeded.Strict.simulatedCall
#check @V2.ZK.Campaign.Seeded.Strict.law
#print axioms V2.ZK.Campaign.Seeded.Strict.law
#check @V2.ZK.Campaign.Seeded.Strict.Play
#print axioms V2.ZK.Campaign.Seeded.Strict.Play
#check @V2.ZK.Campaign.Seeded.Strict.payment
#print axioms V2.ZK.Campaign.Seeded.Strict.payment
#check @V2.ZK.Campaign.Seeded.Strict.campaign
#print axioms V2.ZK.Campaign.Seeded.Strict.campaign
#check @V2.ZK.Campaign.Seeded.Strict.issue
#print axioms V2.ZK.Campaign.Seeded.Strict.issue
#check @V2.ZK.Campaign.Seeded.Strict.compile
#print axioms V2.ZK.Campaign.Seeded.Strict.compile
#check @V2.ZK.Campaign.Seeded.Strict.many
#print axioms V2.ZK.Campaign.Seeded.Strict.many

-- Certificate.lean
#check @V2.ZK.Packed.every
#print axioms V2.ZK.Packed.every
#check @V2.ZK.Packed.each
#print axioms V2.ZK.Packed.each
#check @V2.ZK.Packed.Table
#print axioms V2.ZK.Packed.Table
#check @V2.ZK.Packed.row
#print axioms V2.ZK.Packed.row
#check @V2.ZK.Packed.valid
#print axioms V2.ZK.Packed.valid
#check @V2.ZK.Packed.matrix
#print axioms V2.ZK.Packed.matrix
#check @V2.ZK.Packed.certified
#print axioms V2.ZK.Packed.certified

-- Chunk.lean
#check @V2.ZK.Packed.band
#print axioms V2.ZK.Packed.band
#check @V2.ZK.Packed.plus
#print axioms V2.ZK.Packed.plus
#check @V2.ZK.Packed.endBand
#print axioms V2.ZK.Packed.endBand

-- D.lean
#check @V2.ZK.Packed.D.rows
#print axioms V2.ZK.Packed.D.rows
#check @V2.ZK.Packed.D.columns
#print axioms V2.ZK.Packed.D.columns
#check @V2.ZK.Packed.D.lhs
#print axioms V2.ZK.Packed.D.lhs
#check @V2.ZK.Packed.D.rhs
#print axioms V2.ZK.Packed.D.rhs
#check @V2.ZK.Packed.D.slice0
#print axioms V2.ZK.Packed.D.slice0
#check @V2.ZK.Packed.D.slice8
#print axioms V2.ZK.Packed.D.slice8
#check @V2.ZK.Packed.D.first16
#print axioms V2.ZK.Packed.D.first16
#check @V2.ZK.Packed.D.slice16
#print axioms V2.ZK.Packed.D.slice16
#check @V2.ZK.Packed.D.first24
#print axioms V2.ZK.Packed.D.first24
#check @V2.ZK.Packed.D.slice24
#print axioms V2.ZK.Packed.D.slice24
#check @V2.ZK.Packed.D.first32
#print axioms V2.ZK.Packed.D.first32
#check @V2.ZK.Packed.D.slice32
#print axioms V2.ZK.Packed.D.slice32
#check @V2.ZK.Packed.D.first40
#print axioms V2.ZK.Packed.D.first40
#check @V2.ZK.Packed.D.slice40
#print axioms V2.ZK.Packed.D.slice40
#check @V2.ZK.Packed.D.first48
#print axioms V2.ZK.Packed.D.first48
#check @V2.ZK.Packed.D.slice48
#print axioms V2.ZK.Packed.D.slice48
#check @V2.ZK.Packed.D.first56
#print axioms V2.ZK.Packed.D.first56
#check @V2.ZK.Packed.D.slice56
#print axioms V2.ZK.Packed.D.slice56
#check @V2.ZK.Packed.D.first64
#print axioms V2.ZK.Packed.D.first64
#check @V2.ZK.Packed.D.slice64
#print axioms V2.ZK.Packed.D.slice64
#check @V2.ZK.Packed.D.first72
#print axioms V2.ZK.Packed.D.first72
#check @V2.ZK.Packed.D.slice72
#print axioms V2.ZK.Packed.D.slice72
#check @V2.ZK.Packed.D.first80
#print axioms V2.ZK.Packed.D.first80
#check @V2.ZK.Packed.D.slice80
#print axioms V2.ZK.Packed.D.slice80
#check @V2.ZK.Packed.D.first88
#print axioms V2.ZK.Packed.D.first88
#check @V2.ZK.Packed.D.slice88
#print axioms V2.ZK.Packed.D.slice88
#check @V2.ZK.Packed.D.first96
#print axioms V2.ZK.Packed.D.first96
#check @V2.ZK.Packed.D.slice96
#print axioms V2.ZK.Packed.D.slice96
#check @V2.ZK.Packed.D.first104
#print axioms V2.ZK.Packed.D.first104
#check @V2.ZK.Packed.D.slice104
#print axioms V2.ZK.Packed.D.slice104
#check @V2.ZK.Packed.D.first112
#print axioms V2.ZK.Packed.D.first112
#check @V2.ZK.Packed.D.slice112
#print axioms V2.ZK.Packed.D.slice112
#check @V2.ZK.Packed.D.first120
#print axioms V2.ZK.Packed.D.first120
#check @V2.ZK.Packed.D.slice120
#print axioms V2.ZK.Packed.D.slice120
#check @V2.ZK.Packed.D.first128
#print axioms V2.ZK.Packed.D.first128
#check @V2.ZK.Packed.D.slice128
#print axioms V2.ZK.Packed.D.slice128
#check @V2.ZK.Packed.D.first136
#print axioms V2.ZK.Packed.D.first136
#check @V2.ZK.Packed.D.slice136
#print axioms V2.ZK.Packed.D.slice136
#check @V2.ZK.Packed.D.first144
#print axioms V2.ZK.Packed.D.first144
#check @V2.ZK.Packed.D.slice144
#print axioms V2.ZK.Packed.D.slice144
#check @V2.ZK.Packed.D.first152
#print axioms V2.ZK.Packed.D.first152
#check @V2.ZK.Packed.D.slice152
#print axioms V2.ZK.Packed.D.slice152
#check @V2.ZK.Packed.D.first160
#print axioms V2.ZK.Packed.D.first160
#check @V2.ZK.Packed.D.slice160
#print axioms V2.ZK.Packed.D.slice160
#check @V2.ZK.Packed.D.first168
#print axioms V2.ZK.Packed.D.first168
#check @V2.ZK.Packed.D.slice168
#print axioms V2.ZK.Packed.D.slice168
#check @V2.ZK.Packed.D.first176
#print axioms V2.ZK.Packed.D.first176
#check @V2.ZK.Packed.D.slice176
#print axioms V2.ZK.Packed.D.slice176
#check @V2.ZK.Packed.D.first184
#print axioms V2.ZK.Packed.D.first184
#check @V2.ZK.Packed.D.slice184
#print axioms V2.ZK.Packed.D.slice184
#check @V2.ZK.Packed.D.first192
#print axioms V2.ZK.Packed.D.first192
#check @V2.ZK.Packed.D.slice192
#print axioms V2.ZK.Packed.D.slice192
#check @V2.ZK.Packed.D.first200
#print axioms V2.ZK.Packed.D.first200
#check @V2.ZK.Packed.D.slice200
#print axioms V2.ZK.Packed.D.slice200
#check @V2.ZK.Packed.D.first208
#print axioms V2.ZK.Packed.D.first208
#check @V2.ZK.Packed.D.slice208
#print axioms V2.ZK.Packed.D.slice208
#check @V2.ZK.Packed.D.first216
#print axioms V2.ZK.Packed.D.first216
#check @V2.ZK.Packed.D.slice216
#print axioms V2.ZK.Packed.D.slice216
#check @V2.ZK.Packed.D.first224
#print axioms V2.ZK.Packed.D.first224
#check @V2.ZK.Packed.D.slice224
#print axioms V2.ZK.Packed.D.slice224
#check @V2.ZK.Packed.D.first232
#print axioms V2.ZK.Packed.D.first232
#check @V2.ZK.Packed.D.slice232
#print axioms V2.ZK.Packed.D.slice232
#check @V2.ZK.Packed.D.first240
#print axioms V2.ZK.Packed.D.first240
#check @V2.ZK.Packed.D.slice240
#print axioms V2.ZK.Packed.D.slice240
#check @V2.ZK.Packed.D.first248
#print axioms V2.ZK.Packed.D.first248
#check @V2.ZK.Packed.D.slice248
#print axioms V2.ZK.Packed.D.slice248
#check @V2.ZK.Packed.D.first256
#print axioms V2.ZK.Packed.D.first256
#check @V2.ZK.Packed.D.slice256
#print axioms V2.ZK.Packed.D.slice256
#check @V2.ZK.Packed.D.first264
#print axioms V2.ZK.Packed.D.first264
#check @V2.ZK.Packed.D.slice264
#print axioms V2.ZK.Packed.D.slice264
#check @V2.ZK.Packed.D.first272
#print axioms V2.ZK.Packed.D.first272
#check @V2.ZK.Packed.D.slice272
#print axioms V2.ZK.Packed.D.slice272
#check @V2.ZK.Packed.D.first280
#print axioms V2.ZK.Packed.D.first280
#check @V2.ZK.Packed.D.slice280
#print axioms V2.ZK.Packed.D.slice280
#check @V2.ZK.Packed.D.first288
#print axioms V2.ZK.Packed.D.first288
#check @V2.ZK.Packed.D.slice288
#print axioms V2.ZK.Packed.D.slice288
#check @V2.ZK.Packed.D.first296
#print axioms V2.ZK.Packed.D.first296
#check @V2.ZK.Packed.D.slice296
#print axioms V2.ZK.Packed.D.slice296
#check @V2.ZK.Packed.D.first304
#print axioms V2.ZK.Packed.D.first304
#check @V2.ZK.Packed.D.slice304
#print axioms V2.ZK.Packed.D.slice304
#check @V2.ZK.Packed.D.first312
#print axioms V2.ZK.Packed.D.first312
#check @V2.ZK.Packed.D.slice312
#print axioms V2.ZK.Packed.D.slice312
#check @V2.ZK.Packed.D.first319
#print axioms V2.ZK.Packed.D.first319
#check @V2.ZK.Packed.D.nonzero
#print axioms V2.ZK.Packed.D.nonzero

-- Digit.lean
#check @V2.ZK.Packed.B
#print axioms V2.ZK.Packed.B
#check @V2.ZK.Packed.L
#print axioms V2.ZK.Packed.L
#check @V2.ZK.Packed.digit
#print axioms V2.ZK.Packed.digit
#check @V2.ZK.Packed.small
#print axioms V2.ZK.Packed.small
#check @V2.ZK.Packed.size
#print axioms V2.ZK.Packed.size
#check @V2.ZK.Packed.expand
#print axioms V2.ZK.Packed.expand
#check @V2.ZK.Packed.lowDigits
#print axioms V2.ZK.Packed.lowDigits
#check @V2.ZK.Packed.cell
#print axioms V2.ZK.Packed.cell
#check @V2.ZK.Packed.central
#print axioms V2.ZK.Packed.central

-- Dimension.lean
#check @V2.ZK.Concrete.DOnly.assemble
#print axioms V2.ZK.Concrete.DOnly.assemble
#check @V2.ZK.Concrete.DOnly.inject
#print axioms V2.ZK.Concrete.DOnly.inject
#check @V2.ZK.Concrete.DOnly.assembled
#print axioms V2.ZK.Concrete.DOnly.assembled
#check @V2.ZK.Concrete.DOnly.space
#print axioms V2.ZK.Concrete.DOnly.space
#check @V2.ZK.Concrete.DOnly.inside
#print axioms V2.ZK.Concrete.DOnly.inside
#check @V2.ZK.Concrete.DOnly.coeff
#print axioms V2.ZK.Concrete.DOnly.coeff
#check @V2.ZK.Concrete.DOnly.real
#print axioms V2.ZK.Concrete.DOnly.real
#check @V2.ZK.Concrete.DOnly.upper
#print axioms V2.ZK.Concrete.DOnly.upper

-- Draw.lean
#check @V2.ZK.Campaign.Seeded.Online.usable
#print axioms V2.ZK.Campaign.Seeded.Online.usable
#check @V2.ZK.Campaign.Seeded.Online.supply
#print axioms V2.ZK.Campaign.Seeded.Online.supply
#check @V2.ZK.Campaign.Seeded.Online.material
#print axioms V2.ZK.Campaign.Seeded.Online.material
#check @V2.ZK.Campaign.Seeded.Online.sanitised
#print axioms V2.ZK.Campaign.Seeded.Online.sanitised
#check @V2.ZK.Campaign.Seeded.Online.privateCoins
#print axioms V2.ZK.Campaign.Seeded.Online.privateCoins
#check @V2.ZK.Campaign.Seeded.Online.draw
#print axioms V2.ZK.Campaign.Seeded.Online.draw
#check @V2.ZK.Campaign.Seeded.Online.unused
#print axioms V2.ZK.Campaign.Seeded.Online.unused
#check @V2.ZK.Campaign.Seeded.Online.freshCoins
#print axioms V2.ZK.Campaign.Seeded.Online.freshCoins
#check @V2.ZK.Campaign.Seeded.Online.drawLaw
#print axioms V2.ZK.Campaign.Seeded.Online.drawLaw

-- Guard.lean
#check @V2.ZK.StrictRank.basis
#print axioms V2.ZK.StrictRank.basis
#check @V2.ZK.StrictRank.determinantTest
#print axioms V2.ZK.StrictRank.determinantTest
#check @V2.ZK.StrictRank.check
#print axioms V2.ZK.StrictRank.check
#check @V2.ZK.StrictRank.publishes
#print axioms V2.ZK.StrictRank.publishes

-- Helper.lean
#check @V2.ZK.Packed.Helper.rows
#print axioms V2.ZK.Packed.Helper.rows
#check @V2.ZK.Packed.Helper.columns
#print axioms V2.ZK.Packed.Helper.columns
#check @V2.ZK.Packed.Helper.lhs
#print axioms V2.ZK.Packed.Helper.lhs
#check @V2.ZK.Packed.Helper.rhs
#print axioms V2.ZK.Packed.Helper.rhs
#check @V2.ZK.Packed.Helper.slice0
#print axioms V2.ZK.Packed.Helper.slice0
#check @V2.ZK.Packed.Helper.slice8
#print axioms V2.ZK.Packed.Helper.slice8
#check @V2.ZK.Packed.Helper.first16
#print axioms V2.ZK.Packed.Helper.first16
#check @V2.ZK.Packed.Helper.slice16
#print axioms V2.ZK.Packed.Helper.slice16
#check @V2.ZK.Packed.Helper.first24
#print axioms V2.ZK.Packed.Helper.first24
#check @V2.ZK.Packed.Helper.slice24
#print axioms V2.ZK.Packed.Helper.slice24
#check @V2.ZK.Packed.Helper.first32
#print axioms V2.ZK.Packed.Helper.first32
#check @V2.ZK.Packed.Helper.slice32
#print axioms V2.ZK.Packed.Helper.slice32
#check @V2.ZK.Packed.Helper.first40
#print axioms V2.ZK.Packed.Helper.first40
#check @V2.ZK.Packed.Helper.slice40
#print axioms V2.ZK.Packed.Helper.slice40
#check @V2.ZK.Packed.Helper.first48
#print axioms V2.ZK.Packed.Helper.first48
#check @V2.ZK.Packed.Helper.slice48
#print axioms V2.ZK.Packed.Helper.slice48
#check @V2.ZK.Packed.Helper.first56
#print axioms V2.ZK.Packed.Helper.first56
#check @V2.ZK.Packed.Helper.slice56
#print axioms V2.ZK.Packed.Helper.slice56
#check @V2.ZK.Packed.Helper.first64
#print axioms V2.ZK.Packed.Helper.first64
#check @V2.ZK.Packed.Helper.slice64
#print axioms V2.ZK.Packed.Helper.slice64
#check @V2.ZK.Packed.Helper.first72
#print axioms V2.ZK.Packed.Helper.first72
#check @V2.ZK.Packed.Helper.slice72
#print axioms V2.ZK.Packed.Helper.slice72
#check @V2.ZK.Packed.Helper.first80
#print axioms V2.ZK.Packed.Helper.first80
#check @V2.ZK.Packed.Helper.slice80
#print axioms V2.ZK.Packed.Helper.slice80
#check @V2.ZK.Packed.Helper.first88
#print axioms V2.ZK.Packed.Helper.first88
#check @V2.ZK.Packed.Helper.slice88
#print axioms V2.ZK.Packed.Helper.slice88
#check @V2.ZK.Packed.Helper.first96
#print axioms V2.ZK.Packed.Helper.first96
#check @V2.ZK.Packed.Helper.slice96
#print axioms V2.ZK.Packed.Helper.slice96
#check @V2.ZK.Packed.Helper.first104
#print axioms V2.ZK.Packed.Helper.first104
#check @V2.ZK.Packed.Helper.slice104
#print axioms V2.ZK.Packed.Helper.slice104
#check @V2.ZK.Packed.Helper.first112
#print axioms V2.ZK.Packed.Helper.first112
#check @V2.ZK.Packed.Helper.slice112
#print axioms V2.ZK.Packed.Helper.slice112
#check @V2.ZK.Packed.Helper.first120
#print axioms V2.ZK.Packed.Helper.first120
#check @V2.ZK.Packed.Helper.slice120
#print axioms V2.ZK.Packed.Helper.slice120
#check @V2.ZK.Packed.Helper.first128
#print axioms V2.ZK.Packed.Helper.first128
#check @V2.ZK.Packed.Helper.slice128
#print axioms V2.ZK.Packed.Helper.slice128
#check @V2.ZK.Packed.Helper.first136
#print axioms V2.ZK.Packed.Helper.first136
#check @V2.ZK.Packed.Helper.slice136
#print axioms V2.ZK.Packed.Helper.slice136
#check @V2.ZK.Packed.Helper.first144
#print axioms V2.ZK.Packed.Helper.first144
#check @V2.ZK.Packed.Helper.slice144
#print axioms V2.ZK.Packed.Helper.slice144
#check @V2.ZK.Packed.Helper.first152
#print axioms V2.ZK.Packed.Helper.first152
#check @V2.ZK.Packed.Helper.slice152
#print axioms V2.ZK.Packed.Helper.slice152
#check @V2.ZK.Packed.Helper.first160
#print axioms V2.ZK.Packed.Helper.first160
#check @V2.ZK.Packed.Helper.slice160
#print axioms V2.ZK.Packed.Helper.slice160
#check @V2.ZK.Packed.Helper.first168
#print axioms V2.ZK.Packed.Helper.first168
#check @V2.ZK.Packed.Helper.slice168
#print axioms V2.ZK.Packed.Helper.slice168
#check @V2.ZK.Packed.Helper.first176
#print axioms V2.ZK.Packed.Helper.first176
#check @V2.ZK.Packed.Helper.slice176
#print axioms V2.ZK.Packed.Helper.slice176
#check @V2.ZK.Packed.Helper.first184
#print axioms V2.ZK.Packed.Helper.first184
#check @V2.ZK.Packed.Helper.slice184
#print axioms V2.ZK.Packed.Helper.slice184
#check @V2.ZK.Packed.Helper.first192
#print axioms V2.ZK.Packed.Helper.first192
#check @V2.ZK.Packed.Helper.slice192
#print axioms V2.ZK.Packed.Helper.slice192
#check @V2.ZK.Packed.Helper.first200
#print axioms V2.ZK.Packed.Helper.first200
#check @V2.ZK.Packed.Helper.slice200
#print axioms V2.ZK.Packed.Helper.slice200
#check @V2.ZK.Packed.Helper.first208
#print axioms V2.ZK.Packed.Helper.first208
#check @V2.ZK.Packed.Helper.slice208
#print axioms V2.ZK.Packed.Helper.slice208
#check @V2.ZK.Packed.Helper.first209
#print axioms V2.ZK.Packed.Helper.first209
#check @V2.ZK.Packed.Helper.nonzero
#print axioms V2.ZK.Packed.Helper.nonzero

-- Imaginary.lean
#check @V2.ZK.Concrete.DOnly.pairEquiv
#print axioms V2.ZK.Concrete.DOnly.pairEquiv
#check @V2.ZK.Concrete.DOnly.im
#print axioms V2.ZK.Concrete.DOnly.im
#check @V2.ZK.Concrete.DOnly.imPair
#print axioms V2.ZK.Concrete.DOnly.imPair
#check @V2.ZK.Concrete.DOnly.imZero
#print axioms V2.ZK.Concrete.DOnly.imZero
#check @V2.ZK.Concrete.DOnly.front
#print axioms V2.ZK.Concrete.DOnly.front
#check @V2.ZK.Concrete.DOnly.tail
#print axioms V2.ZK.Concrete.DOnly.tail
#check @V2.ZK.Concrete.DOnly.ambient
#print axioms V2.ZK.Concrete.DOnly.ambient
#check @V2.ZK.Concrete.DOnly.observe
#print axioms V2.ZK.Concrete.DOnly.observe
#check @V2.ZK.Concrete.DOnly.recoverFront
#print axioms V2.ZK.Concrete.DOnly.recoverFront
#check @V2.ZK.Concrete.DOnly.wAll
#print axioms V2.ZK.Concrete.DOnly.wAll
#check @V2.ZK.Concrete.DOnly.frontOnto
#print axioms V2.ZK.Concrete.DOnly.frontOnto
#check @V2.ZK.Concrete.DOnly.surj
#print axioms V2.ZK.Concrete.DOnly.surj

-- Leaves.lean
#check @V2.ZK.Campaign.Seeded.Online.Column
#print axioms V2.ZK.Campaign.Seeded.Online.Column
#check @V2.ZK.Campaign.Seeded.Online.Folded
#print axioms V2.ZK.Campaign.Seeded.Online.Folded
#check @V2.ZK.Campaign.Seeded.Online.channel
#print axioms V2.ZK.Campaign.Seeded.Online.channel
#check @V2.ZK.Campaign.Seeded.Online.valueAt
#print axioms V2.ZK.Campaign.Seeded.Online.valueAt
#check @V2.ZK.Campaign.Seeded.Online.foldedAt
#print axioms V2.ZK.Campaign.Seeded.Online.foldedAt
#check @V2.ZK.Campaign.Seeded.Online.octet
#print axioms V2.ZK.Campaign.Seeded.Online.octet
#check @V2.ZK.Campaign.Seeded.Online.Prefix
#print axioms V2.ZK.Campaign.Seeded.Online.Prefix
#check @V2.ZK.Campaign.Seeded.Online.Arithmetic
#print axioms V2.ZK.Campaign.Seeded.Online.Arithmetic
#check @V2.ZK.Campaign.Seeded.Online.leafBytes
#print axioms V2.ZK.Campaign.Seeded.Online.leafBytes
#check @V2.ZK.Campaign.Seeded.Online.inactive
#print axioms V2.ZK.Campaign.Seeded.Online.inactive

-- Mask.lean
#check @V2.ZK.Packed.Mask.rows
#print axioms V2.ZK.Packed.Mask.rows
#check @V2.ZK.Packed.Mask.columns
#print axioms V2.ZK.Packed.Mask.columns
#check @V2.ZK.Packed.Mask.lhs
#print axioms V2.ZK.Packed.Mask.lhs
#check @V2.ZK.Packed.Mask.rhs
#print axioms V2.ZK.Packed.Mask.rhs
#check @V2.ZK.Packed.Mask.nonzero
#print axioms V2.ZK.Packed.Mask.nonzero

-- Minors.lean
#check @V2.ZK.Packed.select
#print axioms V2.ZK.Packed.select
#check @V2.ZK.Packed.dTest
#print axioms V2.ZK.Packed.dTest
#check @V2.ZK.Packed.vector
#print axioms V2.ZK.Packed.vector
#check @V2.ZK.Packed.lift
#print axioms V2.ZK.Packed.lift
#check @V2.ZK.Packed.dMinor
#print axioms V2.ZK.Packed.dMinor
#check @V2.ZK.Packed.three
#print axioms V2.ZK.Packed.three

-- Numerics.lean
#check @V2.ZK.Campaign.Seeded.Strict.loss
#print axioms V2.ZK.Campaign.Seeded.Strict.loss
#check @V2.ZK.Campaign.Seeded.Strict.limit
#print axioms V2.ZK.Campaign.Seeded.Strict.limit
#check @V2.ZK.Campaign.Seeded.Strict.total
#print axioms V2.ZK.Campaign.Seeded.Strict.total
#check @V2.ZK.Campaign.Seeded.Strict.floorValue
#print axioms V2.ZK.Campaign.Seeded.Strict.floorValue
#check @V2.ZK.Campaign.Seeded.Strict.monotone
#print axioms V2.ZK.Campaign.Seeded.Strict.monotone
#check @V2.ZK.Campaign.Seeded.Strict.evaluation
#print axioms V2.ZK.Campaign.Seeded.Strict.evaluation
#check @V2.ZK.Campaign.Seeded.Strict.boundary
#print axioms V2.ZK.Campaign.Seeded.Strict.boundary
#check @V2.ZK.Campaign.Seeded.Strict.largest
#print axioms V2.ZK.Campaign.Seeded.Strict.largest
#check @V2.ZK.Campaign.Seeded.Strict.owner
#print axioms V2.ZK.Campaign.Seeded.Strict.owner
#check @V2.ZK.Campaign.Seeded.Strict.reduction
#print axioms V2.ZK.Campaign.Seeded.Strict.reduction

-- Observation.lean
#check @V2.ZK.Hybrid.Lazy.Checked.observe
#print axioms V2.ZK.Hybrid.Lazy.Checked.observe
#check @V2.ZK.Hybrid.Lazy.Checked.observation
#print axioms V2.ZK.Hybrid.Lazy.Checked.observation
#check @V2.ZK.Hybrid.Lazy.Checked.unchanged
#print axioms V2.ZK.Hybrid.Lazy.Checked.unchanged

-- Online.lean
#check @V2.ZK.Campaign.Seeded.Online.Calls
#print axioms V2.ZK.Campaign.Seeded.Online.Calls
#check @V2.ZK.Campaign.Seeded.Online.charge
#print axioms V2.ZK.Campaign.Seeded.Online.charge
#check @V2.ZK.Campaign.Seeded.Online.single
#print axioms V2.ZK.Campaign.Seeded.Online.single
#check @V2.ZK.Campaign.Seeded.Online.compile
#print axioms V2.ZK.Campaign.Seeded.Online.compile
#check @V2.ZK.Campaign.Seeded.Online.actual
#print axioms V2.ZK.Campaign.Seeded.Online.actual
#check @V2.ZK.Campaign.Seeded.Online.fresh
#print axioms V2.ZK.Campaign.Seeded.Online.fresh
#check @V2.ZK.Campaign.Seeded.Online.many
#print axioms V2.ZK.Campaign.Seeded.Online.many
#check @V2.ZK.Campaign.Seeded.Online.compose
#print axioms V2.ZK.Campaign.Seeded.Online.compose
#check @V2.ZK.Campaign.Seeded.Online.owner
#print axioms V2.ZK.Campaign.Seeded.Online.owner

-- Paths.lean
#check @V2.ZK.Campaign.Seeded.Online.location
#print axioms V2.ZK.Campaign.Seeded.Online.location
#check @V2.ZK.Campaign.Seeded.Online.disclose
#print axioms V2.ZK.Campaign.Seeded.Online.disclose
#check @V2.ZK.Campaign.Seeded.Online.release
#print axioms V2.ZK.Campaign.Seeded.Online.release
#check @V2.ZK.Campaign.Seeded.Online.Outcome
#print axioms V2.ZK.Campaign.Seeded.Online.Outcome
#check @V2.ZK.Campaign.Seeded.Online.conclude
#print axioms V2.ZK.Campaign.Seeded.Online.conclude
#check @V2.ZK.Campaign.Seeded.Online.finish
#print axioms V2.ZK.Campaign.Seeded.Online.finish
#check @V2.ZK.Campaign.Seeded.Online.Consistent
#print axioms V2.ZK.Campaign.Seeded.Online.Consistent
#check @V2.ZK.Campaign.Seeded.Online.published
#print axioms V2.ZK.Campaign.Seeded.Online.published
#check @V2.ZK.Campaign.Seeded.Online.issue
#print axioms V2.ZK.Campaign.Seeded.Online.issue
#check @V2.ZK.Campaign.Seeded.Online.retained
#print axioms V2.ZK.Campaign.Seeded.Online.retained

-- Payment.lean
#check @V2.ZK.StrictRank.noPadding
#print axioms V2.ZK.StrictRank.noPadding
#check @V2.ZK.StrictRank.fullResponse
#print axioms V2.ZK.StrictRank.fullResponse
#check @V2.ZK.StrictRank.good
#print axioms V2.ZK.StrictRank.good
#check @V2.ZK.StrictRank.zeroLoss
#print axioms V2.ZK.StrictRank.zeroLoss

-- Projection.lean
#check @V2.ZK.Concrete.DOnly.onto
#print axioms V2.ZK.Concrete.DOnly.onto
#check @V2.ZK.Concrete.DOnly.first
#print axioms V2.ZK.Concrete.DOnly.first
#check @V2.ZK.Concrete.DOnly.earlyFixed
#print axioms V2.ZK.Concrete.DOnly.earlyFixed
#check @V2.ZK.Concrete.DOnly.earlyNonconstant
#print axioms V2.ZK.Concrete.DOnly.earlyNonconstant
#check @V2.ZK.Concrete.DOnly.earlyChannels
#print axioms V2.ZK.Concrete.DOnly.earlyChannels
#check @V2.ZK.Concrete.DOnly.lowZero
#print axioms V2.ZK.Concrete.DOnly.lowZero
#check @V2.ZK.Concrete.DOnly.ix
#print axioms V2.ZK.Concrete.DOnly.ix
#check @V2.ZK.Concrete.DOnly.extra
#print axioms V2.ZK.Concrete.DOnly.extra

-- PublicReads.lean
#check @V2.ZK.Campaign.Seeded.Online.Log
#print axioms V2.ZK.Campaign.Seeded.Online.Log
#check @V2.ZK.Campaign.Seeded.Online.answer
#print axioms V2.ZK.Campaign.Seeded.Online.answer
#check @V2.ZK.Campaign.Seeded.Online.replies
#print axioms V2.ZK.Campaign.Seeded.Online.replies
#check @V2.ZK.Campaign.Seeded.Online.root
#print axioms V2.ZK.Campaign.Seeded.Online.root
#check @V2.ZK.Campaign.Seeded.Online.challenges
#print axioms V2.ZK.Campaign.Seeded.Online.challenges
#check @V2.ZK.Campaign.Seeded.Online.earliest
#print axioms V2.ZK.Campaign.Seeded.Online.earliest
#check @V2.ZK.Campaign.Seeded.Online.stops
#print axioms V2.ZK.Campaign.Seeded.Online.stops
#check @V2.ZK.Campaign.Seeded.Online.Coins
#print axioms V2.ZK.Campaign.Seeded.Online.Coins
#check @V2.ZK.Campaign.Seeded.Online.Request
#print axioms V2.ZK.Campaign.Seeded.Online.Request
#check @V2.ZK.Campaign.Seeded.Online.treeKey
#print axioms V2.ZK.Campaign.Seeded.Online.treeKey
#check @V2.ZK.Campaign.Seeded.Online.words
#print axioms V2.ZK.Campaign.Seeded.Online.words
#check @V2.ZK.Campaign.Seeded.Online.body
#print axioms V2.ZK.Campaign.Seeded.Online.body
#check @V2.ZK.Campaign.Seeded.Online.transcript
#print axioms V2.ZK.Campaign.Seeded.Online.transcript
#check @V2.ZK.Campaign.Seeded.Online.verdict
#print axioms V2.ZK.Campaign.Seeded.Online.verdict
#check @V2.ZK.Campaign.Seeded.Online.live
#print axioms V2.ZK.Campaign.Seeded.Online.live
#check @V2.ZK.Campaign.Seeded.Online.needed
#print axioms V2.ZK.Campaign.Seeded.Online.needed
#check @V2.ZK.Campaign.Seeded.Online.next
#print axioms V2.ZK.Campaign.Seeded.Online.next
#check @V2.ZK.Campaign.Seeded.Online.record
#print axioms V2.ZK.Campaign.Seeded.Online.record
#check @V2.ZK.Campaign.Seeded.Online.parent
#print axioms V2.ZK.Campaign.Seeded.Online.parent

-- Publication.lean
#check @V2.ZK.Concrete.DOnly.dimensions
#print axioms V2.ZK.Concrete.DOnly.dimensions
#check @V2.ZK.Concrete.DOnly.enough
#print axioms V2.ZK.Concrete.DOnly.enough
#check @V2.ZK.Concrete.DOnly.publication
#print axioms V2.ZK.Concrete.DOnly.publication

-- Rank.lean
#check @V2.ZK.StrictRank.helpers
#print axioms V2.ZK.StrictRank.helpers
#check @V2.ZK.StrictRank.spareD
#print axioms V2.ZK.StrictRank.spareD
#check @V2.ZK.StrictRank.allD
#print axioms V2.ZK.StrictRank.allD
#check @V2.ZK.StrictRank.four
#print axioms V2.ZK.StrictRank.four
#check @V2.ZK.StrictRank.sub
#print axioms V2.ZK.StrictRank.sub
#check @V2.ZK.StrictRank.joint
#print axioms V2.ZK.StrictRank.joint
#check @V2.ZK.StrictRank.keep
#print axioms V2.ZK.StrictRank.keep
#check @V2.ZK.StrictRank.sectionD
#print axioms V2.ZK.StrictRank.sectionD

-- Slots.lean
#check @V2.ZK.Campaign.Seeded.Online.Event
#print axioms V2.ZK.Campaign.Seeded.Online.Event
#check @V2.ZK.Campaign.Seeded.Online.slot
#print axioms V2.ZK.Campaign.Seeded.Online.slot
#check @V2.ZK.Campaign.Seeded.Online.exactSlots
#print axioms V2.ZK.Campaign.Seeded.Online.exactSlots
#check @V2.ZK.Campaign.Seeded.Online.distinct
#print axioms V2.ZK.Campaign.Seeded.Online.distinct
#check @V2.ZK.Campaign.Seeded.Online.widthTree
#print axioms V2.ZK.Campaign.Seeded.Online.widthTree
#check @V2.ZK.Campaign.Seeded.Online.widthAttempt
#print axioms V2.ZK.Campaign.Seeded.Online.widthAttempt
#check @V2.ZK.Campaign.Seeded.Online.tick
#print axioms V2.ZK.Campaign.Seeded.Online.tick
#check @V2.ZK.Campaign.Seeded.Online.tickInj
#print axioms V2.ZK.Campaign.Seeded.Online.tickInj
#check @V2.ZK.Campaign.Seeded.Online.order
#print axioms V2.ZK.Campaign.Seeded.Online.order
#check @V2.ZK.Campaign.Seeded.Online.count
#print axioms V2.ZK.Campaign.Seeded.Online.count

-- Stopped.lean
#check @V2.ZK.StrictRank.stopped
#print axioms V2.ZK.StrictRank.stopped

-- Trace.lean
#check @V2.ZK.Packed.Trace.rows
#print axioms V2.ZK.Packed.Trace.rows
#check @V2.ZK.Packed.Trace.columns
#print axioms V2.ZK.Packed.Trace.columns
#check @V2.ZK.Packed.Trace.lhs
#print axioms V2.ZK.Packed.Trace.lhs
#check @V2.ZK.Packed.Trace.rhs
#print axioms V2.ZK.Packed.Trace.rhs
#check @V2.ZK.Packed.Trace.slice0
#print axioms V2.ZK.Packed.Trace.slice0
#check @V2.ZK.Packed.Trace.slice8
#print axioms V2.ZK.Packed.Trace.slice8
#check @V2.ZK.Packed.Trace.first16
#print axioms V2.ZK.Packed.Trace.first16
#check @V2.ZK.Packed.Trace.slice16
#print axioms V2.ZK.Packed.Trace.slice16
#check @V2.ZK.Packed.Trace.first24
#print axioms V2.ZK.Packed.Trace.first24
#check @V2.ZK.Packed.Trace.slice24
#print axioms V2.ZK.Packed.Trace.slice24
#check @V2.ZK.Packed.Trace.first32
#print axioms V2.ZK.Packed.Trace.first32
#check @V2.ZK.Packed.Trace.slice32
#print axioms V2.ZK.Packed.Trace.slice32
#check @V2.ZK.Packed.Trace.first40
#print axioms V2.ZK.Packed.Trace.first40
#check @V2.ZK.Packed.Trace.slice40
#print axioms V2.ZK.Packed.Trace.slice40
#check @V2.ZK.Packed.Trace.first48
#print axioms V2.ZK.Packed.Trace.first48
#check @V2.ZK.Packed.Trace.slice48
#print axioms V2.ZK.Packed.Trace.slice48
#check @V2.ZK.Packed.Trace.first56
#print axioms V2.ZK.Packed.Trace.first56
#check @V2.ZK.Packed.Trace.slice56
#print axioms V2.ZK.Packed.Trace.slice56
#check @V2.ZK.Packed.Trace.first64
#print axioms V2.ZK.Packed.Trace.first64
#check @V2.ZK.Packed.Trace.slice64
#print axioms V2.ZK.Packed.Trace.slice64
#check @V2.ZK.Packed.Trace.first72
#print axioms V2.ZK.Packed.Trace.first72
#check @V2.ZK.Packed.Trace.slice72
#print axioms V2.ZK.Packed.Trace.slice72
#check @V2.ZK.Packed.Trace.first80
#print axioms V2.ZK.Packed.Trace.first80
#check @V2.ZK.Packed.Trace.slice80
#print axioms V2.ZK.Packed.Trace.slice80
#check @V2.ZK.Packed.Trace.first88
#print axioms V2.ZK.Packed.Trace.first88
#check @V2.ZK.Packed.Trace.slice88
#print axioms V2.ZK.Packed.Trace.slice88
#check @V2.ZK.Packed.Trace.first96
#print axioms V2.ZK.Packed.Trace.first96
#check @V2.ZK.Packed.Trace.slice96
#print axioms V2.ZK.Packed.Trace.slice96
#check @V2.ZK.Packed.Trace.first104
#print axioms V2.ZK.Packed.Trace.first104
#check @V2.ZK.Packed.Trace.slice104
#print axioms V2.ZK.Packed.Trace.slice104
#check @V2.ZK.Packed.Trace.first112
#print axioms V2.ZK.Packed.Trace.first112
#check @V2.ZK.Packed.Trace.slice112
#print axioms V2.ZK.Packed.Trace.slice112
#check @V2.ZK.Packed.Trace.first119
#print axioms V2.ZK.Packed.Trace.first119
#check @V2.ZK.Packed.Trace.nonzero
#print axioms V2.ZK.Packed.Trace.nonzero

-- Transfer.lean
#check @V2.ZK.Concrete.DOnly.record
#print axioms V2.ZK.Concrete.DOnly.record
#check @V2.ZK.Concrete.DOnly.convertMask
#print axioms V2.ZK.Concrete.DOnly.convertMask
#check @V2.ZK.Concrete.DOnly.agree
#print axioms V2.ZK.Concrete.DOnly.agree
#check @V2.ZK.Concrete.DOnly.selectImage
#print axioms V2.ZK.Concrete.DOnly.selectImage
#check @V2.ZK.Concrete.DOnly.spareImage
#print axioms V2.ZK.Concrete.DOnly.spareImage
