import Checks
import Forward

open V2.Campaign

set_option pp.all true
#check @V2.Campaign.sound
#print lossEvent
#print explained
#print redirect
#print batchOK
#print recovered
#print runBatch
#print accepts
#print acceptedAt
#print remainder
#print diverted
#print budget
#print overhead
#print oracleCost
#print work
#print V2.Cost2.Security.poseidonBound
#check @V2.Campaign.emitted
#check @V2.Campaign.Checks.joint
#check @V2.Campaign.Checks.numeric
#check @V2.Campaign.Checks.redirectWithWitness
set_option pp.all false
#print axioms V2.Campaign.sound
#print axioms V2.Campaign.emitted
#print axioms V2.Campaign.Checks.joint
#print axioms V2.Campaign.Checks.numeric
#print axioms V2.Campaign.Checks.redirectWithWitness
