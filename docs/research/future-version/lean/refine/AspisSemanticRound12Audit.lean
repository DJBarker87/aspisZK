import AspisDigSourceAlignment
import AspisDigSourceRho
import AspisDigSourceRelation
import AspisSemanticSourcePublic
import AspisSemanticSourceClaims
import AspisSemanticSourceFinish
import AspisSemanticSourceTerminal
import AspisSemanticSourceEquation
import AspisSemanticHsem
import AspisSemanticDigestFact
import AspisSemanticHsemDigest
import AspisAcceptanceJoin
set_option autoImplicit false
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true

#check @AspisRefine.Messages.source_preparedAlignment
#print axioms AspisRefine.Messages.source_preparedAlignment
#check @AspisRefine.Messages.source_rho
#print axioms AspisRefine.Messages.source_rho
#check @AspisRefine.Messages.source_relationInputs
#print axioms AspisRefine.Messages.source_relationInputs
#check @AspisRefine.Messages.terminal_present_amount_ne_zero
#print axioms AspisRefine.Messages.terminal_present_amount_ne_zero
#check @AspisRefine.Messages.source_public_parsed
#print axioms AspisRefine.Messages.source_public_parsed
#check @AspisRefine.Messages.source_semantic_claims
#print axioms AspisRefine.Messages.source_semantic_claims
#check @AspisRefine.Messages.source_finish_model
#print axioms AspisRefine.Messages.source_finish_model
#check @AspisRefine.Messages.source_terminal_values
#print axioms AspisRefine.Messages.source_terminal_values
#check @AspisRefine.Messages.source_equation_endpoint
#print axioms AspisRefine.Messages.source_equation_endpoint
#check @AspisRefine.Messages.hsem
#print axioms AspisRefine.Messages.hsem
#check @AspisRefine.Messages.semantic_digest_fact
#print axioms AspisRefine.Messages.semantic_digest_fact
#check @AspisRefine.Messages.hsem_with_library_digest
#print axioms AspisRefine.Messages.hsem_with_library_digest

#print AspisRefine.Join.SemEndpoint
#check @AspisRefine.Join.acceptance_join
