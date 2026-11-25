import AspisRRKS115Commit
import AspisRRKSH2Recovery

set_option autoImplicit false

namespace AspisRR.RoundKS116

theorem recovery_at31 : AspisRR.RoundKSW1.RecoveryAt31 :=
  AspisRR.RoundKSH2.recovery_at_31 AspisRR.RoundKS115.commit_before_query

#print axioms recovery_at31

end AspisRR.RoundKS116
