import SolmathFields.Types
import SolmathFields.Funs
import Field
import Inv
import Bytes
import Quintic
import Decic
import Poseidon
import poolswap.PoseidonEquiv

-- Standalone SolmathFields crate and Poseidon2 equivalence audit
#print axioms SolmathFields.Correct.reduce_correct
#print axioms SolmathFields.Correct.add_correct
#print axioms SolmathFields.Correct.sub_correct
#print axioms SolmathFields.Correct.neg_correct
#print axioms SolmathFields.Correct.mul_correct
#print axioms SolmathFields.Correct.try_inv_correct
#print axioms SolmathFields.Correct.m31_batch_inv_correct
#print axioms SolmathFields.Correct.m31_double_correct
#print axioms SolmathFields.Correct.quintic_mul_raw_correct
#print axioms SolmathFields.Correct.quintic_mul_lazy_correct
#print axioms SolmathFields.Correct.quintic_mul_correct
#print axioms SolmathFields.Correct.quintic_mul_add_correct
#print axioms SolmathFields.Correct.quintic_try_inv_correct
#print axioms SolmathFields.Correct.decic_add_correct
#print axioms SolmathFields.Correct.decic_mul_correct
#print axioms SolmathFields.Correct.decic_mul_add_correct
#print axioms SolmathFields.Correct.decic_try_inv_correct
#print axioms SolmathFields.Correct.permute_correct
#print axioms V2.PoolSwap.PoseidonEquiv.solmath_permutation_eq_permute24
