#!/usr/bin/env python3
"""Exact-rational V2 numerical audit; missing joins are never replaced by zero.

Probabilities are fractions throughout. Only -log2 display uses binary64,
with six decimals (rounding error far below 1e-5 bits at these sizes).
Run: python3 security128.py --out docs/v2-128
"""
from fractions import Fraction as F
from math import comb, log2
from pathlib import Path
import argparse, csv, hashlib, json
from terminal_domain_screen import stage
P = 2**31-1
H = 2**256
ceildiv = lambda a,b: (a+b-1)//b
atom = lambda d: F(ceildiv(H,P**d),H)
A8, A4 = atom(8), atom(4)
# Exact maximum atom of restricted five-coordinate round sampler.
A5 = F(ceildiv(H,P**8)*P**3*32,H)
# Unrestricted first five base-p digits (K coordinate plus M31 coordinate).
A5FULL = F(ceildiv(H,P**5),H)
# Exact E-valued OOD sampler rejection probability (CM31 subfield, remainders 0..P^2-1 mod P^8).
Q8, R8 = divmod(H, P**8)
assert R8 >= P**2
OOD_MAX_ATTEMPTS = 16
OOD_REJ_CM31 = F(P**2 * (Q8 + 1), H)
OOD_EXHAUST_ONE = OOD_REJ_CM31**OOD_MAX_ATTEMPTS
OOD_EXHAUST_TWO = 2 * OOD_EXHAUST_ONE
# Conditional max atom per accepted t in E \ CM31 across up to OOD_MAX_ATTEMPTS independent tries.
A8_OOD = A8 / (1 - OOD_REJ_CM31)
N, QCOUNT, MULT = 2**24, 17, 5
T0,L0 = stage(4*N,1024,1024,MULT)
T1,L1 = stage(N,255,256,MULT)
SUPPORT=max(ceildiv(T0,4),T1)-1
QUERY=F(comb(SUPPORT,QCOUNT),comb(N,QCOUNT))
TRIALS=160
BANK=F(29*1025*L0+5*256*L1,2**TRIALS)+F(16*(1025*L0+256*L1)*TRIALS,2**496)
# Active local root tests and explicitly conditional numerical screens (with E-OOD repair).
# Counts from the old classifier are sensitivity inputs, not V2 certificates.
TERMS = [
 ('sumcheck_ten_isolated',270*A5,'local_fixed_polynomials'),
 ('copy_lambda_paired_legacy_charge',217600**2*A8,'conditional_legacy_candidate_charge'),
 ('copy_chi_paired_legacy_charge',54400**2*A8,'conditional_legacy_candidate_charge'),
 ('payment_theta_paired',28**2*A8,'local_K_coefficients_before_draw'),
 ('semantic_zerocheck_z',10*A8,'local_nonzero_multilinear_table'),
 ('semantic_mu',2*A8,'local_nonzero_quadratic'),
 ('semantic_eta',A8,'local_nonzero_linear'),
 ('query_two_fixed_supports',2*QUERY,'conditional_list_binding'),
 ('ood_two_union_E_list_screen',2*29*(2*1023)*L0*A8_OOD,'conditional_fixed_list_before_ood_E'),
 ('ood_exhaustion_two_draws',OOD_EXHAUST_TWO,'local_counter_redraw_rejection'),
 ('ood_equal_points_rejection',A8_OOD,'local_equal_ood_rejection'),
 ('opening_gamma',28*F(ceildiv(H,P**8-1),H),'local_nonzero_polynomial'),
 ('opening_kappa',6*A8,'local_nonzero_polynomial'),
 ('opening_two_folds',12*A8,'local_nonzero_polynomials'),
 ('residual_active_split',16**2*A5FULL,'local_Bezout_fixed_residuals'),
 ('final_claim_batch',A8,'local_nonzero_linear'),
 ('final_six_rounds',12*A8,'local_nonzero_quadratics'),
 ('decoder_bank_screen',BANK,'conditional_160_trial_decoder'),
 # At most 16 distinct values after 64 words requires >=48 repeats.
 ('query_scan_exhaustion',F(comb(64,48)*16**48,N**48),'local_fresh_words_rejection'),
]
SUPERSEDED = [
 ('ood_two_union_list_screen',2*29*(2*1023)*L0*A4,'superseded_by_E_ood_repair'),
 ('ood_fallback_exposure',2*P**2*A4,'superseded_by_E_ood_counter_redraw'),
]
MISSING = [
 'V2 adaptive candidate/list binding and correct row-specific candidate charges',
 'paired-copy root budget with helpers committed after the first challenges',
 'OOD list-binding hypothesis (pre-OOD fixed L0 candidates) and adaptive extractor transport',
 'V2 extractor construction, effectiveness, cost, and abort allowance',
 'semantic Poseidon2 digest width (>8 M31 limbs) and collision/preimage assumption for spend relation',
 'accepted-run source refinement and exact V2 verifier oracle read count',
 'adaptive shared-oracle transport and all rejected-prefix query counts',
 'joint trace, padding, commitment and adaptive privacy simulation beyond fixed-challenge mask rank',
]
def bits(x):
    if not x: return 'inf'
    return f'{log2(x.denominator)-log2(x.numerator):.6f}'
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def field_report(field, out):
    """Counterfactual full-field screens; no claim of protocol equivalence."""
    degree={'p5':5,'p6':6,'e':8,'p12':12}[field]
    a=atom(degree)
    rows=[('round_ten_full_field',270*a,'fixed_degree_27_polynomials'),
          ('ood_two_union_list_full_field',2*29*(2*1023)*L0*a,'conditional_relocated_ood_fixed_list'),
          ('opening_gamma',28*F(ceildiv(H,P**degree-1),H),'nonzero_sampler'),
          ('opening_kappa',6*a,'fixed_degree_6'),('opening_two_folds',12*a,'fixed_degree_6'),
          ('final_claim_batch',a,'fixed_linear'),('final_six_rounds',12*a,'fixed_quadratics'),
          ('query_two_fixed_supports',2*QUERY,'unchanged_fixed_support'),
          ('ood_actual_K_union_list',2*29*(2*1023)*L0*A4,'unchanged_actual_sampler'),
          ('ood_actual_K_fallback',2*P**2*A4,'unchanged_actual_sampler')]
    if field == 'p5':
        # Exact F = F_{p^5} OOD sampler excluding M = F_p (remainders 0..P-1 mod P^5).
        # Because p = 2^31 - 1 == 3 (mod 4) and 5 is odd, -1 is a non-square in F,
        # so 1 + t^2 != 0 for every t in F and phi(t) is injective on all of F.
        q5, r5 = divmod(H, P**5)
        rej_preimages = P * (q5 + 1) if r5 >= P else r5 * (q5 + 1) + (P - r5) * q5
        p_rej_m31 = F(rej_preimages, H)
        exhaust_one_f = p_rej_m31**OOD_MAX_ATTEMPTS
        exhaust_two_f = 2 * exhaust_one_f
        a5_ood = a / (1 - p_rej_m31)
        rows += [
            ('ood_f_single_attempt_m31_rejection', p_rej_m31, 'exact_m31_subfield_exclusion'),
            ('ood_f_exhaustion_one_draw', exhaust_one_f, 'local_counter_redraw_rejection'),
            ('ood_f_exhaustion_two_draws', exhaust_two_f, 'local_counter_redraw_rejection'),
            ('ood_f_conditional_atom', a5_ood, 'exact_conditional_max_atom_F_minus_M'),
            ('ood_f_equal_points_rejection', a5_ood, 'local_equal_ood_rejection'),
            # Exact numerator degree <= 1024 for the 1024-dim circle basis cleared by (1+t^2)^512.
            ('ood_f_two_union_exact_deg1024_28cols', 2 * 28 * 1024 * L0 * a5_ood, 'conditional_fixed_list_before_ood_F_native_w16'),
            ('ood_f_two_union_exact_deg1024_29cols', 2 * 29 * 1024 * L0 * a5_ood, 'conditional_fixed_list_before_ood_F_29cols'),
            ('ood_f_two_union_exact_deg1024_36cols', 2 * 36 * 1024 * L0 * a5_ood, 'conditional_fixed_list_before_ood_F_native_w24'),
            ('ood_f_two_union_exact_deg1024_37cols', 2 * 37 * 1024 * L0 * a5_ood, 'conditional_fixed_list_before_ood_F_37cols'),
            ('ood_f_two_point_pairwise_36cols', 36 * comb(L0, 2) * (1024 * a5_ood)**2, 'conditional_simultaneous_two_point_collision_F'),
            ('ood_f_two_point_pairwise_29cols', 29 * comb(L0, 2) * (1024 * a5_ood)**2, 'conditional_simultaneous_two_point_collision_F_w24_29cols'),
            # Native single-draw quintic protocol checks replacing paired-K checks:
            ('payment_theta_single_F_w16_deg28', 28 * a, 'local_nonzero_polynomial_F_single_pass'),
            ('payment_theta_single_F_w24_deg30', 30 * a, 'local_nonzero_polynomial_F_single_pass_w24'),
            ('payment_theta_single_F_w24_deg31', 31 * a, 'local_nonzero_polynomial_F_single_pass_w24_quad'),
            ('copy_lambda_single_F_legacy_charge', 217600 * a, 'conditional_legacy_candidate_charge_single_F'),
            ('copy_chi_single_F_legacy_charge', 54400 * a, 'conditional_legacy_candidate_charge_single_F'),
            ('semantic_zerocheck_z_F', 10 * a, 'local_nonzero_multilinear_table_F'),
            ('semantic_mu_F', 2 * a, 'local_nonzero_quadratic_F'),
            ('semantic_eta_F', a, 'local_nonzero_linear_F'),
            ('residual_full_F_deg16', 16 * a, 'local_nonzero_deg16_F'),
            ('opening_gamma_28cols_F', 27 * F(ceildiv(H, P**5 - 1), H), 'nonzero_sampler_F_28cols'),
            ('opening_gamma_29cols_F', 28 * F(ceildiv(H, P**5 - 1), H), 'nonzero_sampler_F_29cols_w24'),
            ('opening_gamma_36cols_F', 35 * F(ceildiv(H, P**5 - 1), H), 'nonzero_sampler_F_36cols'),
            ('decoder_bank_screen', BANK, 'conditional_160_trial_decoder'),
            ('poseidon24_d10_ideal_birthday_scale', F(1, P**5), 'ideal_permutation_generic_collision_scale_d10_c10'),
            # Hardened F5H layout (COLS = 30: 27 base + H1 + H2 + D; 2 independent copy checks in F; 3 OOD draws in F \ M):
            ('ood_f_exhaustion_three_draws', 3 * exhaust_one_f, 'local_counter_redraw_rejection_3draws'),
            ('ood_f_equal_points_rejection_three', 3 * a5_ood, 'local_equal_ood_rejection_3draws'),
            ('ood_f_two_union_exact_deg1024_30cols', 2 * 30 * 1024 * L0 * a5_ood, 'conditional_fixed_list_before_ood_F_30cols_2draws'),
            ('ood_f_three_union_exact_deg1024_30cols', 3 * 30 * 1024 * L0 * a5_ood, 'conditional_fixed_list_before_ood_F_30cols_3draws_union'),
            ('ood_f_single_draw_pairwise_30cols', 30 * comb(L0, 2) * 1024 * a5_ood, 'conditional_single_point_pairwise_collision_F_30cols'),
            ('ood_f_two_point_pairwise_30cols', 30 * comb(L0, 2) * (1024 * a5_ood)**2, 'conditional_simultaneous_two_point_collision_F_30cols'),
            ('ood_f_two_of_three_pairwise_30cols', 3 * 30 * comb(L0, 2) * (1024 * a5_ood)**2, 'conditional_two_of_three_pairwise_collision_F_30cols'),
            ('ood_f_three_point_pairwise_30cols', 30 * comb(L0, 2) * (1024 * a5_ood)**3, 'conditional_simultaneous_three_point_collision_F_30cols'),
            ('ood_f_three_point_fixed_list_same_30cols', 30 * L0 * (1024 * a5_ood)**3, 'conditional_simultaneous_three_point_same_candidate_F_30cols'),
            ('ood_f_three_point_fixed_list_any_30cols', 30 * (1024 * L0 * a5_ood)**3, 'conditional_simultaneous_three_point_any_candidate_F_30cols'),
            # Single-draw V2 copy screens in F (showing quadratic-list failure motivating dual copy):
            ('copy_lambda_single_F_v2_transfer_linear', 1094 * L0 * a, 'conditional_single_F_v2_linear_L0'),
            ('copy_lambda_single_F_v2_all133_linear', 3192 * L0 * a, 'conditional_single_F_v2_linear_L0'),
            ('copy_chi_single_F_v2_all133_linear', 532 * L0 * a, 'conditional_single_F_v2_linear_L0'),
            ('copy_lambda_single_F_v2_transfer_quadratic', 1094 * (L0**2) * a, 'conditional_single_F_v2_quadratic_L0_below128'),
            ('copy_lambda_single_F_v2_all133_quadratic', 3192 * (L0**2) * a, 'conditional_single_F_v2_quadratic_L0_below128'),
            ('copy_chi_single_F_v2_all133_quadratic', 532 * (L0**2) * a, 'conditional_single_F_v2_quadratic_L0_below128'),
            # Dual independent copy checks (lambda1, chi1) and (lambda2, chi2) in F:
            ('copy_dual_F_v2_transfer_linear_union', L0 * ((1094 + 448) * a)**2, 'conditional_dual_F_v2_linear_L0_same_candidate'),
            ('copy_dual_F_v2_all133_linear_union', L0 * ((3192 + 532) * a)**2, 'conditional_dual_F_v2_linear_L0_same_candidate'),
            ('copy_dual_F_v2_transfer_quadratic_union', (L0**2) * ((1094 + 448) * a)**2, 'conditional_dual_F_v2_quadratic_L0_same_candidate'),
            ('copy_dual_F_v2_all133_quadratic_union', (L0**2) * ((3192 + 532) * a)**2, 'conditional_dual_F_v2_quadratic_L0_same_candidate'),
            ('copy_dual_F_v2_all133_lambda_linear_paired', (3192 * L0 * a)**2, 'conditional_dual_F_v2_linear_L0_paired'),
            ('copy_dual_F_v2_all133_chi_linear_paired', (532 * L0 * a)**2, 'conditional_dual_F_v2_linear_L0_paired'),
            ('copy_dual_F_v2_transfer_lambda_quadratic_paired', (1094 * (L0**2) * a)**2, 'conditional_dual_F_v2_quadratic_L0_paired'),
            ('copy_dual_F_v2_all133_lambda_quadratic_paired', (3192 * (L0**2) * a)**2, 'conditional_dual_F_v2_quadratic_L0_paired'),
            ('copy_dual_F_v2_all133_chi_quadratic_paired', (532 * (L0**2) * a)**2, 'conditional_dual_F_v2_quadratic_L0_paired'),
            # Updated F5H local polynomial / opening / decoder terms (COLS = 30, 3 OOD, dual copy):
            ('payment_theta_single_F_w24_deg32', 32 * a, 'local_nonzero_polynomial_F_single_pass_f5h'),
            ('semantic_mu_F_deg4', 4 * a, 'local_nonzero_deg4_F_dual_copy'),
            ('opening_gamma_30cols_F', 29 * F(ceildiv(H, P**5 - 1), H), 'nonzero_sampler_F_30cols_f5h'),
            ('opening_kappa_deg7_F', 7 * a, 'local_nonzero_deg7_F_3ood'),
            ('decoder_bank_screen_30cols', F(30 * 1025 * L0 + 5 * 256 * L1, 2**TRIALS) + F(16 * (1025 * L0 + 256 * L1) * TRIALS, 2**496), 'conditional_160_trial_decoder_30cols'),
        ]
    # The two paired K evaluations and split residual theorem require K subset E.
    if degree%4==0:
        rows += [('payment_theta_existing_paired',28**2*A8,'existing_two_K_coordinates_not_full_field'),
                 ('residual_existing_split',256*A5FULL,'existing_K_plus_M31_sampler')]
    out.mkdir(parents=True,exist_ok=True)
    path=out/('tower-security-'+field+'.csv')
    with path.open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n');w.writerow(['field','degree','term','status','numerator','denominator','bits'])
        for name,x,status in rows:w.writerow([field,degree,name,status,x.numerator,x.denominator,bits(x)])
        if degree%4:
            for name in ['payment_theta_existing_paired','copy_existing_paired','residual_existing_split']:
                w.writerow([field,degree,name,'incompatible_K_subfield','NA','NA','NA'])
    print(json.dumps({'field':field,'degree':degree,'field_bits':degree*log2(P),'status':'Target not yet established','csv':str(path)},indent=2))

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path,default=Path(__file__).parent)
    ap.add_argument('--field',choices=['p5','p6','e','p12'],help='separate counterfactual field report; default audit unchanged')
    args=ap.parse_args()
    if args.field:
        field_report(args.field,args.out);return
    out=args.out;out.mkdir(parents=True,exist_ok=True)
    paths=[]
    def output(name,header,rows):
        p=out/name;paths.append(p)
        with p.open('w',newline='') as f:
            w=csv.writer(f,lineterminator="\n");w.writerow(header);w.writerows(rows)
    # A deliberately loose safe union screen charges every Q query to every
    # listed active term. Row-aware max charging would need its missing transport.
    rows=[]
    for name,x,status in TERMS:
        rows.append([name,status,str(x.numerator),str(x.denominator),bits(x),
                     *[bits((2**q+1)*x) for q in (64,80,100)]])
    for name,x,status in SUPERSEDED:
        rows.append([name,status,str(x.numerator),str(x.denominator),bits(x),
                     *[bits((2**q+1)*x) for q in (64,80,100)]])
    rows.extend([[name,'missing_obligation','NA','NA','NA','NA','NA','NA'] for name in MISSING])
    output('security128-terms.csv',['term','status','numerator','denominator','draw_bits','Q64_k1_bits','Q80_k1_bits','Q100_k1_bits'],rows)
    partial=sum((x for _,x,_ in TERMS),F(0))
    no_ood=sum((x for name,x,_ in TERMS if not name.startswith('ood_')),F(0))
    rows=[]
    for qb in (0,64,80,100):
        q=0 if qb==0 else 2**qb
        for k in (1,2**20,2**40):
            # V is a sensitivity variable, not an inherited R1 count.
            v=4096;nh=q+v*k
            coll=F(nh*(nh-1),2*H)
            second=F(nh,H)
            semantic=F(nh*(nh-1),2*P**8)
            screen=(q+k)*partial+coll+semantic
            rows.append([q,k,v,bits((q+k)*partial),bits((q+k)*no_ood),bits(coll),bits(second),bits(semantic),bits(screen),'NA_missing_joins'])
    output('security128-campaign.csv',['Q','k','SHA_and_Poseidon_reads_sensitivity','conditional_screen_bits','screen_without_OOD_bits','SHA256_collision_bits','SHA256_second_preimage_bits','M31_8_ideal_collision_bits','conditional_screen_union_bits','established_total'],rows)
    info={'p':P,'query_positions':N,'circle_points':4*N,'initial_threshold':T0,'final_threshold':T1,'list_initial':L0,'list_final':L1,'support':SUPPORT,
          'query_bits':bits(QUERY),'twice_query_bits':bits(2*QUERY),'decoder_bank_bits':bits(BANK),
          'ood_max_attempts':OOD_MAX_ATTEMPTS,
          'ood_single_attempt_cm31_rejection_bits':bits(OOD_REJ_CM31),
          'ood_exhaustion_one_draw_bits':bits(OOD_EXHAUST_ONE),
          'ood_exhaustion_two_draws_bits':bits(OOD_EXHAUST_TWO),
          'ood_E_conditional_atom_bits':bits(A8_OOD),
          'ood_E_two_union_list_screen_bits':bits(2*29*(2*1023)*L0*A8_OOD),
          'superseded_k_ood_two_union_list_screen_bits':bits(2*29*(2*1023)*L0*A4),
          'superseded_k_ood_fallback_exposure_bits':bits(2*P**2*A4),
          'mask_all_points_in_K_bits_superseded':bits((4*P**7*F(ceildiv(H,P**8),H))**10),
          'partial_per_submission_bits':bits(partial),'without_OOD_bits':bits(no_ood),'missing':MISSING,
          'status':'Target not yet established','floating_display':'binary64 logarithms; exact rational probabilities'}
    p=out/'security128-summary.json';p.write_text(json.dumps(info,indent=2)+'\n');paths.append(p)
    output('security128-hash-width.csv',['Q_bits','digest_bits','birthday_bits','second_preimage_bits'],
        [[q,h,bits(F(2**q*(2**q-1),2*2**h)),bits(F(2**q,2**h))] for q in (64,80,100) for h in (248,256,264,279,310)])
    p=out/'security128-output.sha256';p.write_text(''.join(f'{sha(p)}  {p.name}\n' for p in paths))
    print(json.dumps(info,indent=2))
if __name__=='__main__': main()
