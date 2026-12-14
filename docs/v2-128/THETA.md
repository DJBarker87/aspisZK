# Combining 29 payment constraints

Superseded for five-coordinate round points: the 366, 368, 368 layout ranks below apply to K-valued points; [MASK-FIVE.md](MASK-FIVE.md) gives 372, 376, 376 and the additional hiding obligation.

At each row we have four Poseidon constraints, 24 packed payment constraints and a copy constraint. Write their values in order as the coefficients of a polynomial P. Its degree is at most 28. If we evaluate P at a random point in the four-coordinate field K, a nonzero polynomial may vanish at up to 28 of the roughly 2¹²⁴ possible points.

We now use the first four base-p digits of a hash for a and the next four for b, where p = 2³¹ − 1. We compute the same 29 coefficients once and evaluate P at both points. The contribution to sumcheck is

    P(a) + v P(b),

where 1 and v form a basis of the eight-coordinate field over K. For fixed coefficients in K this vanishes only if both evaluations vanish. There are at most 28² such pairs. Each pair has at most ⌈2²⁵⁶ / p⁸⌉ preimages under the reduction of a uniform hash block. The resulting bound for this one draw is

    28² × ⌈2²⁵⁶ / p⁸⌉ / 2²⁵⁶.

This calculation assumes fixed coefficients and a fresh block. We still need to account for the earlier copy challenges, the ten sumcheck points and hash collisions in the campaign bound.

## Cost

The fee-paying SPL withdrawal cost 1,300,964 CU on the first run. In the opening check we combined seven claims by computing the powers of κ and then multiplying each claim by its weight. Evaluating the polynomial by Horner’s rule saved six multiplications and 3,424 CU on the same proof.

[All eight signed payments](theta.csv) passed in LiteSVM with a limit of 1,299,999 CU. The peak was **1,297,540 CU** for verification and settlement after staging the 100,907-byte proof. The first implementation exhausted the lower budget on that withdrawal. The SBF compiler reported the same count of 34 frame diagnostics.

## Check against four-coordinate arithmetic

In the [terminal check](theta_check.py) we substitute t for v. The equality weight has degree ten in t. Multiplying it by P(a) + t P(b) raises the degree to at most eleven. We evaluate at the integers 0 through 11 and interpolate at v. In the second evaluation at each integer we set μ to zero because the copy-helper terms already occur in the first evaluation.

## Can we reuse the G column?

The copy schedule uses 214 of the 1,024 rows. We tried allocating those rows of G to a second helper and moving the mask coefficients to positions 0 through 13 of blocks 4 through 23, counting from zero. After the coefficient permutation all 280 positions lie outside the copy schedule.

[The calculation](copy_rank.py) uses the individual D and G observations before folding and their combination G + γD after folding. We compare the ranks with the spare entries alone, with the mask entries included and finally with the copy rows of G included. The last two ranks must agree if we are to compensate for arbitrary changes on those copy rows. All eight cases gave 366, 368 and 368 respectively. This is a layout test at the sampled challenges. The signed proofs still use one copy helper.

## Reproduction

From this directory run

```sh
./prepare_theta.sh /tmp/aspis-theta
bash /tmp/aspis-theta/source/review_theta.sh
```

For the signed run use a fresh copy of the optimized dual-mask workspace. Run `theta_pair.sh` with memory high and maximum limits of 6 and 8 GiB, then `theta_matrix.sh` with 18 and 21 GiB. Disable swap in both scopes.
