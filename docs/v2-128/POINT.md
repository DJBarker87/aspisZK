# Five coordinates for each sumcheck point

Superseded masking status: [MASK-FIVE.md](MASK-FIVE.md) now records the five-coordinate rank calculation and rejection guard; the sufficient hiding criterion fails on the current fixtures.

The [previous calculation](COPY.md) saved 54,720 CU by evaluating the two halves of each polynomial separately. That worked because the point lay in K. With p = 2³¹ − 1 there are only p⁴ choices in K. Even a polynomial with a single root can therefore pass a root test with probability about 2⁻¹²⁴.

We now draw each point from a subset of the eight-coordinate field E. We use five coordinates, with the ranges given in [the arithmetic experiment](COPY.md#a-candidate-for-the-ten-round-challenges). At each step of Horner’s rule the fifth coordinate couples the two halves. We keep all eight coordinates of the result.

## From the payment to the last round

For each fixture we generate the masked columns, commit to both groups of columns and calculate the two copy helpers. We use the transcript label `v2-point-five`. After each polynomial we derive the next point from the transcript and fold the columns at that point. After ten folds we send three evaluations and one mask evaluation for each of 29 columns.

The [host reader](point_verify.rs) takes the public payment and the serialized messages. It recalculates the challenges and checks that the values at 0 and 1 add to the previous claim. For the final equality it evaluates the payment constraints and adds the mask D(x) + vG(x). Both D(x) and G(x) now lie in E.

The 12,898 bytes through row 25 include the 32-byte first root, 26 five-byte headers, the second root, the initial mask sum, 280 polynomial coefficients and 116 evaluations. The verifier still needs the opening proof to establish that the prover evaluated the committed columns correctly.

Both fee-37 fixtures passed. For each payment we changed one byte in each half of the first coefficient in each round, changed five terminal evaluations separately, truncated the message and appended a byte. The reader rejected all 27 changes per payment.

| Fixture | SHA-256 through row 25 |
|---|---|
| Withdrawal | `741a8b0767bc454830ab286ebccabdfd10d1c75421921be818d81bcce57c5d6f` |
| Transfer | `df9c15981b1c591a19ef6e95430effa1a8c1830a9890cbc2138cda533a1210e7` |

## Cross-checks

We compared the new terminal calculation with the previous one on the [withdrawal fixture](fixtures-copy/withdrawal.bin). To test points outside K we replaced every input a + vb by a + tb, leaving the transcript challenges fixed. For each of three cases we used the previous implementation at 301 values of t in K, interpolated at v and obtained the same result as the new implementation.

For the [opening weights](point_weights.rs) we used the product of ten linear factors. The first two pairs of variables correspond to the two folds. For the remaining six variables each factor has the form (1 − x)(1 − r) + xr. Complementing x replaces this factor by one minus itself. We can therefore reuse the first four factors when checking the point with two bits complemented. We compared the result with a direct sum over the 1,024 entries in each of the three cases.

## Reproduction

On the Linux build host run

```sh
./prepare_point.sh /tmp/aspis-point
bash /tmp/aspis-point/source/review_point.sh
```

The next step is to connect the opening weights to the proof of the 116 evaluations, check the masking ranks at the wider points and measure signed verification and settlement again. The earlier 1,263,868 CU measurement applies to four-coordinate points. The campaign bound, including the collision term, remains open.
