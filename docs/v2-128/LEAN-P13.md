# Campaign privacy and publication with hashed commitments

Target not yet established. At the requested campaign size I proved that the uniform exposure premise in [P12](LEAN-P12.md) is false for every choice of payment arithmetic, given a payment with a witness. For the client in the proof, the real and simulated distributions are equal. The excessive charge comes from comparing two internal oracle stores.

I also proved a publication probability above 91.02557% for the first attempt of a fresh payment in the online model, including private sampling failures. The client observes whether the returned proof has attempt index zero. For any two payments with witnesses, the difference in acceptance probability of any randomised test of this bit is at most \(2^{-199}\).

## Campaign statement and hypotheses

Fix a field enumeration \(e\), a family of public payments and a witness for each payment. A witness in [the model](lean/P12/Report.lean) consists of a geometry, a valid trace, a family of payment computations indexed by the remaining random coordinates, and four arithmetic functions. For a client \(t\), write \(P_t\) for the law under the real oracle and \(Q_t\) for the law under the public simulator with an initially empty store. Write \(E_t\) for the exposure charge. For distributions \(P,Q\), I use \(d(P,Q)\le a\) to mean that every randomised Boolean test has acceptance probabilities differing by at most \(a\) in absolute value.

In [P12](lean/P12/Owner.lean), for \(n\) payments and at most \(q+1369k+2^{28}p\) external oracle queries, the bound was

\[
 d(P_t,Q_t)\le\min\{1,n(C(T_n)+L)+E_t\},\qquad
 T_n=q+1369k+2^{28}(p+n).
\]

Here \(U=2^{256}\), \(B=151520064\), \(f=(2^{31}-1)^5\), and the two terms from [P11](lean/P11/Numerics.lean) are

\[
 C(T)=\frac{B^2+200(1+T)}{U},\qquad
 L=8\left(\frac3U+\frac{29595}{2^{496}}\right)
       +24576\left(\frac{U\bmod f}{U}\right)^2.
\]

At \(n=k=p=2^{20}\) and \(q=2^{96}\), the extra hypothesis for the 128-bit conclusion was \(E_t\le 2^{-128}-n(C(T_n)+L)\). No exposure hypothesis occurs in the following result.

For every \(e\), every public payment \(a\) and every witness \(w\) for its statement, take the constant family on a singleton with value \((a,w)\). I proved in [ownerObstruction](lean/P13/Limit.lean) that there exists a Boolean client with exactly \(2^{20}\) payments and \(2^{96}\) external queries such that

\[
 P_t=Q_t,\qquad E_t>172\,2^{-128},\qquad E_t>\text{residual}.
\]

The quantifier over witnesses includes any implementation of the masked arithmetic in this interface. No identity relating the arithmetic to the trace is needed, and I do not assume that every public statement has a witness. In the separate leak probe I kept the geometry, valid trace and payment family fixed, set the three column functions to zero and set the body to the secret bit. For each value of the bit I proved the existence of a client violating the exposure premise. The probe rejects both versions of the leaking arithmetic under the proposed uniform premise. The same failure for honest arithmetic precludes using the premise to certify privacy.

### Why the two stores cost so much

The client requests the same payment repeatedly, makes a fixed list of oracle queries and returns false regardless of the answers. I proved equality to the point mass at false for both executions in [Constant.lean](lean/P13/Constant.lean). The queries still count in [the P12 definition of exposure](lean/P12/Exposure.lean). For the same initial tape and future oracle table, P12 charges for a difference in the payment outcome or a difference at any key read by the continuation.

The folded tree has \(2^{21}\) leaves, of which \(3\cdot2^{19}=1,572,864\) lie beyond the active range. In [the leaf definition](lean/P11/Leaves.lean) every such payload is 160 zero bytes, irrespective of the payment. The key consists of the two tag bytes, the payload and the 32-byte salt. I partitioned the salt space into \(2^{160}\) equal classes by a fixed bijection with \(\operatorname{Fin}(2^{160})\times\operatorname{Fin}(2^{96})\). Each [client](lean/P13/Client.lean) asks for every key in a single class. The class is fixed before execution.

For each projected history with at most \(2^{50}\) stored keys, I used three estimates.

1. With probability at least \(91/100\) the projected payment publishes the folded root and discloses at most \(1+245+3\cdot21\cdot22=1,632\) keys. I counted the empty default key, transcript slots and opening paths. For the probability I used first-attempt success in the independent pool and the loss \(L\) for the masked projection. The [scan argument](lean/P13/Scan.lean) accounts for the stopped sample when identifying the paths.
2. Among all \(B\) tape labels, the probability of a repeated class or a padded key already in the store is at most \(B(B2^{96}+2^{50})/U\le 2^{154}/U\). By the union bound both required properties hold with probability at least \(9/10\). No independence between publication and the salts is assumed.
3. If the outcomes agree, publication of the folded root implies that the online store retains every inactive leaf key. I proved [retention](lean/P13/Saved.lean) by following the scheduled events from each leaf to the root. No intervening transcript call changes the condition for processing the tree. At least 1,571,232 distinct classes therefore have a retained key absent from the projected store. For each class the continuation reads the key. Pairing a uniform future table with its translate by one gives a [mismatch probability](lean/P13/Mismatch.lean) of at least \(1/2\). If the outcomes disagree, P12 already charges the payment.

Summing over classes gives at least \((9/10)\cdot1,571,232/2\ge707,054\) per payment. The projected payment prefixes are common to all classes. Each payment adds at most \(2^{27}\) keys even using the full event count. For \(n\le2^{23}\) the history size therefore stays within the assumed limit. By [averaging](lean/P13/Campaign.lean), for some fixed class

\[
 E_t\ge n\,707054/2^{160}.
\]

I also proved [the corresponding prefix bound](lean/P13/Ceiling.lean) for any number of subsequent payments. Their charges are nonnegative. The discrepancy in stored values can count even when a client discards every answer, so a lower bound on this charge gives no lower bound on distinguishing advantage.

## Commitment-derived challenges

Previously the numerical probability concerned independent challenge draws. The [hashed comparison](lean/P12/Hashed.lean) included a collision probability with no numerical bound. Here I use the ordered online tree and transcript operations and the same sampled function for commitments and challenges. The observable at the first decision records a rejection reason, failed scan or success. With the private sampler included, an additional outcome records an unusable draw. Unread pool coordinates are omitted.

Let \(S\) cover the keys with stored answers, \(s=|S|\), and let the finite table domain contain every byte string of length at most 4,096. The domain may be larger. I proved existence of such a finite domain. For fixed usable first-attempt coins with freshly sampled independent leaf salts and any request, I proved [the following comparison](lean/P13/Bound.lean) between the decision from the hashed transcript and the corresponding uniform-pool decision.

\[
 d(H,P_{\rm pool})\le F(s)=\frac{B(B+6s)}{U}.
\]

Every active hash input up to and including transcript slot 220 contains a preceding tape label or a salt at one of six byte offsets. I used input lengths, tags, parent positions and transcript operations to [identify the event](lean/P13/Origin.lean) when tape labels are distinct. Excluding label repetitions costs at most \(B^2/U\), and excluding matches with six fields of any preceding stored key costs at most \(6Bs/U\). On the remaining tapes I proved by [induction on the schedule](lean/P13/Trace.lean) that active answers agree with the reserved tape. The outside draws and the scan may stop early. Agreement on the positions actually needed gives the same [rank decision](lean/P13/Decision.lean), including the helper determinant and all four rank conditions.

For \(s\le2^{97}\), \(F(s)\le2^{-129}\). For two requests, fixed usable coins with fresh salts, two stores satisfying the size limit and the same complete domain and enumeration, the distance between first decisions is at most \(2^{-128}\).

I proved the same bounds for the [joint distribution of the effective challenges](lean/P13/Values.lean). The observation includes the rank decision and the optional ordered triple of outside points. When the triple exists, I also include all 22 ordinary draw words and the optional chosen set of 21 positions. For every randomised test of this tuple the difference from the tuple on an independent uniform tape is at most \(F(s)\), and the difference between two requests is at most \(2^{-128}\) under the same size limit. The observation excludes the unused suffixes of the rejection draws and scan.

The [comparison with sampled private coins](lean/P13/Unconditional.lean) gives this same pairwise bound including sampler failure, since the two requests share a common reference law. Comparing a sampled replay to the independent pool instead costs \(F(s)+L\) given a witness. In these statements the tape is fresh conditional on the fixed store. The numerical limit \(T_n=79228162514264900544932872192<2^{97}\) alone does not justify conditioning on every adaptive history of the real execution.

### The first returned proof

In [Payment.lean](lean/P13/Payment.lean) I used a client which makes a single payment, makes no external query and tests whether the serialised result is a proof with attempt index zero. Let \(P_{a,w}\) denote the resulting Boolean law under `Wire.real` and \(J\) the success bit for the independent pool. For every field enumeration and payment with witness, I proved

\[
 d(P_{a,w},J)\le D=C(2^{28})+F(0)+L\le2^{-200}.
\]

The error bound \(D\) is approximately \(3.965447415863396\cdot10^{-61}\). The comparison includes the private oracle derivation by P11's replacement bound. I enlarged the domain to cover the first decision and used invariance under enlargement to return to the original domain. No store size, domain, draw success, collision or exposure assumption remains for this client. For any two such payments at the same enumeration the triangle inequality gives distance at most \(2^{-199}\).

Write \(G\) for the [four-minor failure bound](lean/P12/Fibre.lean). With \(b=2^{31}-1\), \(a=\lceil U/f\rceil/U\) and \(u=a/(1-ba)\), the exact value is

\[
 G=\frac{188190}{2^{21}-20}+\frac{15870}{b}(af)^{10}(uf)^3
 +(8192+54176+99566)u+2a+3(ba)^{16}+3u+2^{-679}.
\]

The exact fraction for \(1-G-D\) is approximately 0.9102557693559198. I proved \(G<8974429/10^8\) and \(\Pr[P_{a,w}=1]\ge1-G-D>9102557/10^7\). Publication here means returning the proof variant at index zero. The test ignores the contents of the proof. The result concerns the first attempt from a fresh start, with no claim about the conditional distribution of a later attempt after rejection or the joint law of all eight attempts.

## Exact campaign arithmetic

I recomputed the fractions in [P13-numbers.txt](lean/P13-numbers.txt). The decimal entries below are rounded. The last column is the negative binary logarithm of the listed quantity.

| Quantity at the requested campaign size | Value | Negative log |
|---|---:|---:|
| Private derivation, \(nC\) | 1.434929627468625e-40 | 132.356144 |
| Sampling, \(nL\) | 2.791696911106839e-61 | 201.156471 |
| Proved subtotal | 1.434929627468625e-40 | 132.356144 |
| Remaining allowance | 2.795242914308856e-39 | 128.072222 |
| Lower bound on the constant client's exposure charge | 5.072863664100962e-37 | 120.568539 |
| Lower bound on the P12 expression for this client | 5.074298593728431e-37 | 120.568131 |

The charge alone is at least 181.48 times the allowance. With \(k,p,q\) fixed, the largest \(n\) for the subtotal alone is 21,474,836. Adding the proved lower bound on exposure gives \(2.9383793889159234\cdot10^{-39}\) at 6,072 and \(2.9388633117401849\cdot10^{-39}\) at 6,073, on opposite sides of \(2^{-128}\). For every \(n\ge6073\), applying the prefix bound to the first 6,073 payments rules out a uniform P12 certificate. No sufficiency at 6,072 follows. The unconditional general upper bound available here is 1, or zero guaranteed bits. The actual campaign advantage and the largest secure payment count remain unknown.

## Remaining obligations

A campaign proof needs a different comparison of the observable laws. In particular, it must account for the joint distribution of previously hidden replies and disclosed paths when future queries are answered. Bounding every difference under the same future table cannot meet the allowance. I did not instantiate the masked prover as the four arithmetic functions. The remaining identities include the relation to a valid trace, balance and displacement, the claims and final certificate rounds, and the correspondence of the resulting proof bytes and oracle responses across retries. The publication-bit result holds even for the leaking functions.

Overall classical security above 128 bits without grinding also requires executable verifier correspondence and soundness, concrete geometry and parsing, spend semantics, hash collision accounting, extraction costs and refinement to the Rust and SBF artefacts. I made no change to the implementation or measurements of verification and settlement including pool operations in one transaction within 1,300,000 CU after proof staging.

## Evidence and reproduction

I worked on `v2-128-lean-p13` from `3accf3fb0ea` with the experimental overlay base unchanged at `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. The main results are in `ea4107aa683`, `d584a5ad6a1`, `e620e4a8383` and `e84b0e48948`. The [full Lean statements and axiom lists](lean/P13-statements.txt) are from [Audit.lean](lean/P13/Audit.lean) at `b08f1797920`. Across 235 named declarations the only dependencies reported by `#print axioms` were subsets of `propext`, `Classical.choice` and `Quot.sound`. Three declarations had no axiom dependency.

I compiled each changed file separately with Lean 4.32.0 using the existing dependency objects. I did not rebuild the imported closure or run a package replay. The [receipts](lean/P13-receipts.tsv) list the successful targets in compilation order, the commit containing each source, SHA-256, exit status, wall time, peak RSS in bytes, swaps and the union of the axiom lists per file. The audit row covers the entire list. Across 33 successful runs I measured 112.59 seconds in total, 4,078,125,056 bytes maximum RSS, zero swaps and exit status zero for every file.

Three earlier drafts reached the Lean memory limit. I separated retention from specialisation to the full schedule, isolated equality of the outside draws behind a symbolic lemma and separated the rank decision from replay over the concrete schedule. I kept the same memory cap. The totals above concern the final sources only. The earlier audit of 225 declarations is recorded at `eef9eef099b`. I extended the audit after adding the joint challenge result.

For reproduction, run each target from the receipts in the pinned Lean project with `ROOT` pointing to the repository's `docs/v2-128/lean`, `CACHE` to an object directory containing a `P13` subdirectory and `DEPS` to the existing P12 dependency objects. Set `NAME` to each file stem in order. Capture the last target's standard output for comparison with the statements file.

```sh
LEAN_PATH="$CACHE:$DEPS" LEAN_NUM_THREADS=1 /usr/bin/time -l lake env lean -j1 -M6144 \
  --root="$ROOT" -o "$CACHE/P13/$NAME.olean" "$ROOT/P13/$NAME.lean"
```

From `docs/v2-128`, check the recorded fractions, declaration coverage, receipts and [file hashes](lean/P13.sha256) with

```sh
python3 -B p13_check.py
shasum -a 256 -c lean/P13.sha256
```
