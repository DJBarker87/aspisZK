> **Referee note (lead, 20 Dec):** REFEREE-REFINE-3.md: the per-function arithmetic refinements and the 48 hash-order dispatch proofs PASS. The headline `emitted_accepts_v2` FAILS to compose with the soundness theorem: its geometry hypotheses require the unscaled leaf map and so contradict `Codes v2Geometry`, it assumes `QueryOrderAligned` (true for one of 21! orderings; false on real proofs), and it covers only the verifier's own call trace under assumed `TraceConditions`/`LeafInjective` rather than an adaptive attacker log. The forward direction is not established until a repair is refereed.

# Relating the V2 verifier to the Lean models

I proved agreement between parts of the [strict translation](EXTRACT.md) of the V2 verifier and the Lean models for arithmetic, binary authentication, transcript sampling and polynomial evaluation. For example, given a 480-byte final certificate and a canonical starting claim, I proved which coefficient encodings the verifier rejects and how it computes the final claim on success. The statements refer to applications of the emitted functions, with their return values and state changes.

## Field arithmetic and bytes

A canonical limb is a 32-bit word below $p = 2^{31}-1$. I interpret it in $M = \mathbb{Z}/p\mathbb{Z}$ and take five limbs as coefficients in increasing order of degree in $F = M[X]/(X^5-X-6)$. A pair of these vectors represents $a+bY$ in $G = F[Y]/(Y^2+1)$. For each addition, subtraction and multiplication on canonical inputs I proved that the emitted function returns successfully, that its output is canonical and that its value is the corresponding field operation. This form of the statement keeps the machine result available as the input of the next call.

I bounded the intermediate integer products and sums before reducing them modulo $p$. The two offsets in the multiplication over $G$ are $64p$ and $128p$. In the quintic inversion I verified the entries and application of both Frobenius matrices. For the first column of each matrix I used the identities $p+1=2^{31}$ and $p^2+2^{32}=2^{62}+1$. I could then cancel a nonzero power of the root and use three entries from the existing sequence of symbolic squarings. Multiplying by the other four conjugates gives a norm in the base field. The base inverse returns zero on zero, whereas the quintic inverse returns `ok none` in this case. The strict translation contains these two inverse functions at lines 2770 and 2794 of `AspisV2/Funs.lean`. I found no inverse function over $G$ in this translation.

For a four-byte array I proved the little-endian word formula and the rejection of values at least $p$. For arbitrary slices the quintic decoder requires 20 bytes and the decoder over $G$ requires 40, with every word canonical. The successful values agree with the [sequential field reads](lean/P9/Packet.lean) at offset zero. In the other direction I proved that encoding a canonical value gives the little-endian coordinates in the [model bases](lean/P6/Payload.lean).

## Binary paths and hash calls

I represent a hash event by the concatenated input bytes and the model digest of the 32 output bytes. The parent input is `[0x52,2]` followed by the two digests in left-to-right order. At each level the verifier visits increasing indices. Two successive indices with a common parent must be an even index and its successor. In this case the verifier already has both children. For a lone child it reads 32 bytes from the sibling area, placing that digest on the left if the child is on the right.

I proved the return values of the emitted [single](refine/SingleVerdict.lean) and [paired](refine/PairVerdict.lean) parent verifiers. I start with between one and 21 strictly increasing indices below $2^{21}$ and buffers containing the corresponding digests with their prefixes. The slot lengths agree, are multiples of 32 and allow the addition of 32 in the machine index type. For the single tree I can supply the same slice twice in the model. I also proved the [order test](refine/Order.lean) for arbitrary occupied prefixes of length at most 21.

I followed the two alternating buffers through all 21 levels. A short read gives a parse error after the preceding complete parent calls. Otherwise the verifier reaches one node at index zero. A root mismatch gives a Merkle error. With matching roots the verifier accepts exactly when the unused suffix of each active slot consists of zero bytes. For the paired check I proved that testing the bitwise disjunction of the two words for zero tests both words.

For every successful traversal I constructed the [layers](refine/Layers.lean) at all active indices and at their missing siblings. At level $n$, write $S$ for the active set and $s$ for the operation of changing the low bit. I proved that the verifier consumes exactly the digests at $s(S)\setminus S$ in increasing order. With the logged leaves at the specified locations, I derived the [merge and padded area](refine/Merge.lean) in [P10](lean/P10/Merkle.lean). This identifies the bytes used by the verifier even when two openings occupy the same folded location.

I proved the [three leaf inputs](refine/Leaves.lean) for each 928-byte opening at offset $12952+928j$, including the salts. In [the joint statement](refine/ThreeTrees.lean) I assume a permutation of the 21 rows and agreement of the prepared cells with the opening digests at their respective positions. The first two leaf hashes alternate in row order, followed by their paired parents, then the folded leaves and their parents. I derived all three merges in a common history and all three areas at offsets 32440, 43544 and 54648 with capacities 347, 347 and 307 digests. I keep repeated keys in the list and reverse the chronological order for the model, which stores the latest event first. I can prepend and append arbitrary surrounding histories.

## Transcript and queries

For an untagged row and payload shorter than $2^{32}$ bytes, I proved the absorption of the old state, the zero byte, the row number plus 160 modulo 256, the four-byte length and the payload, in that order. If $d$ is the absorbed digest, the ordinary output uses suffix `[1]` and the next state uses `[2]`. I proved agreement with one [sequential step](lean/P9/Wire.lean) given a matching frame, the script position and the ordered events.

I interpreted the digest as eight little-endian words and proved that the [ordinary sampler](refine/Reduction.lean) returns the base-$p$ digits of its residue modulo $p^5$, with the constant coefficient first. I used $2^{32}=2(p+1)$ to expand the word weights and bounded the accumulators and carries before reduction. This fixes the equivalence from the residue indices to $F$ used for the model draws. In $G$ the low and high halves use two such reductions in the given order.

For the [out-of-domain draws](refine/Simul.lean) I proved that each draw takes the first parameter outside the image of $M$ in $F$, with counters from 0 to 15. For such a parameter $t$ the denominator $1+t^2$ is nonzero and the returned point has coordinates $((1-t^2)/(1+t^2),2t/(1+t^2))$. Exhausting a draw or obtaining two equal points gives absence. On success the verifier hashes the suffix `[2,a,b,c]` with the three stopping counters. I proved the [partial reader result](refine/Outside.lean) from the probes through the first hit. For [row 27](refine/Row27.lean) I included the absorption, retries, counter digest and variant-two reseed, assuming the frame, counters, position and that ordered segment of the history.

For [row 30](refine/Affine.lean) the first affine weight is one. I proved that the other 29 weights come from 58 hashes with suffixes `[1,i,0]` and `[1,i,1]` for $1\leq i\leq29$. For [rows 32 and 33](refine/FoldPair.lean) the suffixes are `[1,0]` and `[1,1]`. In each case the state advances with `[2]`. I related these three schedules to [the sequential reader](refine/SpecialRows.lean) at the corresponding script positions.

For [row 34](refine/Queries.lean) I proved the return value and state of both nested query loops. Each line index is the low 21 bits of a little-endian word. The verifier keeps the first occurrence of each index and succeeds at 21 distinct indices. Fewer than 21 after all eight blocks gives a transcript error. If the 21st distinct index occurs at the last word of a block, the verifier advances one more block when available. I proved agreement with the [packed line scan](refine/LineScan.lean) for any probe supplying the issued prefix, with no assumption on the remaining probes.

## Folding and final coefficients

I proved the fused multiply-add operations in $F$ and $G$, including multiplication of a value in $G$ by a scalar in $F$. Given four canonical coefficients in order, the emitted cubic evaluation agrees with the [four-term fold](refine/Polynomial.lean).

Each final round reads two 40-byte coefficients $a,c$ in $G$. For an incoming claim $b$, I proved that the verifier evaluates $a+(b-2a-c)t+ct^2$ at the sampled challenge embedded in $G$. The sum of the evaluations at zero and one is $b$. The [six-round decoder](refine/Six.lean) stops with a parse error on the first malformed pair, before advancing the transcript for that pair. Otherwise it returns six canonical challenges and the final state, with 18 inputs in the reconstructed hash list. I proved that the [returned claim](refine/Running.lean) equals the [P9 recurrence](lean/P9/Rounds.lean) using the decoded [quadratics](lean/P9/Packet.lean) and those same challenges.

## Ordered SHA-256 requests

I kept a fixed function $H$ from byte lists to 32-byte arrays. For every slice list I assume [`SHA H`](refine/Hash.lean), which equates the result of `hashv` followed by `to_bytes` with $H$ on the concatenation. The emitted result type has no trace field. Two computations can have equal return values even when one discards a digest. I therefore defined the order of requests from the syntax of the pinned translation.

I used [histories.py](refine/histories.py) to specialise 48 definitions to `SolanaDigest`. There are 44 static digest expressions, including alternatives in branches. Both methods make one call to `hashv`. The only other direct caller in the file is in the pool adapter. I interpreted each digest expression as a request followed by a continuation that takes the answer. I retained the emitted order of binds, branches and loops. The generator checks uses of the digest argument, including the error conversions. I also [checked the body tokens](refine/check_histories.py) in both workspaces after restoring dictionary arguments and reversing the primitive substitutions. All 48 matched in order, ignoring whitespace and one explicit type annotation. I proved an erasure equality for each generated body against its emitted counterpart.

A [finite observation](refine/History.lean) either stops with a result, requests a digest or reaches the current loop depth. By [fixed point induction](refine/HistoryLoop.lean) I proved that for each nondiverging execution all sufficiently deep observations give the same ordered keys and the emitted result. This includes Rust errors and Aeneas failures. I define [`callsOf`](refine/Replay.lean) by that eventual list. The public statement, optional public slices, proof bytes and initial digest implementation are arguments of the verifier computation.

For the recording oracle I copied `Words` from [P5/Exchange](lean/P5/Exchange.lean) and `User` and `byteRun` from [P5/Packing](lean/P5/Packing.lean). At each step `onlineUser` uses the previous answers in chronological order to reach the next request. It has no argument for $H$ or for future answers. Given the tape with the value of $H$ at each successive key and an initial history whose lookups agree with $H$, I proved [`recorded_calls`](refine/RecordedCalls.lean). Each request adds one event, including repeated keys. The model stores the newest event first. In [`verifier_prefix`](refine/FreshAnswers.lean) I extended the equality to every prefix of the verifier requests. The tape need agree with $H$ only for fresh requests. The word consumed on a repeated request can be arbitrary.

In [`verifier_history`](refine/VerifierHistory.lean) I proved both equalities for `verify_unobserved_with_slices`. In [`trailing_recorded`](refine/Trailing.lean) I proved that a query iteration with 21 accepted indices and a block still available records both suffixes, first `[1]` and then `[2]`. The reader can use that history for `scanBlocks` even though the verifier needs no further index. This covers the discarded output in the [first audit](REFEREE-REFINE-1.md).

The third-pass results concern the syntax-directed interpretation. The token check is external to Lean. Erasure alone cannot certify completeness of the observations. I have no independent operational trace of Rust or of the SBF syscall. I have proved replay for the fixed-function tape. Relating this replay to the probability space of an entire oracle campaign remains open.

## Tagged records and the slice decoder

I proved the [tag and payload lengths](refine/TaggedShape.lean) for each row from 0 through 27. The [parser](refine/TaggedParse.lean) requires the specified total length, a one-byte tag and a four-byte little-endian payload length. It returns the bytes after this header or a semantic error. For the 8024-byte slice starting at proof offset 16 I proved the [record offsets](refine/RowOffset.lean) from the model cursor.

For rows 0 through 26 a header rejection precedes all three requests. After a valid header the first request contains the old state, zero, the row number plus 160 and the entire tagged record. The next two append 1 and 2 respectively to the absorbed digest. I proved [this order](refine/RowRead.lean) even when the subsequent payload check rejects. From [a successful read](refine/RowAgreement.lean) at the expected cursor I derived the next cursor, next state, reduced field sample and the required canonical words. Row 4 contains 32 unrestricted bytes. Row 16 uses the quintic decoder. On rows 17 through 26 I proved [rejection](refine/WideGuard.lean) if any of the 135 words is at least $p$. The high bit of the disjunction of a word and its wrapping successor is clear exactly for a canonical word.

For [`read_row_step`](refine/TaggedStep.lean) I used the three recorded events of one successful read with the absorption at script position zero. For `step_tagged` I allowed surrounding events and specified the corresponding position. I have yet to derive the script from the whole execution.

For a requested count $n$ with $20n$ representable as a machine index, I proved [`decode_iff`](refine/DecodeVerdict.lean). The emitted `decode_f_slice` succeeds exactly when the slice contains $20n$ bytes, every word is canonical and the vector reservation succeeds. A wrong length gives a semantic error before allocation. A Rust reservation error gives an allocation error. After successful reservation a noncanonical word gives a semantic error. I proved the [order of the writes](refine/DecodeLoop.lean) and [each output value](refine/DecodeData.lean) using the library definitions of chunking, enumeration and mutable indexing. For [row 27](refine/LastRecord.lean) I derived the 120 values and the absorption input from successful parsing and decoding of the specified record. The retry and reseed positions still require a link to the full history.

## Proof format at the verifier entry

I proved the [exact length and header test](refine/ParseShape.lean). A proof has 65,372 bytes. The first eight bytes encode `ASPIS5BG`, followed by 2 and seven zero bytes. For the [packed scan](refine/PackedGuard.lean) I proved that adding $2^{32}+1$ with wrapping and testing bits 31 and 63 of the disjunction with the original word accepts exactly two canonical limbs. This includes a possible carry between halves. I proved the [32-byte and eight-byte loops](refine/PackedLoops.lean) and their [composition](refine/ScanCanonical.lean) for lengths divisible by eight. All regions passed to these loops by the verifier satisfy that condition.

For a slice of at least 32,440 bytes I proved the result of [`canonical_scan_f5`](refine/ProofScan.lean). It checks the 2,080 bytes at offset 8,040 and the 2,800 bytes at offset 10,152. In each of 21 openings starting at $o=12952+928j$, the checks cover 672 bytes at $o$ and 160 bytes at $o+736$. They exclude the three 32-byte salts.

I copied `format` from [P9/Wire](lean/P9/Wire.lean), lines 37–40. In [`wire_pass`](refine/WireFormat.lean) I proved that the two emitted tests succeed exactly when `format` holds and the two regions before the openings contain canonical words. I proved [`verifier_format` and `reject_format`](refine/VerifierFormat.lean) at the entry point. Acceptance implies these conditions. If any fails, the verifier returns a parse error with no digest requests. Passing both checks permits the verifier to start preparation.

## Prepared arithmetic and the wide round

For a canonical multiplier $y$ in $F$ I proved that [preparation](refine/PrepBuild.lean) returns four reduced multiples by six and four reduced sums together with $y$. In each of five [dot products](refine/PrepDot.lean) I bounded the first three products and the last two separately. The verifier folds each partial sum at bit 31 before adding the folded values. I derived the coefficients of $xy$ using $X^5=X+6$. For canonical $x,w$ I proved that [both emitted operations](refine/PrepMultiply.lean) return canonical values representing $xy$ and $xy+w$. I also proved multiplication in $G$ by an embedded quintic and [addition and subtraction of a quintic and multiplication by a base scalar](refine/DecicScalars.lean).

For the [Horner loop](refine/PrepHorner.lean) I used a prepared multiplier of value $t$, a canonical accumulator of value $a$ and canonical coefficients $c_1,\ldots,c_{26}$. At entry index $1\leq j\leq27$, put $n=j-1$. I proved that the loop returns a canonical value representing
$$a t^n + \sum_{k=0}^{n-1} c_{k+1}t^k.$$
This statement leaves coefficient zero and the choice of the starting accumulator to the caller.

## Opening preparation and the three merges

I proved [a common row permutation](refine/FoldedRows.lean) for the paired and folded trees. The verifier packs an index $i$ and row number $j$ as $256i+j$. I followed the swaps in the [three passes](refine/KeyPasses.lean) with gaps 9, 4 and 1. After the fold each row has the same row number and index $\lfloor i/4\rfloor$.

I tracked each occupied cell through [all 21 iterations](refine/BufferReady.lean). A new index requires [writes](refine/FreshLeaves.lean) to the active buffers. When the current index equals the preceding one, the verifier recomputes the applicable digests. I proved [Merkle rejection](refine/DuplicateLeaves.lean) for a mismatch in either lane and preservation of the occupied cells on a match. I obtained [strict ordering](refine/Enforced.lean) of the occupied indices from the successful parent checks. This argument does not require a separate sorting theorem for arbitrary inputs.

In [`merged_openings`](refine/MergedOpenings.lean) I assumed `SHA H`, at least 64,472 bytes, agreement of the prepared query array with 21 given model lines and success of `merged_merkle_f5`. I derived both traversal reports, the three model merges at the permuted lines and all three padded areas. I used the [emitted slot addresses](refine/SlotLayout.lean) and the [occupied prefixes](refine/Binding.lean) to supply the earlier hypotheses on the buffers and leaves. The history here consists of the reconstructed leaf and parent calls with arbitrary events before and after. I address the location of this segment below.

## Fourth pass on the emitted verifier

### Execution and the observation list

I defined [execution](refine/Execution.lean) as a relation between a program, a chronological list of arguments to `hashv` and a result. Each argument is still a list of slices. At a digest step I require the equations for the actual host call and the subsequent conversion of its return value to bytes. At a bind I use the returned value in the continuation and concatenate the two lists. Failure in the first computation omits the continuation. At a loop I distinguish exit, continuation and failure. These rules use neither the observation list nor the oracle tape.

By induction on the derivation I proved agreement with all sufficiently deep observations, after concatenating the slices of each call separately. For the converse I used [fixed point induction](refine/ExecutionTotal.lean) on the Aeneas loop. Under `SHA H`, a finite execution with flattened list $L$ and result $r$ exists if and only if the emitted verifier returns $r$, $r$ differs from divergence and `callsOf` equals $L$. I proved [this statement](refine/Operational.lean) for `verify_unobserved_with_slices` and proved replay of every prefix under the earlier condition on fresh answers. Rust errors and Aeneas failures are included. A call whose answer is discarded still contributes one entry.

To obtain the program I [read the elaborated Lean definitions](refine/Reify.lean) of the 48 functions specialised to the concrete digest implementation. I checked the two dictionary methods before reducing their bodies and followed dependencies in the emitted namespace for terms classified as silent. I proved equality of the plans, including the observations, for [ordinary draws and final rounds](refine/HostRounds.lean), [single parents](refine/HostParents.lean), [paired parents](refine/HostPair.lean), [state](refine/HostState.lean), [sampling](refine/HostSampler.lean) and [the entry point](refine/HostVerifier.lean). The execution argument is independent of the earlier source token comparison. In the fourth pass I relied on the metaprogram for the translation of elaborated expressions to programs and the classification of silent operations. I address the comparison with explicit programs in the fifth pass below.

### Positions in a successful execution

In [`verifier_stages`](refine/Stages.lean) I proved an equivalence between host acceptance and the wire checks, successful preparation, [the intermediate tests](refine/Relations.lean), successful final checks and successful authentication. The intermediate tests include equality of the first two outputs of the line computation. Several predicates still refer to emitted functions. In [`accepted_log`](refine/AcceptedLog.lean) I split the list of a successful execution at those same stages.

For [row 34](refine/QueryJoin.lean) I derived the frame at byte 10,392, the absorption position as the length of the preceding list and the suffix pairs through the stopping block. I derived 21 distinct prepared indices. For probes agreeing through that block, the packed scan gives their set. The last new index can occur at word seven, in which case I included the next pair when a block remains. The sequential step requires the script to select that position and the stopping index to agree.

I used the resulting lines in [`accepted_openings`](refine/TreeSuffix.lean). I derived the length and line hypotheses of `merged_openings` from acceptance. The actual suffix consists of the paired tree calls followed by the folded tree calls. For the three merges and padded areas I used the same preceding list and the reconstructed suffix. I have yet to prove equality of those two suffixes, including the order of duplicate leaf checks and the interleaving of paired parent calls.

For the two folding rounds I proved [the decic reads](refine/ReadDecic.lean) and the [field value of the machine constant](refine/Quarter.lean) $536870912$. Multiplication by this constant divides by four, since $4\cdot536870912=p+1$. For incoming claim $b$ and first coefficient $a$, the verifier supplies $b/4-a$ at degree four. I used [`foldRound`](lean/P9/Packet.lean), copied into [FoldPolynomial](refine/FoldPolynomial.lean). I proved [both evaluations](refine/TwoFolds.lean) using the canonical scans at byte ranges $[9880,10120)$ and $[10152,10392)$. The second frame starts 32 bytes earlier with the folded root. The argument assumes canonical prepared challenges and starting claim.

Under these assumptions and canonicality of the query claim I identified [21 calls](refine/FinalLog.lean) between preparation and authentication. I proved [the encoding and decoding](refine/ClaimsBytes.lean) of the two claims in the 80 bytes of row 49. For [rows 49 through 55](refine/FinalPositions.lean) I proved successful sequential reading in the full history for any script with the corresponding positions. If $m$ earlier calls precede row 49, those positions are $m$ and $m+3+3j$ for $0\leq j<6$. The certificate starts at 64,472. The [loop argument](refine/SixLog.lean) also covers a parse failure before the next absorption.

I related the six challenges and the running claim to the same requests. Write $f$ for the final message evaluation, $a$ for the point weight, $q$ for the query weight and $\lambda$ for the draw on row 49. Given canonical outputs for those evaluations, I proved that the [last comparison](refine/LastComparison.lean) requires the running claim to equal $f(a+\iota(q\lambda))$, where $\iota$ embeds $F$ in $G$. I still need to identify the three evaluations with their model values.

### Payment arithmetic

I proved the [first nonlinear loop](refine/PoseidonLoop.lean) of `eval_full_24_f` for all 24 lanes. For canonical state $s$ and three canonical weights $a,b,c$ I obtained canonical outputs
$$
(s_j + a I_{2,j} + b F_{0,j} + c F_{2,j})^5.
$$
Here $I$ and $F$ denote the emitted initial and final constant tables, with entries embedded in the quintic field. I verified the [72 constants](refine/PoseidonLanes.lean), bounded each [sum of three products and a limb](refine/PoseidonArithmetic.lean) below $2^{64}$ and proved [the five coordinate reductions](refine/PoseidonDot.lean). This covers one loop within the payment computation. The other nonlinear and linear layers, the row selection and the complete payment constraints remain open.

### Allocation and library semantics

In [`VerifierReservations`](refine/Allocation.lean) I assumed successful `try_reserve_exact` on an empty quintic vector with unchanged contents at the following counts. The locations refer to the pinned `AspisV2/Funs.lean`.

| Caller | Count | Element bytes in total | Emitted lines |
| --- | ---: | ---: | --- |
| Row 27 decoder, four times 30 columns | 120 | 2,400 | 38500, 38597, 38797 |
| Equality table | 64 | 1,280 | 25758–25760 |
| Point weights | 60 | 1,200 | 27570–27572 |

For [`record_decoder`](refine/Allocation.lean) I used only the count 120. Under this premise successful parsing and decoding with the specified values is equivalent to a valid record header and 2,400 bytes of canonical words. I also derived the two table lengths under their respective reservations. Aeneas vectors have no capacity field. These premises concern the fallible reservations. They give no heap bound or guarantee for other allocations, including the scratch buffers, the geometry vectors and public encoding.

For the five [earlier definitions](refine/library.py) I used these Rust operations at the verifier types. Option branching continues with the value on `Some` and breaks with residual `None` on `None`. Conversion of that residual returns `None`, since the other case would require a value of `Never`. Two present options compare by the contained values, two absent options compare equal and mixed variants compare unequal. Slice-to-array equality requires equal lengths and pairwise equal elements. Inequality is its negation for the byte comparisons here.

In a separate [template overlay](refine/library4.py) I implemented four more operations. `Vec.as_slice` borrows the elements in order. `Slice.as_chunks` gives consecutive full arrays and the remaining suffix for a positive size, with a panic for zero. `Array.map` calls the mutable closure from left to right, passing its updated state to the next call. For `drop` I used success with no visible result for the scratch vector of arrays of five unsigned 64-bit integers. This abstracts away reclamation and is specific to a model without heap observations or element destructors. I checked [the verifier uses](refine/StdSemantics.lean), including the three widening closures, the six factors $2x-1$ given their additions and subtractions, and the three rows of 30 quintics from a slice of length 90. I retained `TryReserveError` and `Vec.try_reserve_exact` as opaque. The operational proofs above use the five earlier definitions. I recompiled them against all nine definitions in the fifth pass.

## Fifth pass on the emitted verifier

### Proved correspondence for the 48 digest functions

I wrote down the execution programs for [rounds](refine/ExplicitRounds.lean), [single parents](refine/ExplicitParents.lean), [paired parents](refine/ExplicitPair.lean), [state](refine/ExplicitState.lean), [sampling](refine/ExplicitSampler.lean) and [verification](refine/ExplicitVerifier.lean). In these definitions I use a typed bind, a loop, a digest request and a lift of a silent computation. Each of the 48 `exact_*` equalities compares the explicit term with the fourth-pass term at type `Program`, before running either term. Lean checks these equalities by definitional equality. In particular I retain the order, multiplicity and slice boundaries of requests even where the continuation ignores a result.

I then proved the semantics of each program against the emitted function. For any [handler](refine/Dispatch.lean) from a list of slices to a possibly failing or divergent result, I interpret both dictionary methods by that handler. I proved that interpreting the program gives the emitted function applied to this dictionary. The six groups of equations end with [the entry point](refine/DispatchVerifier.lean). With the host handler the dictionary is definitionally `sha`. Under `SHA H`, I proved in [`host_accepts`](refine/HostAcceptance.lean) that host success is equivalent to existence of a successful execution of the explicit program. The fourth-pass observation equalities therefore apply to the explicit terms. Neither the [renderer](refine/explicit.py) nor the [generation of the equations](refine/dispatch.py) supplies a proof premise.

For F1 and F2 of the [second audit](REFEREE-REFINE-2.md) I also tested the distinction at the emitted function itself. When the index array is already full and a block remains, I proved that the loop first asks for suffix 1 and then suffix 2. If the first returns a panic and the second would return an assertion failure, the result is the panic. Dropping the first call or reversing the pair would give the assertion failure. I proved [both equations](refine/FaultOrder.lean) without a SHA hypothesis. For a terminating run I proved [the first failure rule](refine/OracleVerifier.lean) for arbitrary assignments of errors to keys in the whole verifier.

This resolves the comparison with the specified programs and the two changes of order or omission in the audit. The emitted `Result` has no trace field. Repeating an identical request can be invisible even with a fallible stateless handler. For multiplicity I use the explicit program and its equality before interpretation. I have no theorem about the syntax of arbitrary Lean terms or the physical calls of a compiled Rust program. The classification of silent operations in the specified programs remains part of the model.

For an arbitrary initial trace and a tape of $n$ words I completed the resulting [online history](refine/Tape.lean) to a function $H$, using zero for missing keys. If the emitted verifier with this oracle does not diverge, write $K$ for its chronological request list. In [`verifier_tape`](refine/OracleVerifier.lean) I proved that removing the first $n-|K|$ entries of the newest-first log, with subtraction truncated at zero, leaves the history of the first $n$ requests of $K$ followed by the initial trace. The removed entries come from continuing the online user after the verifier stops. Here $H$ depends on the tape. I make no assumption of agreement with a previously fixed $H$ on fresh requests and derive no distributional or syscall result.

### Proved sequential reading on acceptance

In [`host_bytes`](refine/HostBytes.lean) I start with a typed public statement, optional public slices, proof bytes, host acceptance and `SHA H`. For supplied slices I assume lengths 316, 848 and 848. I proved successful [`parseProof`](refine/ParseRows.lean) for all 41 rows on the history of the same execution, with the encoded pair of claims and the actual public input. I used the header from [P5](lean/P5/Grammar.lean) and the row list and parser from [P9](lean/P9/Wire.lean) in the separate Lean 4.36 environment.

The first request consists of the header, 2,037 public bytes and 32 proof bytes starting at offset 16. Without supplied slices I derived successful execution of the [public encoder](refine/PrepPublic.lean). With supplied slices I proved [the byte order](refine/SuppliedRequest.lean) of the eight-byte identifier, payment, output lane, two little-endian 64-bit sequence numbers, live tree and afterstate. In [`input_agreement`](refine/HostBytes.lean) I obtained equality to the successful encoder output given [agreement of the three components](refine/PublicAgreement.lean). Length alone does not imply this agreement.

I followed [the tagged loop](refine/RowChain.lean) to cursor 5,619. The 120 decoded quintics start at 5,635. I identified [the same slice](refine/SemanticWindow.lean) in the simultaneous sampler, tracked [the retry counters and reseed](refine/OutsideRun.lean) and joined [the preparation rows](refine/JoinedRows.lean) to [the last seven rows](refine/AcceptedReader.lean). With $a,b,c$ in $0,\ldots,15$ the three retry counts and $s$ in $0,\ldots,7$ the stopping block, I obtained the following counts.

| Part | Digest requests |
| --- | ---: |
| Initialisation | 1 |
| Rows 0 to 26 | 81 |
| Row 27 | $6+a+b+c$ |
| Rows 30, 31, 32 and 33 | 60, 3, 4 and 4 |
| Row 34 | $1+2(s+1)$ |
| Row 35 | 3 |
| Rows 49 to 55 | 21 |

I proved [bounds of 186 and 245](refine/HostTranscript.lean) on the number of calls before authentication. The [script positions](refine/ScriptSlots.lean) use the same counters throughout. I could choose the previous digest, root and path fields arbitrarily for the sequential parse. I justify specific fields and producer links for `Recorded` in the sixth pass below. Its capacity of 246 concerns a list of positions, not the length of the whole history.

For authentication I proved [the order of the 63 leaf requests](refine/TreeRequests.lean) in this history. The first 42 alternate between the two trees, followed by the paired parents, 21 folded leaves including repeated locations, and the folded parents. I used the same permutation for the operational requests and the reconstructed merges in [`tracked_openings`](refine/JoinedOpenings.lean). I isolated [the actual parent runs](refine/ParentSuffix.lean) on the two adjacent slots from 32,440 to 54,648 with boundary 43,544, and on the slot from 54,648 to 64,472. In the sixth pass I identified the parent lists in these runs with the two reconstructed lists.

### Proved arithmetic

I proved [the scanner equation](refine/ScanAll.lean) for every length $n$. Acceptance requires $4\mid n$ and every complete word below $p$. When $n$ leaves remainder four modulo eight, I proved the last word test at offset $8\lfloor n/8\rfloor$ separately.

For each $j<30$ I proved [the Horner recurrence](refine/ColumnsRun.lean) with coefficients in increasing degree from entries $j,30+j,60+j,90+j$ of the decoded record followed by $j,30+j,60+j$ of the out-of-domain values. I proved canonicality of [the prepared claim](refine/PreparedCanonical.lean), [the challenges](refine/PreparedCoins.lean) and both claims used in row 49. I evaluated [the five reductions](refine/DenseFinish.lean) of each dense accumulator. Writing $u_i$ for the five paired outputs of the two halves, I proved that the [successful line comparison](refine/LineCubic.lean) identifies the first cubic result with $u_4$ and that the returned right side is $u_0+u_1 y+u_2 y^2+u_3 y^3$ for the second challenge $y$. I still need to relate the accumulators to the geometric sums.

### Proved external rounds of width-24 Poseidon2

In [`eval_leading_refines` and `eval_full_refines`](refine/ExternalVerified.lean) I proved success and the values of all six packed outputs of the two emitted functions for canonical input lanes and weights. I used the [definitions of the external rounds](refine/ExternalModel.lean) from [P6](lean/P6/Poseidon.lean) and [P8](lean/P8/Poseidon.lean). I checked all 192 entries of the two external tables against [the eight model rows](lean/P6/Parameters.lean).

For the leading computation I proved [addition in the first 14 lanes](refine/LeadingRate.lean), with the other ten unchanged. After an external linear layer I obtained [two rounds](refine/LeadingRounds.lean) with initial constants 0 and 1. For the full computation the three weights represent $l(1),l(9),l(10)$. At offsets $d=0,1$ I obtained the weighted sum of rows $2+d,4+d,6+d$ respectively with these weights, followed by the fifth power and the external linear layer. I proved the [second nonlinear loop](refine/FullSecond.lean) using the same weighted arithmetic as for the first.

In a four-lane group $(a,b,c,d)$ the first mixed value is $2a+3b+c+d$. I proved [the other three cyclic rows](refine/MixRows.lean) and followed the writes [over five limbs](refine/MixInner.lean) and [six groups](refine/MixAll.lean). The upper bounds on each unsigned limb before reduction are $7p$ within a group, $42p$ for a sum over groups and $49p$ for their sum at the [final reduction](refine/MixFinish.lean). For packing I reduced the coefficients of $a+Xb+X^2c+X^3d$ using $X^5=X+6$ in [`pack_four`](refine/PackFour.lean) and proved [the six group reads](refine/PackGroups.lean) by the Aeneas specification of `core.array.from_fn`. This discharges both `Linear24` and `Packing24` in the round equations. In the sixth pass I used these two results in the joint residual calculation.

## Sixth pass

### One execution history for the parser and the three trees

In [`host_window`](refine/HostWindow.lean) I assumed `SHA H`, a successful return from `verify_unobserved_with_slices` and, when the caller supplies public slices, lengths 316, 848 and 848. I obtained the ordered requests of the explicit execution, a permutation of 21 positions and a recorded script. On the same history I proved all three opening merges, the three sibling areas and a successful parse of all 41 rows. I used the actual 2,037 public bytes and the two encoded claims. The public input has the same [caller agreement condition](refine/HostBytes.lean) as in the fifth pass.

I write $K$ for the list of concatenated request bytes in call order. In `history H K` the newest request comes first. I proved the following decomposition of $K$ in [`accepted_exact_log`](refine/HostOpenings.lean).

| Consecutive part | Order or length |
| --- | --- |
| Transcript before authentication | 186 to 245 requests |
| Paired leaves | 21 pairs, first tree then second |
| Paired parents | First tree then second at each parent, over 21 levels |
| Folded leaves | 21 requests, including repeated locations |
| Folded parents | One request at each parent, over 21 levels |

I kept the [leaf calls and the occupied buffer prefix](refine/LeafInvariant.lean) together when a repeated location required an equality check. For a lone child in the paired traversal I followed the [two sibling reads and two requests](refine/ParentSteps.lean) at the same cursor. In [`parent_agreement`](refine/ParentAgreement.lean) I proved equality of the entire list of parent inputs with the list in the traversal report. In [`exact_openings`](refine/ExactOpenings.lean) I applied the earlier merge argument to those lists. These are equalities of ordered lists, including multiplicity.

### Recorded positions and coin requests

In [`recorded_parse`](refine/RecordedParse.lean) I chose the first occurrence of each state-producing input and proved the predecessor links and clock inequalities. I proved coverage for every required stage and index. The length is at most $1+41+41+1+7=91$. I counted the initial request, the absorptions, one advance per row, the reseed and up to seven additional scan advances. The model permits 246 entries. The selected inputs agree with those of the original parse even when an input occurs more than once. I proved [minimality of the selected position](refine/ScriptProducer.lean) for every required coordinate. In [`recorded_roots`](refine/RecordedRoots.lean) I identified the root bytes of copy, theta and the second fold with the 32-byte slices at offsets 16, 73 and 10,120.

For a producer position and a slot, I proved [a necessary and sufficient condition](refine/ProbePrefix.lean) for a probe to return $d$. Split the requests into a prefix, one input $x$ and the remaining requests. The prefix must contain no occurrence of $x$. Applying `locate` to its history and `slot` to the suffix of $x$ after byte 32 must give that producer and slot, with no earlier request routed there. Then $d$ is the value of $H(x)$. I proved [uniqueness](refine/ProbeRead.lean) directly from the assignment rule. Only the prefix before authentication is needed for this test. I proved that [every parent request has length 66](refine/DrawWindow.lean) and [every leaf request has length 194 or 546](refine/OpeningWindow.lean). No such input can have a squeeze suffix of one to three bytes.

I used new [clock declarations](refine/ClockExcerpt.lean) and [probe declarations](refine/ProbeRead.lean) from the model, with $p^5$ for the field cardinality and the count projection of [the V2 schedule](lean/P4/Schedule.lean) for slot indices. I have not compiled these results against the full soundness imports. I have not proved that every required probe has a matching request.

### Width-24 Poseidon2 payment equations

I checked [all 22 internal constants](refine/InternalConstants.lean) against [P6](lean/P6/Parameters.lean). For three and four products I proved [the weighted sums](refine/ShortDot.lean) over the quintic field. The unsigned bound before folding the sum of four products is $4(p-1)^2 < 2^{64}$. For [the internal linear layer](refine/InternalLinear.lean) I summed all 24 lanes limb by limb. If $y$ is the state after replacing lane zero by $(u+c)^5$ and $S$ is the sum of its lanes, the output in lane zero is $S-2y_0$ and the output in lane $i>0$ is $S+2^{i-1}y_i$. I used $26p$ as an upper bound in the first calculation with the offset $2p$, and $(24+2^{22})p$ in the other 23 calculations.

In [`eval_double_refines`](refine/DoubleRound.lean) I used the new lane zero as the input of the second round. In [`eval_quad_refines`](refine/QuadRound.lean) I used the supplied words at positions 24, 25 and 26 and packed their differences from the three intermediate lane-zero values. I proved the [dense product accumulation](refine/DensePush.lean) with a per-limb bound of $137438953408n$ after $n$ products whenever the successive bounds fit in 64 bits.

For canonical openings, block weight and local selector entries 0 through 10, I proved in [`payment_poseidon`](refine/PoseidonPayment.lean) that the emitted `evaluate_poseidon24_quad_f` succeeds and returns seven canonical values equal to [the P8 equations](lean/P8/Poseidon.lean). The [first six values](refine/ResidualStep.lean) use the same packed target in each of four differences. The seventh uses the packed auxiliary differences. I have not derived the selector inputs from the payment point or proved the other payment constraints.

## Seventh pass

### Ordered coin reads and top-level forward acceptance

In the first part of the seventh pass (commits `6e5981e1160` through `e546eb02394`), the branch established successful [`Online.readCoins`](refine/ReadReservations.lean) across all 15 stages, including out-of-domain retries and query-scan stopping counts, together with [`emitted_reads`](refine/OrderedReader.lean) and the conditional top-level forward theorem [`emitted_accepts`](refine/Forward.lean) against the ported Lean 4.36 models `P4` through `P10`.

In the continuation recorded here, I discharged the non-arithmetic obligations and the majority of the algebraic sub-obligations of `RefinementSteps` against the pinned translation `AspisV2/Funs.lean` (SHA-256 `d43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1`, ELF `86bd5702`), and combined them into a single top-level forward theorem [`emitted_accepts_v2`](refine/TopForward.lean).

### Wire roots, leaf consistency and checked geometry

In [`wire_roots`](refine/WireRoots.lean) I discharged `WireRoots b r`, matching the three Merkle roots consumed by `merged_merkle_f5` to proof offsets 16, 73 and 10,120. The first two come from `PreparedF5W24_from_proof_with_slices`, and the folded root comes from [`folded_root`](refine/GeometryCells.lean).

In [`source_leaves`](refine/LeavesMatch.lean) I proved the existence of a model leaf map satisfying `LeavesAt (bytes b.val) r.lines leaves` under the trace-level collision-freeness hypothesis `LeafInjective`, which states that distinct authenticated leaf inputs do not share a SHA-256 digest.

For the query geometry and inverse hints, I refined `CM31.mul` and proved outer-product factorisations for the precomputed fast-domain tables in [`DomainMul`](refine/DomainMul.lean). I verified all 1,024 entries of `TABLE_B` in [`tableB_refines`](refine/DomainTableB.lean) and all 2,048 entries of `TABLE_A` in [`tableA_refines`](refine/DomainTableA.lean) via 16-by-64 and 32-by-64 factored row and column checks without `native_decide`. In [`fibre_point_refines` and `line_node_refines`](refine/DomainPoint.lean) I proved that the emitted 11-bit index decomposition matches `Domain.factored` and `Domain.node`. In [`checked_geometry_refines` and `source_geometry`](refine/CheckedGeometry.lean), building on [`hint_word`](refine/HintWord.lean) and [`accepted_cells`](refine/GeometryCells.lean), I refined `checked_geometry_f5`, discharging `hints (bytes b.val) r.lines` and proving `GeoValues`, which gives canonicality and exact field values for all 21 rows of five quintic inverses and all 21 folded line nodes `line_z`.

### Concrete coin packing, absorbed digests and first-claim commutation

In [`v2Packing`](refine/V2Packing.lean) I constructed the concrete coin packing matching the verifier's reduction order across all 15 `Test` stages and proved [`v2Packing_query`](refine/V2Packing.lean). In [`CoinDeterminism`](refine/CoinDeterminism.lean) I proved injectivity of `absF` on canonical quintics, uniqueness of parameters on the circle outside the base field, determinism of absorbed digests for a fixed trace and stopping counts, and exact probe-value equalities for ordinary, fold and affine stages.

In [`coins_from_absorbed`](refine/CoinValues.lean) and [`emitted_reads_coins`](refine/AbsorbedMatch.lean) I linked every absorbed digest in the recorded script (rows 27, 30, 31, 32, 33, 35, 49 and 50 through 55) directly to the emitted SHA-256 requests in `PrepPhases` and `LastRun`. This discharges out-of-domain point distinctness (`Arithmetic.outside`), the two fold challenges (`FoldInputs.u` and `FoldInputs.v`), the final batch coin (`FinalInputs.batch`) and all six final-round challenges (`FinalInputs.rounds`) under `D.e = algebraMap F G`.

In [`FirstClaim`](refine/FirstClaim.lean) I refined loops 1 and 2 of `batch_parts_and_horner_g_commuted` via dense-dot accumulation and proved finite-sum commutation between column-first Horner evaluation and row-first affine batching. Combined with `SourceCoins` and `boundBody` on rows 27, 30 and 31, [`source_fold_inputs`](refine/FirstClaim.lean) discharges `FoldInputs` in full.

### Final equality tables and final message evaluation

In [`FinalMessage`](refine/FinalMessage.lean) I refined `equality_tables_f5` (both the three four-element digit tables and the 64-element multilinear equality table) under `Reservation 64#usize`, and refined both 64-step dense-dot loops of `final_message_at_g`. By proving [`cube_evaluate_eq_sum`](refine/FinalMessage.lean) for `Cube.evaluate`, [`source_final_message`](refine/FinalMessage.lean) discharges canonicality of `v.f` and the final-message evaluation equation `FinalInputs.message`.

### Discharged line, coset and query-weight equations

In the second round of the seventh-pass continuation (after merging the `128-bit` Lean 4.36.0-rc2 port and verifying that all pass-7 modules import `lean436` directly with no excerpts), I discharged the line and coset equations (`LineInputs`) and the query-weight half of `finalWeight` across six new modules.

- [`ProjectedRefine`](refine/ProjectedRefine.lean) refines `f5w24_weights.powers_f` (`powers_f_refines`), `projected_f5` (`projected_f5_refines`, `CircleProjOK`, `LineProjOK`), `quarter_f` and `source_rho_powers`, proving that `proj.circle` holds `(1/4) * rho^i` scaled by `(1, y_i⁻¹, x_i⁻¹, x_i⁻¹ y_i⁻¹)` and `proj.line` holds `(1/4) * rho^i` scaled by `(1, z_i⁻¹)`.
- [`LaneValsRefine`](refine/LaneValsRefine.lean) proves the byte-offset constants (`c1_leaf_bytes_ok`, `c2_leaf_bytes_ok`, `folded_leaf_bytes_ok`, `opening_bytes_ok`, `openings_bytes_ok`, `folded_off_ok`) and refines `lane_vals_f` (`lane_vals_f_refines`) for the four-lane Hadamard transform over 21 openings accumulated in seven groups of three with Mersenne folding.
- [`ExtColRefine`](refine/ExtColRefine.lean) refines `ext_col_vals_f` (`ext_col_vals_f_refines`) for the three quintic columns (`D`, `H1`, `H2`), reducing nine-limb polynomial products modulo `x^5 = x + 6`.
- [`JointBaseRefine`](refine/JointBaseRefine.lean) exports `DenseVal`, `dense_init`, `dense_step` and `dense_done` and refines `joint_base_g` (`joint_base_g_refines`), combining column `0`, the 26 base columns `1..26` via `lane_vals_f`, and the three extension columns `27..29` via `ext_col_vals_f` into the four canonical decic coefficients of the circle fibre polynomial.
- [`LineSumsRefine`](refine/LineSumsRefine.lean) refines `line_sums_half_g` (`line_sums_half_g_refines`) for both decic halves (`half_idx ∈ {0, 1}`) and proves [`source_line_inputs`](refine/LineSumsRefine.lean), discharging `LineInputs D layout a b r` under concrete instantiation predicates `GeometryLineMatch D`, `LayoutOpeningMatch layout` and the query-order alignment predicate `QueryOrderAligned D a r`.
- [`QueryWeightRefine`](refine/QueryWeightRefine.lean) refines `query_weight_mle_pairs_f5` (`query_weight_mle_pairs_refines`), proves linearity of `Cube.evaluate` and its closed form on 6-bit monomial product tables (`cube_evaluate_bitProd`), and proves [`source_query_weight`](refine/QueryWeightRefine.lean) and `lastWeight_eval_split`. Under `Reservation 64#usize` and the library-semantics boundary `ArrayMapWiden` (discharged under `FunsExternal.lean` in `StdSemantics.three_maps`), `CanonF v.q` holds unconditionally; under `QueryBasisMatch D` and `QueryOrderAligned D a r`, `Cube.evaluate 6 (IOP.query ...) (lastPoint ...) = algebraMap F G (absF v.q)`.

### Discharged folded-weight and semantic running-value equations

In the third round of the seventh-pass continuation, I discharged the remaining folded-weight half of `finalWeight` and the entire 27-row semantic sumcheck loop (`wide_round_f5`, `Observed.read_rows` and `Observed.read_state_f5_with_slices`), removing the `RemainingArithmetic` structure from [`TopForward`](refine/TopForward.lean) and reducing the single open arithmetic obligation to the pure function `terminal_f5w24`.

- [`FoldedWeightMath`](refine/FoldedWeightMath.lean) refines `powers_g`, `double_x_f`, `xor12_point_f`, `successor_point_f`, `PointWeightsF5W24.new`, `inactive_groups_f` and `accum_inactive_and_mask_f`, proving that the 60-entry out-of-domain point table holds the exact circle evaluations and inactive-group weights over `Fin 1024`. It defines the model instantiation predicate `CircleBasisMatch D` for `D.circle` and the standard-library boundary `ArrayMapFactor` (discharged under `FunsExternal.lean` in `StdSemantics.factors_map`).
- [`RowSamples`](refine/RowSamples.lean) tracks all 27 iterations of `Observed.read_rows` (`row_body_updates`, `read_rows_samples`), extracts `StateRows` from `PreparedF5W24_from_proof_with_slices` (`prep_has_state_rows`), aligns absorbed digests across the first 27 rows (`early_absorbed_match`), and derives canonicality and model equality for the ten masked-sumcheck coordinates (`source_masked_coins`) and the out-of-domain circle point (`source_ood_onCircle`).
- [`FoldedWeightRefine`](refine/FoldedWeightRefine.lean) refines all three loops and the dense decic accumulator of `PointWeightsF5W24.at_table_g` (`at_table_g_refines`), evaluates `Cube.evaluate 6` on the folded table (`cube_evaluate_folded_eq`), and proves [`source_folded_weight`](refine/FoldedWeightRefine.lean), discharging `foldedWeight` completely under `CircleBasisMatch D`, `Reservation 60#usize`, `Reservation 64#usize`, `SliceContents` and `ArrayMapFactor`.
- [`SemanticRunningRefine`](refine/SemanticRunningRefine.lean) refines `wide_round_f5` (`wide_round_f5_refines`) against `IOP.Sequential.restore (sem ...)` by combining `PrepHorner.horner_wide`, `PoseidonArithmetic.reduce_twice`, `FieldRead.field_read` and `WideGuard.wide_invalid`, tracks the running accumulator across all 27 rows (`read_rows_running`), extracts the `claims`, `alpha`, `wide`, `termVal`, `mask`, `eta` and `running == mask + eta * termVal` state from `Observed.read_state_f5_with_slices` (`state_rows_terminal`, `prep_has_state_terminal`), and proves [`source_semantic_running`](refine/SemanticRunningRefine.lean). That theorem connects all 17 `wide` coins (`equality`, `mu`, `eta`, `theta` and `copy`), all ten `point_alpha` coins, and all 120 decoded row-27 values (under `SliceAsChunks`, discharged under `FunsExternal.lean` in `StdSemantics.chunk_rows`) to `Online.attempt` and `(messages D layout a).answers`, leaving only `TerminalSpec` on the pure function `terminal_f5w24`.

### Discharged terminal evaluation (`terminal_f5w24`)

In the fourth round of the seventh-pass continuation, I discharged the remaining `TerminalSpec` hypothesis completely across five new refinement modules and wired `terminal_f5w24_refines` directly into [`TopForward`](refine/TopForward.lean). Every pure-function arithmetic obligation of `verify_unobserved_with_slices` is now proved internally with zero `sorry`.

- [`SelectorsRefine`](refine/SelectorsRefine.lean) refines `lift_m31`, `pack_base4`, `ScalarDot`, `expand`, `Selectors24.boxed_at_point`, `Selectors24.row`, `terminal_f5w24_loop0` (`poseidon_block_refines`), `Selectors24.active` and `equality_value_24`. It also defines the caller-input boundary `StatementMatch pub s`, which relates the typed `PairForestTerminalStatement24` fields (`payment`, `next_pair_index`, `next_root`, `frontier` and `next_frontier`) to the canonical `Payment.Statement` fields, mirroring `PublicMatch`.
- [`PoseidonQuadRefine`](refine/PoseidonQuadRefine.lean) refines the width-24 Poseidon2 quadratic evaluator (`eval_full_24_f`, `eval_leading_24_f`, `eval_double_24_f`, `eval_quad_24_f` and `evaluate_poseidon24_quad_f`) against `Payment.evaluatePoseidon24Quad`, proving canonicality and exact field equality across all seven packed outputs.
- [`SemanticPackedRefine`](refine/SemanticPackedRefine.lean) refines `add_preweighted`, `add_preweighted_shared`, `bounded_append_carry`, `add_schedule_lanes_24`, `add_path_lanes_24`, `reconstruct_10_24`, `add_value_lanes_24`, `add_occupancy_lanes_24`, `add_public_digest_lanes_24` and `semantic_packed_24` against the 24 packed payment constraint lanes `∑ r : Fin 1024, Payment.selector x r * Payment.pack (Payment.payment s r ...) g` for both `PrivateTransfer` and `Withdrawal` statements.
- [`CopyPairRefine`](refine/CopyPairRefine.lean) refines `red_u64`, `link_weight_24`, `copy_residual_24`, `pattern_values_windowed_24`, the 133-link static tables (`COPY_LINKS_24`, `GL_*`, `GPL_*`, `TAG_*` against `Payment.edges`), the three accumulation and reduction loops and `evaluate_pair_with_selectors_24` against `Payment.activeAt` and `Payment.helperAt`.
- [`TerminalRefine`](refine/TerminalRefine.lean) refines the claim-array slicing (`try_from` and `unwrap`), `z_rand` construction (`core.array.from_fn`), both Horner evaluation loops (`terminal_f5w24_loop1`, `terminal_f5w24_loop2`) and the degree-32 polynomial evaluation `Polynomial.ofFn 33 (Payment.atPoint ...)`, proving `terminal_f5w24_refines : TerminalSpec ...` under `StatementMatch pub pay.toStatement`.

### Model-vs-verifier finding: query ordering in `Sound/Decision.lean`

Inspecting `Sound/Decision.lean` alongside `TranscriptF5.queries`, `projected_f5`, `joint_base_g`, `line_sums_half_g` and `query_weight_mle_pairs_f5` exposed a concrete specification mismatch in how the 21 sampled queries are ordered when weighted by `1, rho, ..., rho^20`. In `Sound/Decision.lean` (`order`, `index`, `residual`), the model enumerates the unordered 21-element `Finset` via noncomputable `Fintype.equivFinOfCardEq`. In `AspisV2/Funs.lean`, the emitted Rust verifier retains the 21 accepted query indices in transcript scan order `r.lines : Fin 21 → Line₁` and weights both residuals and query weights by `rho^i` in scan order. By `QueryOrder.lean`, the two sequences are related by a permutation `perm : Fin 21 ≃ Fin 21`, so the degree-20 Schwartz-Zippel soundness bound is mathematically unchanged for any ordering fixed before `rho` is drawn, yet the polynomial evaluations in `left`, `queryClaim` and `query` disagree whenever `perm ≠ Equiv.refl`. I isolated this specification gap as the explicit hypothesis `QueryOrderAligned D a r` (`∀ i : Fin 21, IOP.index D m a.w i = r.lines i`) in `emitted_accepts_v2`. Closing it without a hypothesis requires parameterising `Sound/Decision.lean` (or `order`) by an explicit ordering or matching the verifier's scan order.

### Top-level forward theorem and hypothesis classification

Theorem [`emitted_accepts_v2`](refine/TopForward.lean) states that whenever `verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())`, the verifier executes with an ordered SHA-256 call history `ps` and the strict sequential model verifier `Online.accepted` with packing `v2Packing D` accepts the same proof bytes and ordered oracle history. In [`final_evidence_canon`](refine/TopForward.lean) I also retained canonicality of the six final-round draws directly from `final_rounds`, so no separate canonicality hypothesis on `v.qs` is needed. Every remaining hypothesis of `emitted_accepts_v2` falls into one of two classes: execution/instantiation boundaries and the single model-vs-verifier query-order specification alignment.

| Hypothesis or premise | Classification | Status and scope |
| --- | --- | --- |
| `h : SHA H` | Boundary | Interprets `solana_sha256_hasher.hashv` followed by `to_bytes` as a deterministic function `H` on concatenated bytes. |
| `hGeoD : GeometryLineMatch D` | Boundary (model instantiation) | Instantiates the abstract soundness-model maps `D.b`, `D.e`, `D.inv₀` and `D.inv₁` with the concrete tower maps and circle/line inverse transforms. |
| `hBasis : QueryBasisMatch D` | Boundary (model instantiation) | Instantiates `Payment.basisWeight D.last (D.nodes.z j)` with the concrete 6-bit iterated-doubling monomial table. |
| `hCircle : CircleBasisMatch D` | Boundary (model instantiation) | Instantiates `Payment.basisWeight D.circle (D.nodes.z j)` with the concrete 10-bit circle out-of-domain factor weight. |
| `hLay : LayoutOpeningMatch layout` | Boundary (model instantiation) | Instantiates the abstract leaf decoders `layout.c1`, `layout.c2` and `layout.fold` with the concrete byte layout of `openingsAt`. |
| `inputs : PublicMatch pub o (publicBytes pay env)` | Boundary | Equates caller-supplied public slices or typed public encoding with `publicBytes pay env`. |
| `hStmt : StatementMatch pub pay.toStatement` | Boundary | Equates the canonical `M31` and `U64` fields of the caller-supplied `PairForestTerminalStatement24` with `pay.toStatement`. |
| `alloc : ∀ n, n.val ∈ [120, 64, 60] → Reservation n` | Boundary | Allocation semantics for `Vec::try_reserve_exact` on empty quintic vectors at the three exact capacities. |
| `hSlice : SliceContents` | Boundary | Standard-library `Vec.as_slice` semantics, proved by `rfl` in `StdSemantics.slice_contents` under the nine-definition `FunsExternal.lean` and carried explicitly under the five-definition `online` template. |
| `hMap : ArrayMapWiden` | Boundary | Standard-library `core.array.Array.map` widening semantics for the three `U32 → U64` closures in `query_weight_mle_pairs_f5`, proved in `StdSemantics.three_maps` under `FunsExternal.lean`. |
| `hMapF : ArrayMapFactor` | Boundary | Standard-library `core.array.Array.map` semantics for the 10-element `Quintic → Decic` closure in `PointWeightsF5W24.at_table_g`, proved in `StdSemantics.factors_map` under `FunsExternal.lean`. |
| `hChunks : SliceAsChunks` | Boundary | Standard-library `core.slice.Slice.as_chunks` semantics for splitting the 90-element quintic slice into three 30-element rows in `read_state_f5_with_slices`, proved in `StdSemantics.chunk_rows` under `FunsExternal.lean`. |
| `trace : TraceConditions ...` | Boundary | Random-oracle trace discipline (disjoint state keys, causal freshness ordering and uncontested probes). |
| `hLeaf : LeafInjective ...` | Boundary | Collision-freeness of SHA-256 among authenticated Merkle leaves in the trace. |
| Compiled SBF execution, deployment-ID reads and account writes | Boundary (external to Lean) | Rust/LLVM lowering to ELF `86bd5702`, Aeneas MIR translation to `AspisV2/Funs.lean` (`d43f8547`), configured program IDs and Solana runtime account effects. |
| `hQueryOrder` (`QueryOrderAligned`) | Specification alignment | Aligns `Sound/Decision.lean`'s noncomputable `enumSet` ordering of the 21 queries with the verifier's transcript scan order `r.lines` (see finding above). |

## Opaque boundaries

For the original translation I retained the explicit hypotheses [`OptionLaws`](refine/Pair.lean) and [`RootLaw`](refine/Root.lean) where needed. In a separate workspace I [implemented five declarations](refine/library.py) of the emitted external template and recompiled the same verifier source. Unconstrained external declarations alone do not imply their intended laws. For the fifth pass I also used the four definitions in the second overlay.

| External items | Treatment in this refinement |
| --- | --- |
| `solana_hash.Hash`, `hashv`, `Hash.to_bytes` | I assume `SHA H` for the host and use the ordered interpretation above. The Solana syscall requires a separate argument. |
| Option `branch`, `from_residual` and equality | I used `Option.ok_or`, the library result operations and comparison of the present values. I proved [the laws](refine/LibraryLaws.lean) including equality for optional 64-bit indices. |
| Slice-to-array `eq` and `ne` | I applied the library slice comparison to the array as a slice. I proved both byte-list comparisons for arbitrary lengths and [specialised the parent checks and simultaneous sampler](refine/LibraryUse.lean) without the option or comparison premises. |
| `r1_pool_adapter_w24.registry_program_id`, `r1_pool_adapter_w24.pool_program_id`, `r1_pool_adapter.registry_program_id`, `r1_pool_adapter.pool_program_id` | The field and reader models do not select deployment IDs. Each read needs the configured public key. |
| `r1_pool_adapter.write_lamports`, `r1_pool_adapter.write_zero_data` | The model here has no account writes. Both effects need an account-state specification. |
| SDK `Pubkey`, its equality, construction, address derivations, byte conversion and reference, loader ID, clock, three account reads or borrows, logging, return data and two program-error conversions | Outside the proved operations. These require SDK semantics for the instruction and settlement. |
| Standard library `IntoIter`, `RefCell`, `Ref`, `Utf8Error`, `TryReserveError`, `Rc`, iteration and map, dereference, both iterator searches, drop, result error test, slice chunks, UTF-8 conversion and three vector operations | In the [combined audit](refine/LibraryAudit.lean) the remaining library declarations for the verifier are `TryReserveError`, `Vec.try_reserve_exact`, `Vec.as_slice`, `Array.map`, `Slice.as_chunks` and `core.mem.drop`. After the [four further definitions](refine/StdSemantics.lean) only the first two remain for the verifier. I kept reservation success explicit in the decoder equivalence. |

## Remaining obligations

Target not yet established.

**Intended final theorem, open in both directions.** Fix the public statement and envelope, the public and proof bytes, the geometry, packing, layout and a single interpretation of SHA-256. Require valid public decoding and agreement between the caller's slices and the typed encoding. For each ordered request history of the emitted execution, success on these bytes should be equivalent to the existence of an attempt satisfying [`Online.accepted`](lean/P10/Sequential.lean) on the same bytes and history, with the actual claims, leaves, permutation and stopping counts. For the reverse implication the model attempt must use the verifier's request schedule, including repeats. Allowing an arbitrary longer oracle log would change the statement.

For the forward implication, [`emitted_accepts_v2`](refine/TopForward.lean) derives `Online.accepted` on the same proof bytes and ordered oracle history with concrete packing `v2Packing D`, discharging `readCoins` (including retries and scan stops), `WireRoots`, `LeavesAt` (under `LeafInjective`), checked geometry and inverse hints (`GeoValues` and `hints`), out-of-domain distinctness, `FoldInputs`, the line and coset equations (`LineInputs` via `source_line_inputs`), final-message evaluation (`FinalInputs.batch`, `FinalInputs.rounds`, `CanonG v.f` and `FinalInputs.message`), both halves of `finalWeight` (query-weight evaluation via `source_query_weight` and folded-weight evaluation via `source_folded_weight`), the 27-row semantic running-value loop and `running == mask + eta * val` check (`source_semantic_running`), and the complete `terminal_f5w24` evaluation (`terminal_f5w24_refines` across selectors, `equality_value_24`, width-24 Poseidon2, all 24 packed semantic constraint lanes and the 133-link copy argument). No open pure-function arithmetic proof obligation remains for the forward direction; only the `QueryOrderAligned` specification mismatch between `Sound/Decision.lean`'s `enumSet` order and the verifier's scan order remains alongside the declared caller-input and execution boundaries. For the reverse direction I must still derive successful emitted execution from model acceptance, accounting for every rejection test. In [`byteOracle`](lean/P10/Sequential.lean) the conclusion is a bound on the probability of a failure event under additional hypotheses.

The execution boundaries are the fixed SHA-256 interpretation and syscall (`SHA H`), trace and leaf collision-freeness (`TraceConditions`, `LeafInjective`), correspondence of the extracted functions to compiled SBF execution, Rust semantics of the template definitions (`SliceContents` and `try_reserve_exact` on empty quintic vectors for 120, 64 and 60 elements), and the SDK operations listed above. For settlement I must relate each deployment-ID read to the configured public key and specify the account reads, borrows, lamport writes and data writes, including their behaviour on failure.

The objective is more than 128 bits of classical security without grinding and at most 1,300,000 CU for verification and pool settlement in one transaction after staging. The [design of record](V2-RECORD.md) and [privacy analysis](ZK128.md) give the wider obligations. They include the concrete binding and shared-oracle campaign bounds, extraction, prover correspondence and fresh entropy, correspondence between the overlay and SBF execution, and the account effects and cost of the whole transaction.

## Reuse of the released proofs

I used the [V1 verifier refinement](../../proofs/soundness/verifier-and-pool/refine) and [prover arithmetic](../../proofs/prover-rust/field-arithmetic) at `1b85fbcc301`. I ported the 64-bit zero test from `AspisMerklePaddingWord` into [the padding argument](refine/PaddingWord.lean) and the three machine-index lemmas from `AspisParserScalar` into [the leaf reads](refine/LeafBytes.lean). I adapted the live-prefix and alternating-buffer arguments from `AspisMerkleLevelLoop` and `AspisMerklePingPong`, the sibling ordering from [the binary multiproof](../../proofs/foundations/core/BinMultiproof.lean) and the scan invariant from `AspisDigQueryScan`. I used the V1 scalar and Mersenne reduction arguments and the pattern of proving machine bounds before field identities from the client arithmetic. For V2 I derived the quintic and decic products, fused operations and digest carries separately.

In the third pass I adapted the homogeneous slice comparison argument from `AspisMerkleArrayEquality.lean` to the byte slices in [LibraryLaws](refine/LibraryLaws.lean). I used the wrapping multiplication argument from `AspisParserScalar.lean` for the [record sizes](refine/TaggedShape.lean). Both V1 files are in `proofs/soundness/verifier-and-pool/refine` at the same pin. I also checked `AspisSemanticPoseidonTransport`, `AspisSemanticPackedWindow` and `AspisPaymentConcrete`. Their V1 transport and constraint arguments require a separate instantiation for the width-24 arithmetic and the new field tower. In `proofs/end-to-end` on `e2e-sound` at `6635ac3c7ef` I examined the pool ledger refinement and Theorems A5 and B6. I have not transferred their settlement or honest-execution assumptions into the verifier argument.

For the fourth pass I adapted `state_poseidon_pow5_refines` from `AspisSemanticPoseidonArithmetic.lean` and `state_full_nonlinear_step` and `state_full_nonlinear_loop` from `AspisSemanticPoseidonFullRound.lean` at `1b85fbcc301`. I changed the array width from 16 to 24, replaced QM31 by the quintic field and proved the weighted constant calculation separately. I used the distinction between counted operations and erased results in `AspisMerkleCounting` and `AspisMerkleCountedRefine` when separating execution and observation. For the reservations I adapted the form of the exact allocation hypothesis in Theorem B6 on `e2e-sound`. The counts here come from the V2 callers.

For the fifth pass I used the separation of the counted traversal from its result in `AspisMerkleCountedRefine` for the leaf and parent runs. I reused the V1 word decoding argument from `AspisCodecWord` through [`chunk_val`](refine/Decode.lean) for the last four bytes, and the V2 adaptation of the Mersenne reduction argument in [`reduce_twice`](refine/PoseidonArithmetic.lean) for the dense accumulators. I compared the bounds with `proofs/prover-rust/field-arithmetic/ClientM31MulRefine.lean` and checked `BinMultiproof`, `AspisMerkleLevelLoop`, `AspisSemanticPoseidonFullRound` and `AspisPaymentConcrete` at `1b85fbcc301`. I generalised the induction in `state_full_nonlinear_loop` to a [variable prefix of 24 lanes](refine/LaneLoop.lean) and used the composition in `state_full_round_refines` for [both full rounds](refine/ExternalRound.lean). I derived the lazy linear and four-lane packing equations from the V2 emission. I did not assume the pool ledger refinement, A5 or B6 from `e2e-sound`.

For the seventh pass I ported the `CM31.mul` refinement structure from `AspisCM31MulRefine.lean` into [`DomainMul`](refine/DomainMul.lean), the bitwise mask, shift, division and remainder index lemmas from `AspisGeometryIndices.lean` (widened to 11 bits) into [`DomainPoint`](refine/DomainPoint.lean), the outer-product table verification pattern from `AspisGeometryTables.lean` and `AspisGeometryFastDomain.lean` into [`DomainTableB`](refine/DomainTableB.lean) and [`DomainTableA`](refine/DomainTableA.lean), and the leaf collision-freeness pattern from `AspisCollisionLeaves.lean` into [`LeavesMatch`](refine/LeavesMatch.lean), all from `proofs/soundness/verifier-and-pool/refine` at `1b85fbcc301`.

For the sixth pass I adapted the relation between a counted run and its return value in `AspisMerkleCountedRefine.lean` and the live-prefix induction in `AspisMerkleLevelLoop.lean` at `1b85fbcc301`. I tracked the V2 request bytes at each step of [the traversal](refine/ParentTraversal.lean). I adapted the composition in `state_internal_round_refines` from `AspisSemanticPoseidonInternalRound.lean` at that pin to [the quintic round](refine/InternalRound.lean). I used the V1 order of arithmetic arguments in `ClientM31MulRefine.lean`, proving the bounds on integer operations before the field identities. I derived the four weighted residuals and the packed auxiliary term from the emitted V2 code. The V1 payment and settlement theorems do not supply these equations.

## Toolchain and measurements

I used Lean 4.36.0-rc2 for both the translated verifier and the first
soundness modules. The version and compiler commit in the header of the
compiled verifier agree with the [extraction record](EXTRACT.md). I checked
the four source hashes against the strict translation in
[lean.sha256](extract/lean.sha256). The existing Aeneas build has a Mathlib
cache for the same compiler, so I compiled the selected modules from source without
changing the translation or rebuilding Mathlib. The 4.32.0 model objects and
the 4.36.0 ArkLib objects require separate compilation before use here.

| Component | Revision or SHA-256 |
| --- | --- |
| Lean 4.36.0-rc2 | `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a` |
| Mathlib | `9d581dfff2e41de989072ea63abf3daf69311520` |
| Aeneas Lean library | `0d21a9ec7bbbb110110cacc14464a47fd71c8705` |
| Aeneas.olean | `1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608` |
| AspisV2/Funs.olean | `a82417e5277349e1bd2e72f870d51389a646363268d72d9860fed31ab5506d0c` |
| AspisV2/Funs.lean | `d43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1` |
| Rust base | `43efee80665356da7e07ca4cbb9617f7f1f01cbc` |
| Refinement sources and receipts on `v2-128-refine` | `f1079277ce71b8df70951f42a9c86bd4c06c8544` |
| Second-pass sources and receipts on `v2-128-refine2` | `d081ab284e22ed19511ae2b4253fcdd77e49a33f` |
| Run table SHA-256 | `ca325eb5a728f98de48ad06063863b1e8487549b1253e1d489ca4ccbe51ed193` |
| Axiom table SHA-256 | `90fa04f60681b483d747bfa8ac033ef5c0d8bbfd85d246e8d58ed2d2340b398f` |

For V2 I used [a source overlay](refine/port.py) on four field modules and copied selected declarations from the oracle, grammar, path, payload, script, packet, wire and prefix modules into a separate workspace. I also checked the additional copied declarations against their sources, including the line packing, exclusion set, sampler, opening slices and polynomial definitions. For the subtype of values outside a set I made the type parameter explicit. These copies share the original names. A full port will need to replace them with imports of the original modules before combining the arguments. I did not compile all of P1–P11 or ArkLib.

The first compilation of the original `Sound/Field.lean` (SHA-256 `d12f7d973e95a5b78ec5994b6c5f33ce96f5053183da10fc05304dde931019c1`) reached the Lean memory limit at `card_f`. It exited with status 1 after 27.95 seconds at 7,168,592 KiB peak RSS and zero swaps, before the axiom audit. In the copy I proved the cardinality of a residue ring for a variable modulus and used congruence for exponentiation. The statement is unchanged. With the same cap the file compiled in 1.73 seconds at 3,111,692 KiB peak RSS.

For the second pass I used a separate workspace with the same compiler and cached dependencies. I compared the source digests with the first pass and checked the native library and verifier object digests. I recompiled the strengthened query step, its dependent boundary file and the combined import. I compiled each new source separately. Each invocation used a separate systemd scope with a 6 GiB high threshold, an 8 GiB maximum, swap disabled and one Lean worker. I ran no Rust build or simulation and made no new CU measurement.

| Measured successful checks | Targets | Sum of wall times | Largest peak RSS | Swaps |
| --- | ---: | ---: | ---: | ---: |
| Reused first-pass receipts | 36 | 64.88 s | 3,651,868 KiB | 0 |
| Second pass, including the combined import | 70 | 117.82 s | 3,855,248 KiB | 0 |
| First two passes, [run table](refine/runs.tsv) | 106 | 182.70 s | 3,855,248 KiB | 0 |

The totals count one successful check of each listed source. For the first two passes the [axiom table](refine/axioms.tsv) covers 394 distinct public refinement theorems, including 197 additions, together with the selected model results and repeated checks in the [combined import](refine/Audit.lean). I checked the private word lemma through its use in the audited byte conversion. Apart from the seven emitted external declarations in the first three rows of the boundary table, I found only `propext`, `Classical.choice` and `Quot.sound`. I added no axioms. Some sources produced style and deprecation warnings.

Three intermediate proofs reached the Lean memory limit. I split each proof before checking its replacement at the same cap. Each failed run had exit status 1, zero swaps and no valid axiom audit.

| Failed target | Source SHA-256 | Wall time | Peak RSS in KiB | Replacement |
| --- | --- | ---: | ---: | --- |
| `RetryLoop.lean` | `a5090886f857d41be252071a1a9a3ea0fcc76e2584a2febac8cd078c9a65f59e` | 20.33 s | 7,168,696 | Prove first success for a variable stream, then specialise it in `Outside.lean`. |
| `Row27.lean` | `dea519d9ce64f27870a3def8093ddfa914a3c6093e8ca22e324fbc6efd43b416` | 27.66 s | 7,168,820 | Prove the retry guard and state transition on abstract digests in `Read27.lean`. |
| `SpecialRows.lean` | `a5e4dd1d9c445828015b1569fdde9669f0dc3496d267ee7bcff73d5f47e71493` | 28.73 s | 7,168,576 | Separate the general reader and affine guard in `ReadSpecial.lean` from the concrete lists. |

### Third pass

I used the same pinned dependencies in two isolated object directories. In the first I checked the history against the original emission. In the second I recompiled the external template, verifier and affected imports with five library implementations. The [history audit](refine/history-axioms.tsv) has 85 entries and the [library audit](refine/library-axioms.tsv) has 643, including repeated checks. Counting each public `V2.Refine` theorem name once across all three passes gives 665 names, of which 271 are new in this pass. The original and instantiated versions of the same theorem count once. I added no axioms.

| Measured successful checks | Targets | Sum of wall times | Largest peak RSS | Swaps |
| --- | ---: | ---: | ---: | ---: |
| [History with the original template](refine/history-runs.tsv) | 59 | 161.87 s | 4,397,808 KiB | 0 |
| [Library instantiation and dependent checks](refine/library-runs.tsv) | 209 | 476.12 s | 4,406,912 KiB | 0 |

I compiled each source with the same single-worker scope and memory limits as in the second pass. One intermediate version of `Trailing.lean` (SHA-256 `b99202e05c86ba60cce99fdbca5f0ca7a25073f2c4fa159477e84a4856ba6dad`) reached the Lean memory limit in `trailing_recorded`. It exited with status 1 after 29.79 s at 7,168,776 KiB peak RSS and zero swaps, without a valid axiom audit. I proved replay for two arbitrary keys in `recorded_pair` and the scan for abstract digests in `scan_pair` before specialising them. The replacement compiled with status 0 in 1.55 s at 3,705,008 KiB and zero swaps. I made no Rust or SBF change and no new CU measurement.

An intermediate `DuplicateLeaves.lean` (SHA-256 `9604de5b4054f67766d0186b4c889018e0fbae3f6141adc6fd5248851a90c75d`) reached 200,000 heartbeats in `pair_duplicate`. The check exited with status 1 after 10.43 s at 3,707,864 KiB peak RSS and zero swaps, without an audit of that theorem. I separated the two comparisons and specified the intermediate digest. At the same cap the replacement compiled with status 0 in 1.56 s at 3,725,968 KiB and zero swaps. In the [combined import](refine/OpeningAudit.lean) I checked that `merged_openings` depends only on the three SHA declarations and the three ordinary Lean axioms listed above.

| Component | Revision or SHA-256 |
| --- | --- |
| History sources and receipts | `b46738eb667` |
| Library implementation | `eac9f7089f8` |
| Tagged records, wide scan and final decoder | `3d9bce73bf4`, `5e536301a4c`, `a1fba623755` |
| Packed scanner and wire format | `abf6eda3f8b`, `c0c61a45b6d`, `b9b828a1feb` |
| Replay prefixes and token comparison | `9e1cdeb7f57`, `3a1d763c863` |
| Combined audits and library receipts | `2f90b72b5b0`, `0aa19203c61` |
| Prepared products, Horner loop and scalar operations | `63584e0bc93`, `e6024cc4c1d`, `3c0af82c222` |
| Key permutation and occupied buffers | `5702a0926ba`, `8d9a5088a2f`, `6c595279ab6` |
| Parent reports, merged openings and audit | `bea041ade14`, `d79767dfead`, `06183f1184a` |
| History runs | `f1a132daa7ae474cb7263f745da0201f648c3f402e2805ac2f881ef5844b8603` |
| History axioms | `1698d4b4e2b8590a3de7352003fb06a7140368f19592a823be97ee233cee8959` |
| Instantiated `AspisV2/FunsExternal.lean` | `ba86a34a4948ed7fda35c96a69ba1240c9ac4a52692f5894ad236b4a70b7e29e` |
| Recompiled `AspisV2/Funs.olean` | `26c7791428059d948d7bb9709cd37b7cacca27737d5325528f008483d6923c0d` |
| Library runs | `839853b9989b5335dc657257efe76e914a6e0e364c65cc70bbaf9ffde921efba` |
| Library axioms | `8d2578a87c6abb048d6f10175a5bf442f0a26bcc16125a3188c70c67e59b4001` |

### Reproducing a focused check

Start in `docs/v2-128` on the Linux build host. Use absolute paths for the strict verifier output of [emit_v2.sh](extract/emit_v2.sh) in `EMISSION` and a new directory in `WORK`. Export `AENEAS_LEAN` for the populated native `backends/lean` cache and `LEAN_BIN_DIR` for the directory containing the pinned Lean and Lake binaries.

```bash
set -euo pipefail
V2=$PWD
mkdir "$WORK"
mkdir "$WORK/src" "$WORK/lib"
cp -R "$EMISSION/src/AspisV2" "$WORK/src/"
cp -R "$EMISSION/lib/AspisV2" "$WORK/lib/"
awk '$2 ~ /^strict13\/raw\// {
  sub(/^strict13\/raw\//,"",$2)
  sub(/_Template.lean$/,".lean",$2)
  print $1 "  " $2
}' extract/lean.sha256 | (cd "$WORK/src" && sha256sum --check -)
python3 -B lean/Sound/quintic_certificate.py --check
python3 -B refine/port.py "$WORK/src"
cp refine/*.lean "$WORK/src/"
cd "$WORK"
awk 'NR>1 {print $6 "  src/" $1}' "$V2/refine/runs.tsv" | sha256sum --check -
bash "$V2/refine/check.sh" Sound/Field
```

The first column of the run table is in dependency order. For a further check pass the module path without `.lean` to the same script after compiling its imports. With all targets present, `python3 -B "$V2/refine/evidence.py" .` collects the two tables from the per-file logs and checks the source digests and axiom lists.

For the third pass start in `WORK` with the previous dependencies available. Use the original template for the first check. The following commands generate the observation modules, check the source hashes against the receipts and compile each target separately. In the second workspace I reused only the emitted type objects and independent model objects. The two evidence scripts reject a missing audit, a source digest mismatch, a failed target or an unlisted axiom.

```bash
python3 -B "$V2/refine/histories.py" src
check_table() {
  local table="$V2/refine/$1-runs.tsv"
  awk 'NR>1 {print $6 "  src/" $1}' "$table" | sha256sum --check -
  mapfile -t targets < <(awk 'NR>1 {sub(/[.]lean$/,"",$1);print $1}' "$table")
  bash "$V2/refine/check.sh" "${targets[@]}"
}
python3 -B "$V2/refine/check_histories.py" src
check_table history
python3 -B "$V2/refine/history_evidence.py" .
mkdir -p std/lib/AspisV2
cp -R src std/
cp lib/AspisV2/Types*.olean* std/lib/AspisV2/
cp -R lib/Sound std/lib/
cp lib/{Model,Cells,ScanModel}.olean* std/lib/
cd std
python3 -B "$V2/refine/library.py" src
check_table library
python3 -B "$V2/refine/library_evidence.py" .
```

### Fourth-pass measurements

I used source revision `782d9b2989c8fe770f2e6d1e5c1f125803f070c1` and the compiler and caches listed above. I verified the source digests for all 209 entries in the third-pass library table and reused its compiled dependencies. I ran each new check separately with the same 6 GiB high threshold, 8 GiB maximum, zero swap allowance and one Lean worker. The times below sum the successful invocations in the tables.

| Configuration | Checks | Exit | Wall time | Largest peak RSS | Swaps | Axiom reports |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Five definitions](refine/operational-runs.tsv) | 61 | 0 | 129.76 s | 5,093,376 KiB | 0 | [182](refine/operational-axioms.tsv) |
| [Nine definitions](refine/std4-runs.tsv) | 3 | 0 | 68.14 s | 4,197,608 KiB | 0 | [11](refine/std4-axioms.tsv) |

I added 146 theorems in the first configuration and nine in the second. The reports include earlier arithmetic results compiled with the five definitions and two checks of verifier definitions. Apart from `propext`, `Classical.choice` and `Quot.sound`, I found only the three hash declarations and the six library declarations in the earlier audit. In the separate run with nine definitions only the two reservation declarations and the three hash declarations remained for the specialised verifier. I added no axioms. I ran no Rust or SBF build and made no new CU measurement.

I stopped an intermediate combined comparison (source SHA-256 `a89bcb257af15985b5e228afbfa113f0881a58042e73462b7ed3fb19e626473f`, exit 143, 59.89 s, 4,940,476 KiB, zero swaps) and split the comparison by function group with explicit plan laws. In `OrdinaryPosition.lean` (SHA-256 `7051aaa04e84095edf5719c52078575f80ad7f5d317166b27821559d5fd20853`, exit 1, 31.95 s, 7,168,692 KiB, zero swaps) I reached the kernel memory limit. Neither attempt yielded a valid audit. I kept the reversed history in the same form as the lookup lemmas during simplification. The replacement compiled in 1.51 s at 3,740,120 KiB with the same limits.

| Fourth-pass artifact | SHA-256 |
| --- | --- |
| Operational runs | `f4572cb0c342323591dd2769e180f1af2de09032d9793ccdd012fde9e34b85a1` |
| Operational axioms | `ec55fdb68bc883fac5fea6b21fb6a59a01ff9c9737aeb643156638df9e1f4ca2` |
| Nine-definition runs | `fa7f68bef3f58a6813f0db3d6f668350d5923a93780d7fd9583019cdc3fa6db5` |
| Nine-definition axioms | `96a69bd7e4a4beb3ad60ba140997141cc3cf9b1b2e29c28d56fd2cec5cc74148` |
| Nine-definition `AspisV2/FunsExternal.lean` | `85c5228cd0f162fb8d6776dfd987ba3da97436faf6a0a536e7dfa7dce01f2633` |
| Nine-definition `AspisV2/Funs.olean` | `cd5fa0dce3da465b0f5fafe8f0748a5fa42f417b88e0dd8c41c312c03972ae3b` |

For the fourth pass start with a fresh copy of the third-pass `std` workspace, without the earlier logs. Use the same `check_table` function. For a single target with compiled dependencies use, for example, `bash "$V2/refine/check.sh" AcceptedLog`. To reproduce both sets of checks and [validate their receipts](refine/operational_evidence.py), run the following commands.

```bash
cp "$V2"/refine/*.lean src/
check_table operational
mkdir -p std4/src std4/lib/AspisV2
cp -R src/AspisV2 std4/src/
cp src/StdSemantics.lean std4/src/
cp lib/AspisV2/Types*.olean* std4/lib/AspisV2/
(
  cd std4
  python3 -B "$V2/refine/library4.py" src
  check_table std4
)
python3 -B "$V2/refine/operational_evidence.py" .
```

### Fifth-pass measurements

I checked source revision `e08047461daecfade6203509fea706260fd93818` with the nine library definitions and the same pinned tools and cache. I reused the three fourth-pass checks in `std4` and the model dependencies. I recompiled 207 targets from the earlier library table and 61 operational targets against the changed library. I also checked nine earlier modules including `Trailing` and `Row27`, and 93 new Lean files. I ran one single-file check per scope, with one worker, a 6 GiB high threshold, an 8 GiB maximum and no swap allowance.

| Measured quantity | Result |
| --- | ---: |
| [Successful checks](refine/integrated-runs.tsv) | 370 of 370, exit 0 |
| Sum of successful wall times | 811.87 s |
| Largest peak RSS, `HostVerifier.lean` | 5,022,796 KiB |
| Swaps | 0 |
| [Axiom reports](refine/integrated-axioms.tsv) | 1,133 for 1,101 distinct declarations |

For `host_bytes` and across the audit I found only `propext`, `Classical.choice`, `Quot.sound`, the three host hash declarations and the two reservation declarations. I added no axioms. I made no estimate or measurement of CU and ran no Rust build, SBF build or simulation.

I reached the 200,000 heartbeat limit in intermediate checks. For `AbsorbRun.lean` (SHA-256 `980c703dff215d2dc564b1310c3755efec96980cea0577e52c0b28257b2148d0`, exit 1, 6.19 s, 3,660,320 KiB, zero swaps) I separated three mutable slice equations from the simplification. The replacement took 1.68 s. For `ExplicitState.lean` (SHA-256 `40e1445a04e8ff25499f0804db08946d3ab714b0b05f74d0392dfc5a0cc6f9e1`, exit 1, 22.46 s, 3,658,904 KiB, zero swaps) I used the earlier local allowance of 1,500,000 heartbeats for the three large definitions. The replacement took 59.96 s. During the payment checks I also reached the heartbeat limit when inferring the lane map in `LeadingRate.lean` and comparing nested array updates in `MixStep.lean`. I specified the map explicitly and simplified each read from an unchanged row before comparing the arrays. These two checks then took 1.89 s and 1.88 s. I kept the resource limits unchanged.

| Fifth-pass artifact | SHA-256 |
| --- | --- |
| Integrated runs | `8a0cca15f530bcfd6507013442d559428a21c91db5a5304d73a4e36a2d0a0a4c` |
| Integrated axioms | `b8ef865d965299ac0f74070e37987da493805654e074b6c594ec5feae798439c` |

To reproduce the checks from the fourth-pass `std` directory, retain the generated observation sources, the `std4` objects and the `check_table` function above. The two rendering commands are optional for the checked-in files. Use the [audit](refine/integrated_evidence.py) to compare the earlier source hashes, the checked-in Lean files and the new receipts.

```bash
python3 -B "$V2/refine/explicit.py" < src/AspisV2/Funs.lean
python3 -B "$V2/refine/dispatch.py"
cp "$V2"/refine/*.lean src/
cp src/*.lean std4/src/
cp -R src/Sound std4/src/
cp -R lib/Sound std4/lib/
cp lib/{Model,Cells,ScanModel}.olean* std4/lib/
(cd std4 && check_table integrated)
python3 -B "$V2/refine/integrated_evidence.py" std4
```

### Sixth-pass measurements

I checked source revision `568e2a872e8616231e840c39ad8a59b0ed71c097` with the fifth-pass library and compiler. I reused the compiled dependencies in a separate workspace. I checked each new source with one Lean worker in a separate scope with a 6 GiB high threshold, an 8 GiB maximum and swap disabled.

| Measured quantity | Result |
| --- | ---: |
| [Single-file checks](refine/acceptance-runs.tsv) | 54 of 54, exit 0 |
| Sum of successful wall times | 141.35 s |
| Largest peak RSS, `ParentSteps.lean` | 4,239,788 KiB |
| Swaps | 0 |
| [Axiom reports](refine/acceptance-axioms.tsv) | 127 distinct declarations |

For `host_window` I found `propext`, `Classical.choice`, `Quot.sound`, the three host hash declarations and the two reservation declarations. For `payment_poseidon` I found only the three logical axioms. I added no axioms. I ran no Rust or SBF build, simulation or full manifest replay. I made no CU measurement or estimate.

Two intermediate checks reached the 200,000 heartbeat limit while comparing nested writes. For `InternalSum.lean` (SHA-256 `c8d1acb5322858ff84e17c00dba88171891b31fa57531ca70af1c23dfd1b32b7`, exit 1, 12.04 s, 3,711,204 KiB, zero swaps) I proved explicit lemmas for untouched limbs and the result of five writes. The replacement took 2.42 s. For `DotPush.lean` (SHA-256 `ee2314e6e2f4d161af4f4e145516dd788f1547f5d96969c5f7dd28e74a23894b`, exit 1, 12.48 s, 3,712,976 KiB, zero swaps) I separated the stored row from the conditional fold. The replacement took 2.56 s. I kept the resource limits unchanged.

| Sixth-pass artifact | SHA-256 |
| --- | --- |
| Acceptance runs | `746c91b353a7317bc1d129fc8f89986b50f6e9184c965630e4d20a4a48373e31` |
| Acceptance axioms | `ab559cda54fe97bcebe56128aedd139f2bac2ddbbbd729fc88d0b2e61c4754f7` |

To reproduce these checks, start in a copy of the populated fifth-pass `std4` workspace with the same environment and the `check_table` function above. The [receipt check](refine/acceptance_evidence.py) compares the reused source hashes and the new files, checks import order and requires an axiom report for every new theorem.

```bash
while read -r file; do
  cp "$V2/refine/$file" "src/$file"
done < <(awk 'NR>1 {print $1}' "$V2/refine/acceptance-runs.tsv")
check_table acceptance
python3 -B "$V2/refine/acceptance_evidence.py" .
```

### Seventh-pass continuation measurements

I compiled the 16 seventh-pass continuation modules (`HintWord.lean` and `GeometryCells.lean` from WIP commit `a7588204298` plus the 14 new modules `WireRoots.lean` through `TopForward.lean`) on `BUILD_HOST` with Lean `4.36.0-rc2`, Aeneas `0d21a9ec` (`Aeneas.olean` SHA-256 `1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608`) and the pinned `AspisV2/Funs.lean` (SHA-256 `d43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1`) against the compiled `P4` through `P10` model library. Each single-file check ran with `-j1 -M7000 -DElab.async=false` inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`.

| Measured quantity | Result |
| --- | ---: |
| [Single-file checks](refine/pass7-cont-runs.tsv) | 16 of 16, exit 0 |
| Sum of successful wall times | 60.02 s |
| Largest peak RSS, `FirstClaim.lean` | 4,310,052 KiB |
| Swaps | 0 |
| [Axiom reports](refine/pass7-cont-axioms.tsv) | 103 declarations |

Across all 103 axiom reports I found no `sorryAx`, no `Lean.ofReduceBool` and no new axioms. Pure arithmetic, domain-table, packing and commutation theorems depend only on `propext`, `Classical.choice` and `Quot.sound` (and `propext` alone for the raw table-check witnesses). For `emitted_accepts_v2` in `TopForward.lean` (wall time 4.02 s, peak RSS 4,225,892 KiB, 0 swaps) the axioms are `propext`, `Classical.choice`, `Quot.sound`, the three host hash declarations (`solana_hash.Hash`, `solana_sha256_hasher.hashv`, `solana_hash.Hash.to_bytes`), the two reservation declarations (`alloc.collections.TryReserveError`, `alloc.vec.Vec.try_reserve_exact`) and the four standard-library declarations of the five-definition `online` template (`core.mem.drop`, `alloc.vec.Vec.as_slice`, `core.array.Array.map`, `core.slice.Slice.as_chunks`). I ran no Rust or SBF build, simulation or full manifest replay, and made no CU measurement or estimate.

| Seventh-pass continuation artifact | SHA-256 |
| --- | --- |
| Continuation runs (`pass7-cont-runs.tsv`, header normalised for `pin_check.sh`) | `21d5471b4eb508b3abf29262e1915862f2c6659b9295f47da3335fc790543660` |
| Continuation axioms (`pass7-cont-axioms.tsv`) | `286be31a07525ef5fe3d7759533e56bb1d0ea3e0ab054093ec3164fff044fc79` |

### Seventh-pass continuation round 2 measurements

After merging the `128-bit` Lean 4.36.0-rc2 port (`lean436`), I compiled the six new refinement modules (`ProjectedRefine.lean`, `LaneValsRefine.lean`, `ExtColRefine.lean`, `JointBaseRefine.lean`, `LineSumsRefine.lean`, `QueryWeightRefine.lean`) and the updated `TopForward.lean` in a fresh sibling workspace on `BUILD_HOST` with Lean `4.36.0-rc2`, Aeneas `0d21a9ec` (`Aeneas.olean` SHA-256 `1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608`) and the pinned `AspisV2/Funs.lean` (SHA-256 `d43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1`). Each single-file check ran with `-j1 -M7000 -DElab.async=false` inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`.

| Measured quantity | Result |
| --- | ---: |
| [Single-file checks](refine/pass7-r2-runs.tsv) | 7 of 7, exit 0 |
| Sum of successful wall times | 69.86 s |
| Largest peak RSS, `LaneValsRefine.lean` | 4,552,536 KiB |
| Swaps | 0 |
| [Axiom reports](refine/pass7-r2-axioms.tsv) | 19 declarations |

Across all 19 axiom reports I found no `sorryAx`, no `Lean.ofReduceBool` and no new axioms. All pure arithmetic and loop-refinement theorems (`quarter_f`, `powers_f_refines`, `projected_f5_refines`, `opening_bytes_ok`, `openings_bytes_ok`, `lane_vals_f_refines`, `ext_col_vals_f_refines`, `dense_done`, `joint_base_g_refines`, `line_sums_half_g_refines`, `cube_evaluate_bitProd` and `lastWeight_eval_split`) depend only on `propext`, `Classical.choice` and `Quot.sound`; `query_weight_mle_pairs_refines` additionally depends on `core.array.Array.map`. For `emitted_accepts_v2` in `TopForward.lean` (wall time 3.27 s, peak RSS 4,248,064 KiB, 0 swaps) the axioms remain `propext`, `Classical.choice`, `Quot.sound`, the three host hash declarations, the two reservation declarations and the four standard-library declarations of the five-definition `online` template. Running `docs/v2-128/pin_check.sh` passed all 28 checks (400 committed refine proof files verified against recorded runs). I ran no Rust or SBF build, simulation or full manifest replay, and made no CU measurement or estimate.

| Seventh-pass round 2 artifact | SHA-256 |
| --- | --- |
| Round 2 runs (`pass7-r2-runs.tsv`) | `72d58cdfaac1fb506bed276a1d51b6ee60e6df87cb9973972a78b3c20b7e43da` |
| Round 2 axioms (`pass7-r2-axioms.tsv`) | `a653cc2d4ed1272c7da12452c75f510bc7897a87a357250bce28dffdd8f2ef67` |

### Seventh-pass continuation round 3 measurements

In a fresh sibling workspace on `BUILD_HOST` with the same Lean `4.36.0-rc2`, Aeneas `0d21a9ec` (`Aeneas.olean` SHA-256 `1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608`) and pinned `AspisV2/Funs.lean` (SHA-256 `d43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1`), I compiled the four new refinement modules (`FoldedWeightMath.lean`, `RowSamples.lean`, `FoldedWeightRefine.lean`, `SemanticRunningRefine.lean`) and the updated `TopForward.lean`. Each single-file check ran with `-j1 -M7000 -DElab.async=false` inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`.

| Measured quantity | Result |
| --- | ---: |
| [Single-file checks](refine/pass7-r3-runs.tsv) | 5 of 5, exit 0 |
| Sum of successful wall times | 65.67 s |
| Largest peak RSS, `FoldedWeightMath.lean` | 4,543,532 KiB |
| Swaps | 0 |
| [Axiom reports](refine/pass7-r3-axioms.tsv) | 22 declarations |

Across all 22 axiom reports I found no `sorryAx`, no `Lean.ofReduceBool` and no new axioms. All pure arithmetic and loop-refinement theorems (`powers_g_refines`, `double_x_f_refines`, `xor12_point_f_refines`, `successor_point_f_refines`, `inactive_groups_f_refines`, `accum_inactive_and_mask_f_refines`, `cube_evaluate_folded_eq` and `wide_round_f5_refines`) depend only on `propext`, `Classical.choice` and `Quot.sound`. For `emitted_accepts_v2` in `TopForward.lean` (wall time 4.20 s, peak RSS 4,175,304 KiB, 0 swaps) the axioms remain `propext`, `Classical.choice`, `Quot.sound`, the three host hash declarations, the two reservation declarations and the four standard-library declarations of the five-definition `online` template. Running `docs/v2-128/pin_check.sh` passed all 28 checks (404 committed refine proof files verified against recorded runs). I ran no Rust or SBF build, simulation or full manifest replay, and made no CU measurement or estimate.

| Seventh-pass round 3 artifact | SHA-256 |
| --- | --- |
| Round 3 runs (`pass7-r3-runs.tsv`) | `063085df6ff56bf742e6269093629cf110ae148b025b7e7dd498a8d06984e8fd` |
| Round 3 axioms (`pass7-r3-axioms.tsv`) | `44e5064991d50cd898021699206e7e24ee9e39134134ddf383d17ec8e3a029a8` |

### Seventh-pass continuation round 4 measurements

In a fresh sibling workspace on `BUILD_HOST` with the same Lean `4.36.0-rc2`, Aeneas `0d21a9ec` (`Aeneas.olean` SHA-256 `1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608`) and pinned `AspisV2/Funs.lean` (SHA-256 `d43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1`), I compiled the five new terminal-refinement modules (`SelectorsRefine.lean`, `PoseidonQuadRefine.lean`, `SemanticPackedRefine.lean`, `CopyPairRefine.lean`, `TerminalRefine.lean`) and the updated `TopForward.lean`. Each single-file check ran with `-j1 -M7000 -DElab.async=false` inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`.

| Measured quantity | Result |
| --- | ---: |
| [Single-file checks](refine/pass7-r4-runs.tsv) | 6 of 6, exit 0 |
| Sum of successful wall times | 124.11 s |
| Largest peak RSS, `CopyPairRefine.lean` | 5,231,524 KiB |
| Swaps | 0 |
| [Axiom reports](refine/pass7-r4-axioms.tsv) | 31 declarations |

Across all 31 axiom reports I found no `sorryAx`, no `Lean.ofReduceBool` and no new axioms. All 26 exported theorems in `SelectorsRefine.lean`, `PoseidonQuadRefine.lean`, `SemanticPackedRefine.lean` and `pattern_values_windowed_24_refines` in `CopyPairRefine.lean` depend only on `propext`, `Classical.choice` and `Quot.sound`. In `CopyPairRefine.lean` and `TerminalRefine.lean`, `evaluate_pair_with_selectors_24_refines` and `terminal_f5w24_refines` also inherit `core.mem.drop` directly from the pinned Aeneas extraction of `evaluate_pair_with_selectors_24`, which was already present in `emitted_accepts_v2`. For `emitted_accepts_v2` in `TopForward.lean` (wall time 3.25 s, peak RSS 4,206,392 KiB, 0 swaps) the axiom set is unchanged from round 3. Running `docs/v2-128/pin_check.sh` passed all 28 checks (409 committed refine proof files verified against recorded runs). I ran no Rust or SBF build, simulation or full manifest replay, and made no CU measurement or estimate.

| Seventh-pass round 4 artifact | SHA-256 |
| --- | --- |
| Round 4 runs (`pass7-r4-runs.tsv`) | `57b6b63c68dce11aa2bed612b6b6e28beaec50ff472a3f07526abf0137da6f8b` |
| Round 4 axioms (`pass7-r4-axioms.tsv`) | `177ead54c095e039e90c781a79b371134db3275d9c4294f57704e04a13dc19b1` |

## Statements from the first two passes

All statements below are in `V2.Refine` with the imports, open namespaces and local instances of the linked sources. I include the private word lemma and the generated specialisation of the existing squaring argument. The imported model theorems retain their original statements.

<details>
<summary>Cells.lean</summary>

[Source](refine/port.py)

```lean
theorem rootPowers {K : Type} [Field K] [CharP K p] (x : K) (hx : x^5 = x+6) :
    x^(2^31 : ℕ) = val x ⟨1479562402, 1051477782, 821439466, 1434984012, 274035591⟩ ∧
    x^(2^32 : ℕ) = val x ⟨1234839538, 1992581654, 1753685157, 802879846, 352792069⟩ ∧
    x^(2^62 : ℕ) = val x ⟨6904711, 143867748, 1735085756, 2059304456, 1083810662⟩
```

</details>

<details>
<summary>Base.lean</summary>

[Source](refine/Base.lean)

```lean
theorem u32_add_no_wrap (x y : U32) (h : x.val + y.val < 4294967296) :
    (U32.wrapping_add x y).val = x.val + y.val

theorem u32_sub_no_wrap (x y : U32) (h : y.val ≤ x.val) :
    (U32.wrapping_sub x y).val = x.val - y.val

theorem bind_lift {α β : Type} (x : α) (f : α → Result β) :
    Aeneas.Std.bind (Aeneas.Std.lift x) f = f x

theorem emitted_P_val : aspis_core.field.P.val = p

theorem m31_add_no_wrap (x y : aspis_core.field.M31)
    (hx : CanonM31 x) (hy : CanonM31 y) :
    (U32.wrapping_add x y).val = x.val + y.val

theorem m31_sub_add_no_wrap (x : aspis_core.field.M31) (hx : CanonM31 x) :
    (U32.wrapping_add x aspis_core.field.P).val = x.val + p

theorem m31_sub_no_underflow (x y : aspis_core.field.M31)
    (hx : CanonM31 x) (hy : CanonM31 y) :
    (U32.wrapping_sub (U32.wrapping_add x aspis_core.field.P) y).val =
      x.val + p - y.val

theorem m31_cond_sub_no_wrap (s : U32) (h : aspis_core.field.P ≤ s) :
    (U32.wrapping_sub s aspis_core.field.P).val = s.val - p

theorem m31_cond_sub (s : U32) (hs : s.val < 2 * p) :
    let y := if s ≥ aspis_core.field.P then U32.wrapping_sub s aspis_core.field.P else s
    CanonM31 y ∧ absM31 y = (s.val : M)

theorem m31_add_refines (x y : aspis_core.field.M31)
    (hx : CanonM31 x) (hy : CanonM31 y) :
    ∃ z, aspis_core.field.M31.add x y = Result.ok z ∧
      CanonM31 z ∧ absM31 z = absM31 x + absM31 y

theorem m31_double_refines (x : aspis_core.field.M31) (hx : CanonM31 x) :
    ∃ z, aspis_core.field.M31.double x = Result.ok z ∧
      CanonM31 z ∧ absM31 z = absM31 x + absM31 x

theorem m31_sub_refines (x y : aspis_core.field.M31)
    (hx : CanonM31 x) (hy : CanonM31 y) :
    ∃ z, aspis_core.field.M31.sub x y = Result.ok z ∧
      CanonM31 z ∧ absM31 z = absM31 x - absM31 y

theorem mersenneFold_residue (n : Nat) :
    (mersenneFold n : M) = (n : M)

theorem mersenneFold_u64_bound (n : Nat) (hn : n < 18446744073709551616) :
    mersenneFold n ≤ 10737418238

theorem mersenneFold_second_bound (n : Nat) (hn : n ≤ 10737418238) :
    mersenneFold n ≤ p + 3

theorem canonical_limb_product_bound (a b : Nat) (ha : a < p) (hb : b < p) :
    a * b ≤ 4611686009837453316

theorem mersenneFold_twoPP_bound (n : Nat) (hn : n ≤ 9223372028264841218) :
    mersenneFold n ≤ 6442450941

theorem u64_add_no_wrap (x y : U64) (h : x.val + y.val < 18446744073709551616) :
    (U64.wrapping_add x y).val = x.val + y.val

theorem u32_wide_sum_no_wrap (x y : U32) :
    (U64.wrapping_add (core.convert.num.FromU64U32.from x)
      (core.convert.num.FromU64U32.from y)).val = x.val + y.val

theorem u64_mul_no_wrap (x y : U64) (h : x.val * y.val < 18446744073709551616) :
    (U64.wrapping_mul x y).val = x.val * y.val

theorem u64_shr31_value (x : U64) :
    (U64.wrapping_shr x 31#u32).val = x.val / 2147483648

theorem u64_maskP_value (x : U64) :
    (x &&& UScalar.cast .U64 aspis_core.field.P).val = x.val % 2147483648

theorem u64_fold_value (x : U64) (h : mersenneFold x.val < 18446744073709551616) :
    (U64.wrapping_add (x &&& UScalar.cast .U64 aspis_core.field.P)
      (U64.wrapping_shr x 31#u32)).val = mersenneFold x.val

theorem reduce_first_no_wrap (x : U64) :
    (U64.wrapping_add (x &&& UScalar.cast .U64 aspis_core.field.P)
      (U64.wrapping_shr x 31#u32)).val = mersenneFold x.val

theorem reduce_second_no_wrap (x : U64) :
    let x1 := U64.wrapping_add (x &&& UScalar.cast .U64 aspis_core.field.P)
      (U64.wrapping_shr x 31#u32)
    (U64.wrapping_add (x1 &&& UScalar.cast .U64 aspis_core.field.P)
      (U64.wrapping_shr x1 31#u32)).val = mersenneFold (mersenneFold x.val)

theorem reduce_u64_refines (x : U64) :
    ∃ y, aspis_core.field.reduce_u64 x = Result.ok y ∧
      CanonM31 y ∧ absM31 y = (x.val : M)

theorem m31_reduce_u64_refines (x : U64) :
    ∃ y, aspis_core.field.M31.reduce_u64 x = Result.ok y ∧
      CanonM31 y ∧ absM31 y = (x.val : M)

theorem u32_wide_product_no_wrap (x y : U32) :
    (U64.wrapping_mul (UScalar.cast .U64 x) (UScalar.cast .U64 y)).val =
      x.val * y.val

theorem m31_mul_refines (x y : aspis_core.field.M31)
    (_hx : CanonM31 x) (_hy : CanonM31 y) :
    ∃ z, aspis_core.field.M31.mul x y = Result.ok z ∧
      CanonM31 z ∧ absM31 z = absM31 x * absM31 y
```

</details>

<details>
<summary>Fast.lean</summary>

[Source](refine/Fast.lean)

```lean
theorem u64_sub_no_wrap (x y : U64) (h : y.val ≤ x.val) :
    (U64.wrapping_sub x y).val = x.val - y.val

theorem fold_eq (x : U64) : fold_m31 x = Result.ok (fold64 x)

theorem fold_val (x : U64) : (fold64 x).val = mersenneFold x.val

theorem red1_refines (x : U64) (h : x.val ≤ 4611686009837453316) :
    ∃ z, red1 x = Result.ok z ∧ CanonM31 z ∧ absM31 z = (x.val : M)

theorem fast_mul (x y : U32) (hx : CanonM31 x) (hy : CanonM31 y) :
    ∃ z, m31_mul_fast x y = Result.ok z ∧ CanonM31 z ∧ absM31 z = absM31 x * absM31 y
```

</details>

<details>
<summary>Inverse.lean</summary>

[Source](refine/Inverse.lean)

```lean
theorem next_val (i n : Usize) (h : i < n) :
    (Usize.wrapping_add i 1#usize).val = i.val + 1

theorem squares (x : U32) (n i : Usize) (hx : CanonM31 x) :
    ∃ z, m31_sqn_loop x n i = Result.ok z ∧ CanonM31 z ∧
      absM31 z = absM31 x ^ (2 ^ (n.val - i.val))

theorem power_mul {a : M} {x y : U32} {m n : ℕ} (hx : Power a x m) (hy : Power a y n) :
    ∃ z, m31_mul_fast x y = Result.ok z ∧ Power a z (m+n)

theorem power_sqn {a : M} {x : U32} {m : ℕ} (hx : Power a x m) (n : Usize) :
    ∃ z, m31_sqn x n = Result.ok z ∧ Power a z (m * 2^n.val)

theorem inv_exp (a : M) : a ^ (p-2) = a⁻¹

theorem m31_inverse (x : U32) (hx : CanonM31 x) :
    ∃ z, m31_inv x = Result.ok z ∧ CanonM31 z ∧ absM31 z = (absM31 x)⁻¹
```

</details>

<details>
<summary>Five.lean</summary>

[Source](refine/Five.lean)

```lean
theorem expand_five {α : Type} [Inhabited α] (x : Array α 5#usize) :
    five (limb x 0) (limb x 1) (limb x 2) (limb x 3) (limb x 4) = x

theorem idx0 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 0#usize = Result.ok (limb x 0)

theorem idx1 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 1#usize = Result.ok (limb x 1)

theorem idx2 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 2#usize = Result.ok (limb x 2)

theorem idx3 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 3#usize = Result.ok (limb x 3)

theorem idx4 {α : Type} [Inhabited α] (x : Array α 5#usize) :
    Array.index_usize x 4#usize = Result.ok (limb x 4)

theorem eval5_add (a b c d e f g h i j : M) :
    eval5 (a+f) (b+g) (c+h) (d+i) (e+j) = eval5 a b c d e + eval5 f g h i j

theorem eval5_sub (a b c d e f g h i j : M) :
    eval5 (a-f) (b-g) (c-h) (d-i) (e-j) = eval5 a b c d e - eval5 f g h i j

theorem plus_ok (a b : U32) (ha : CanonM31 a) (hb : CanonM31 b) :
    CanonM31 (plus a b) ∧ absM31 (plus a b) = absM31 a + absM31 b

theorem minus_ok (a b : U32) (ha : CanonM31 a) (hb : CanonM31 b) :
    CanonM31 (minus a b) ∧ absM31 (minus a b) = absM31 a - absM31 b
```

</details>

<details>
<summary>Fits.lean</summary>

[Source](refine/Fits.lean)

```lean
theorem product_fit {a b : U32} (ha : CanonM31 a) (hb : CanonM31 b) :
    Fits (wide a b) 4611686009837453316 (absM31 a * absM31 b)

theorem sum_fit {x y : U64} {n m : ℕ} {a b : M} (hx : Fits x n a) (hy : Fits y m b)
    (h : n+m < 18446744073709551616) :
    Fits (U64.wrapping_add x y) (n+m) (a+b)

theorem fold_fit {x : U64} {n : ℕ} {a : M} (hx : Fits x n a) :
    Fits (fold64 x) 10737418238 a

theorem six_fit {x : U64} {a : M} (hx : Fits x 10737418238 a) :
    Fits (U64.wrapping_mul 6#u64 x) 64424509428 (6*a)

theorem widen {x : U64} {a : M} {n : ℕ} (hx : Fits x n a) (h : n ≤ cap) :
    Fits x cap a

theorem reduce_fit {x : U64} {a : M} {n : ℕ} (hx : Fits x n a)
    (h : n ≤ 4611686009837453316) :
    ∃ z, red1 x = Result.ok z ∧ CanonM31 z ∧ absM31 z = a
```

</details>

<details>
<summary>Product.lean</summary>

[Source](refine/Product.lean)

```lean
theorem root5 : (AdjoinRoot.root V2.Sound.quintic)^5 = AdjoinRoot.root V2.Sound.quintic + 6

theorem eval5_mul (a b c d e f g h i j : M) :
    let s := b*j+c*i+d*h+e*g
    let t := c*j+d*i+e*h
    let u := d*j+e*i
    let v := e*j
    eval5 (a*f + 6*s) (a*g+b*f+s+6*t) (a*h+b*g+c*f+t+6*u)
      (a*i+b*h+c*g+d*f+u+6*v) (a*j+b*i+c*h+d*g+e*f+v) =
      eval5 a b c d e * eval5 f g h i j
```

</details>

<details>
<summary>Multiply.lean</summary>

[Source](refine/Multiply.lean)

```lean
theorem raw_intro {a b c d e : M} {u v w x y : U64} {z : F}
    (hu : Fits u cap a) (hv : Fits v cap b) (hw : Fits w cap c)
    (hx : Fits x cap d) (hy : Fits y cap e) (eq : eval5 a b c d e = z) :
    Raw (five u v w x y) z

theorem raw_product (x y : Quintic) (hx : CanonF x) (hy : CanonF y) :
    ∃ z, Quintic.mul_raw x y = Result.ok z ∧ Raw z (absF x * absF y)

theorem abs_five (a b c d e : U32) :
    absF (five a b c d e) = eval5 (absM31 a) (absM31 b) (absM31 c) (absM31 d) (absM31 e)

theorem f_mul (x y : Quintic) (hx : CanonF x) (hy : CanonF y) :
    ∃ z, Quintic.mul x y = Result.ok z ∧ CanonF z ∧ absF z = absF x * absF y
```

</details>

<details>
<summary>Sums.lean</summary>

[Source](refine/Sums.lean)

```lean
theorem read_at (x : Quintic) (i : Usize) (h : i.val < 5) :
    Array.index_usize x i = Result.ok (limb x i.val)

theorem write_at (x : Quintic) (i : Usize) (a : U32) (h : i.val < 5) :
    Array.update x i a = Result.ok (Aeneas.Std.Array.set x i a)

theorem write_all (a b c d e : U32) :
    (Aeneas.Std.Array.set (Aeneas.Std.Array.set (Aeneas.Std.Array.set (Aeneas.Std.Array.set (Aeneas.Std.Array.set (Array.repeat 5#usize 0#u32) 0#usize a) 1#usize b) 2#usize c) 3#usize d) 4#usize e) =
      five a b c d e

theorem add_step (x y z : Quintic) (i j : Usize) (h : i.val < 5)
    (e : j.val = i.val+1) :
    Quintic.add_loop x y z i = Quintic.add_loop x y
      (Aeneas.Std.Array.set z i (plus (limb x i.val) (limb y i.val))) j

theorem add_done (x y z : Quintic) : Quintic.add_loop x y z 5#usize = Result.ok z

theorem add_five (x y : Quintic) :
    Quintic.add x y = Result.ok (five
      (plus (limb x 0) (limb y 0))
      (plus (limb x 1) (limb y 1))
      (plus (limb x 2) (limb y 2))
      (plus (limb x 3) (limb y 3))
      (plus (limb x 4) (limb y 4)))

theorem f_add (x y : Quintic) (hx : CanonF x) (hy : CanonF y) :
    ∃ z, Quintic.add x y = Result.ok z ∧ CanonF z ∧ absF z = absF x + absF y

theorem g_add (x y : Decic) (hx : CanonG x) (hy : CanonG y) :
    ∃ z, Decic.add x y = Result.ok z ∧ CanonG z ∧ absG z = absG x + absG y

theorem sub_step (x y z : Quintic) (i j : Usize) (h : i.val < 5)
    (e : j.val = i.val+1) :
    Quintic.sub_loop x y z i = Quintic.sub_loop x y
      (Aeneas.Std.Array.set z i (minus (limb x i.val) (limb y i.val))) j

theorem sub_done (x y z : Quintic) : Quintic.sub_loop x y z 5#usize = Result.ok z

theorem sub_five (x y : Quintic) :
    Quintic.sub x y = Result.ok (five
      (minus (limb x 0) (limb y 0))
      (minus (limb x 1) (limb y 1))
      (minus (limb x 2) (limb y 2))
      (minus (limb x 3) (limb y 3))
      (minus (limb x 4) (limb y 4)))

theorem f_sub (x y : Quintic) (hx : CanonF x) (hy : CanonF y) :
    ∃ z, Quintic.sub x y = Result.ok z ∧ CanonF z ∧ absF z = absF x - absF y

theorem g_sub (x y : Decic) (hx : CanonG x) (hy : CanonG y) :
    ∃ z, Decic.sub x y = Result.ok z ∧ CanonG z ∧ absG z = absG x - absG y
```

</details>

<details>
<summary>DecicProduct.lean</summary>

[Source](refine/DecicProduct.lean)

```lean
theorem off64 : Decic.mul.OFF64 = Result.ok 137438953408#u64

theorem off128 : Decic.mul.OFF128 = Result.ok 274877906816#u64

theorem low_fit {x y : U64} {a b : M} (hx : Fits x cap a) (hy : Fits y cap b) :
    Fits (U64.wrapping_sub (U64.wrapping_add x 137438953408#u64) y)
      274877906816 (a-b)

theorem high_fit {x y z : U64} {a b c : M}
    (hx : Fits x cap a) (hy : Fits y cap b) (hz : Fits z cap c) :
    Fits (U64.wrapping_sub (U64.wrapping_sub (U64.wrapping_add x 274877906816#u64) y) z)
      412316860224 (a-b-c)

theorem root2 : (AdjoinRoot.root (quadratic F))^2 = -1

theorem cross_product (a b c d : F) :
    let j := algebraMap F G
    let t := AdjoinRoot.root (quadratic F)
    j (a*c-b*d) + t*j ((a+b)*(c+d)-a*c-b*d) =
      (j a+t*j b)*(j c+t*j d)

theorem g_mul (x y : Decic) (hx : CanonG x) (hy : CanonG y) :
    ∃ z, Decic.mul x y = Result.ok z ∧ CanonG z ∧ absG z = absG x * absG y
```

</details>

<details>
<summary>Word.lean</summary>

[Source](refine/Word.lean)

```lean
theorem nat8 (n : ℕ) : n.toUInt8.toNat = n % 256

theorem byte_val (x : U8) : (byte x).toNat = x.val

private theorem fromLEBytes_cons_nat (b : BitVec 8) (bs : List (BitVec 8)) :
    (BitVec.fromLEBytes (b :: bs)).toNat =
      b.toNat + 256 * (BitVec.fromLEBytes bs).toNat

theorem codec_u32_from_le_bytes (a : Array U8 4#usize) :
    (core.num.U32.from_le_bytes a).val = Payload.word (bytes a.val) 0

theorem codec_u32_roundtrip (x : U32) :
    core.num.U32.from_le_bytes (core.num.U32.to_le_bytes x) = x

theorem le_bytes_word (l : Bytes) (len : l.length = 4) :
    le32 (Payload.word l 0) = l

theorem word_bytes (x : U32) : bytes (core.num.U32.to_le_bytes x).val = le32 x.val

theorem m31_decode (a : Array U8 4#usize) :
    let n := Payload.word (bytes a.val) 0
    ∃ r, aspis_core.field.M31.from_le_bytes a = Result.ok r ∧
      r.map absM31 = (if n < p then some (n : M) else none) ∧
      ∀ x, r = some x → CanonM31 x

theorem m31_encode (x : U32) (hx : CanonM31 x) :
    ∃ a, aspis_core.field.M31.to_le_bytes x = Result.ok a ∧
      bytes a.val = le32 (absM31 x).val
```

</details>

<details>
<summary>Basis.lean</summary>

[Source](refine/Basis.lean)

```lean
theorem basis_value {K : Type} [Field K] {f : Polynomial K} (h : f ≠ 0)
    {n : ℕ} (d : f.natDegree = n) (x : Fin n → K) :
    (Payload.basis h d).symm x =
      ∑ i : Fin n, algebraMap K (AdjoinRoot f) (x i) * (AdjoinRoot.root f)^i.val

theorem basis5 (x : Fin 5 → M) :
    Payload.quinticBasis.symm x = eval5 (x 0) (x 1) (x 2) (x 3) (x 4)

theorem basis2 (x : Fin 2 → Fin 5 → M) :
    Payload.limbs.symm x = algebraMap F G (Payload.quinticBasis.symm (x 0)) +
      AdjoinRoot.root (quadratic F) * algebraMap F G (Payload.quinticBasis.symm (x 1))

theorem read_five (x : Bytes) :
    readF x 0 = eval5 (Payload.word x 0) (Payload.word x 4) (Payload.word x 8)
      (Payload.word x 12) (Payload.word x 16)
```

</details>

<details>
<summary>Decode.lean</summary>

[Source](refine/Decode.lean)

```lean
theorem chunk_val (b : Slice U8) (i : ℕ) :
    (chunk b i).val = Payload.word (bytes b.val) i

theorem slice_at (b : Slice U8) (i : Usize) (hi : i.val < b.val.length) :
    Slice.index_usize b i = Result.ok (atByte b i.val)

theorem limbs_check (x : Quintic) :
    Quintic.from_limbs x = Result.ok (if CanonF x then some x else none)

theorem f_parse (b : Slice U8) (h : b.val.length = 20) :
    Quintic.from_le_bytes b = Result.ok (if CanonF (unpack b) then some (unpack b) else none)

theorem unpack_value (b : Slice U8) :
    absF (unpack b) = readF (bytes b.val) 0

theorem unpack_ok (b : Slice U8) :
    CanonF (unpack b) ↔ ∀ i < 5, Payload.word (bytes b.val) (4*i) < p

theorem f_decode (b : Slice U8) :
    ∃ r, Quintic.from_le_bytes b = Result.ok r ∧
      r.map absF = (if wordsOK (bytes b.val) 20 then some (readF (bytes b.val) 0) else none) ∧
      ∀ x, r = some x → CanonF x
```

</details>

<details>
<summary>Pair.lean</summary>

[Source](refine/Pair.lean)

```lean
theorem halves (b : Slice U8) (h : b.val.length = 40) :
    ∃ l r : Slice U8, l.val = b.val.take 20 ∧ r.val = b.val.drop 20 ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      b { «end» := 20#usize } = Result.ok l ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      b { start := 20#usize, «end» := 40#usize } = Result.ok r

theorem read_pair (x : Bytes) :
    readG x 0 = algebraMap F G (readF (x.take 20) 0) +
      AdjoinRoot.root (quadratic F) * algebraMap F G (readF (x.drop 20) 0)

theorem g_decode (laws : OptionLaws) (b : Slice U8) :
    ∃ r, Decic.from_le_bytes b = Result.ok r ∧
      r.map absG = (if validPair (bytes b.val) then some (readG (bytes b.val) 0) else none) ∧
      ∀ x, r = some x → CanonG x
```

</details>

<details>
<summary>Encode.lean</summary>

[Source](refine/Encode.lean)

```lean
theorem put_tail (a b : List U8) (n k : ℕ) (h : a.length = n) (hb : b.length = k) :
    List.setSlice! (a ++ List.replicate k 0#u8) n b = a ++ b

theorem put_next (a b : List U8) (n k m : ℕ) (h : a.length = n) (hb : b.length = k) :
    List.setSlice! (a ++ List.replicate (k+m) 0#u8) n b =
      a ++ b ++ List.replicate m 0#u8

theorem f_encode (x : Quintic) :
    ∃ a, Quintic.to_le_bytes x = Result.ok a ∧ bytes a.val = encodedF x

theorem g_encode (x : Decic) :
    ∃ a, Decic.to_le_bytes x = Result.ok a ∧
      bytes a.val = encodedF x.lo ++ encodedF x.hi

theorem coordinates (x : Quintic) :
    Payload.quinticBasis (absF x) = fun i => absM31 (limb x i.val)

theorem encoded_model (x : Quintic) (hx : CanonF x) : encodedF x = modelF (absF x)

theorem g_model_encode (x : Decic) (hx : CanonG x) :
    ∃ a, Decic.to_le_bytes x = Result.ok a ∧ bytes a.val = modelG (absG x)
```

</details>

<details>
<summary>Tables.lean</summary>

[Source](refine/Tables.lean)

```lean
theorem t_ne : t ≠ 0

theorem indet_value : val t indet = t

theorem first_column : val t (vec (col FROB1 0)) = t^p

theorem second_column : val t (vec (col FROB2 0)) = t^(p^2 : ℕ)

theorem columns (m : Matrix4) (n : ℕ) (h : val t (vec (col m 0)) = t^n)
    (h1 : mul (vec (col m 0)) (vec (col m 0)) = vec (col m 1))
    (h2 : mul (vec (col m 1)) (vec (col m 0)) = vec (col m 2))
    (h3 : mul (vec (col m 2)) (vec (col m 0)) = vec (col m 3)) :
    PowersOf m n

theorem table1 : good FROB1 ∧ PowersOf FROB1 p

theorem table2 : good FROB2 ∧ PowersOf FROB2 (p^2)
```

</details>

<details>
<summary>Frobenius.lean</summary>

[Source](refine/Frobenius.lean)

```lean
theorem dot_product {a : U32} {b : U64} (ha : CanonM31 a) (hb : b.val < p) :
    Fits (U64.wrapping_mul (UScalar.cast .U64 a) b) 4611686009837453316
      (absM31 a * (b.val : M))

theorem constant_fit {x : U32} (hx : CanonM31 x) :
    Fits (UScalar.cast .U64 x) p (absM31 x)

theorem mat_value (a b c d e : M) (m : Matrix4) :
    let f := dot b c d e m
    let j := algebraMap M F
    eval5 (a + f 0) (f 1) (f 2) (f 3) (f 4) =
      j a + j b * val t (vec (col m 0)) + j c * val t (vec (col m 1)) +
        j d * val t (vec (col m 2)) + j e * val t (vec (col m 3))

theorem col0 (m : Matrix4) : Array.index_usize m 0#usize = Result.ok (col m 0)

theorem col1 (m : Matrix4) : Array.index_usize m 1#usize = Result.ok (col m 1)

theorem col2 (m : Matrix4) : Array.index_usize m 2#usize = Result.ok (col m 2)

theorem col3 (m : Matrix4) : Array.index_usize m 3#usize = Result.ok (col m 3)

theorem matrix_apply (x : Quintic) (m : Matrix4) (hx : CanonF x) (hm : good m) :
    let j := algebraMap M F
    ∃ z, frob_apply x m = Result.ok z ∧ CanonF z ∧
      absF z = j (absM31 (limb x 0)) +
        j (absM31 (limb x 1)) * val t (vec (col m 0)) +
        j (absM31 (limb x 2)) * val t (vec (col m 1)) +
        j (absM31 (limb x 3)) * val t (vec (col m 2)) +
        j (absM31 (limb x 4)) * val t (vec (col m 3))

theorem frob_power (x : Quintic) (m : Matrix4) (k : ℕ)
    (hx : CanonF x) (hm : good m) (ht : PowersOf m (p^k)) :
    ∃ z, frob_apply x m = Result.ok z ∧ CanonF z ∧ absF z = absF x ^ (p^k)
```

</details>

<details>
<summary>Norm.lean</summary>

[Source](refine/Norm.lean)

```lean
theorem norm_fixed (x : F) : (x * adjoint x)^p = x * adjoint x

theorem norm_base (x : F) : ∃ a : M, algebraMap M F a = x * adjoint x

theorem constant_coord (a b c d e : M) :
    Payload.quinticBasis (eval5 a b c d e) 0 = a

theorem base_coord (a : M) : Payload.quinticBasis (algebraMap M F a) 0 = a

theorem scale (x : Quintic) (y : U32) (hx : CanonF x) (hy : CanonM31 y) :
    ∃ z, Quintic.mul_m31 x y = Result.ok z ∧ CanonF z ∧
      absF z = absF x * algebraMap M F (absM31 y)

theorem norm_limb (x y : Quintic) (hx : CanonF x) (hy : CanonF y)
    (h : absF y = adjoint (absF x)) :
    let w := fun i j => wide (limb x i) (limb y j)
    let add := U64.wrapping_add
    let v := fold64 (add (add (add (w 1 4) (w 2 3)) (w 3 2)) (w 4 1))
    ∃ z, red1 (add (fold64 (w 0 0)) (U64.wrapping_mul 6#u64 v)) = Result.ok z ∧
      CanonM31 z ∧ algebraMap M F (absM31 z) = absF x * adjoint (absF x)

theorem all_eq (xs ys : List U32) (h : xs.length = ys.length) :
    (List.allM (fun (x,y) => do
      let b ← core.cmp.PartialEqU32.ne x y
      Result.ok (decide (¬ b = true))) (List.zip xs ys)) =
    Result.ok (decide (xs = ys))

theorem zero_test (x : Quintic) :
    Quintic.Insts.CoreCmpPartialEqQuintic.eq x Quintic.ZERO =
      Result.ok (decide (x.val = Quintic.ZERO.val))
```

</details>

<details>
<summary>QuinticInverse.lean</summary>

[Source](refine/QuinticInverse.lean)

```lean
theorem abs_zero : absF Quintic.ZERO = 0

theorem zero_iff (x : Quintic) (hx : CanonF x) :
    x.val = Quintic.ZERO.val ↔ absF x = 0

theorem f_inverse (x : Quintic) (hx : CanonF x) :
    ∃ r, inv_f x = Result.ok r ∧
      r.map absF = (if absF x = 0 then none else some (absF x)⁻¹) ∧
      ∀ z, r = some z → CanonF z
```

</details>

<details>
<summary>Hash.lean</summary>

[Source](refine/Hash.lean)

```lean
theorem digest_into {H : Bytes → Block} (h : SHA H) (s : SolanaDigest)
    (parts : Slice (Slice U8)) (out : Block) :
    sha.digest_into s parts out = Result.ok (H (keyBytes parts))

theorem digest_call {H : Bytes → Block} (h : SHA H) (s : SolanaDigest)
    (parts : Slice (Slice U8)) :
    sha.digest s parts = Result.ok (H (keyBytes parts))

theorem octets_value (d : Block) : octets (value d) = bytes d.val

theorem key_one (a : Slice U8) :
    keyBytes (Array.to_slice (Array.make 1#usize [a])) = bytes a.val

theorem key_two (a b : Slice U8) :
    keyBytes (Array.to_slice (Array.make 2#usize [a,b])) = bytes a.val ++ bytes b.val

theorem checked_parent {H : Bytes → Block} {log : Trace} {a b : Digest}
    {path : List Bool} {data : Bytes} (right : Bool)
    (hit : event H (branch a b) ∈ log)
    (child : Checked log (if right then b else a) path data) :
    Checked log (value (H (branch a b))) (right :: path) data

theorem digest_back (x : PrefixedNode) :
    ∃ a back, PrefixedNode.digest_mut x = Result.ok (a,back) ∧
      ∀ d : Block, (back d).val = x.val.take 8 ++ d.val
```

</details>

<details>
<summary>Nodes.lean</summary>

[Source](refine/Nodes.lean)

```lean
theorem get_ok {α : Type} [Inhabited α] (a : Array α 21#usize) (i : Usize) (h : i.val < 21) :
    Array.index_usize a i = Result.ok (get21 a i)

theorem put_ok {α : Type} (a : Array α 21#usize) (i : Usize) (x : α) (h : i.val < 21) :
    Array.update a i x = Result.ok (put a i x)

theorem get_mut (a : Buffer) (w : Usize) (h : w.val < 21) :
    Array.index_mut_usize a w = Result.ok (get21 a w,put a w)

theorem digest_slot (x : PrefixedNode) :
    ∃ a, PrefixedNode.digest_mut x = Result.ok (a,replaceD x)

theorem new_node :
    ∃ x, PrefixedNode.new_parent_prefixed = Result.ok x ∧ tag x

theorem write_prefixed (x : PrefixedNode) (d : Block) (h : tag x) :
    Prefixed (replaceD x d) (value d)

theorem read_left (x : PrefixedNode) (d : Digest) (h : Prefixed x d) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) x { start := 6#usize, «end» := 40#usize }
      = Result.ok s ∧ bytes s.val = [82,2] ++ octets d

theorem read_right (x : PrefixedNode) (d : Digest) (h : Prefixed x d) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) x { start := 8#usize, «end» := 40#usize }
      = Result.ok s ∧ bytes s.val = octets d
```

</details>

<details>
<summary>Parent.lean</summary>

[Source](refine/Parent.lean)

```lean
theorem parent_val (x : U32) : (parent x).val = x.val / 2

theorem parity (x : U32) : rightBit x = 0#u32 ↔ x.val % 2 = 0

theorem paired (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest) (n k : Usize)
    (src dst : Buffer) (nodes : Slice U8) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n) (hj : inc i < n)
    (same : parent (get21 ix (inc i)) = parent (get21 ix i)) (a b : Digest)
    (ha : Prefixed (get21 src i) a) (hb : Prefixed (get21 src (inc i)) b) :
    parent_level_loop.body sha s n (Slice.len nodes) src nodes ix k buf dst i w =
      Result.ok (.cont (put ix w (parent (get21 ix i)), k, buf,
        put dst w (replaceD (get21 dst w) (H (branch a b))),
        Usize.wrapping_add i 2#usize,inc w))

theorem sibling_read (nodes : Slice U8) (k : Usize) (hk : k.val + 32 ≤ nodes.val.length) :
    (nextAt k).val = k.val + 32 ∧
    ∃ sib, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      nodes { start := k, «end» := nextAt k } = Result.ok sib ∧
      sib.val = (nodes.val.drop k.val).take 32 ∧ sib.val.length = 32

theorem copy_sibling (buf : PrefixedNode) (sib : Slice U8) (h : sib.val.length = 32) :
    ∃ a back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) buf {start := 8#usize,«end» := 40#usize}
      = Result.ok (a,back) ∧ core.slice.Slice.copy_from_slice core.marker.CopyU8 a sib = Result.ok sib ∧
      (back sib).val = buf.val.take 8 ++ sib.val
```

</details>

<details>
<summary>Sibling.lean</summary>

[Source](refine/Sibling.lean)

```lean
theorem lone (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest) (n k : Usize)
    (src dst : Buffer) (nodes : Slice U8) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n)
    (alone : inc i < n → parent (get21 ix (inc i)) ≠ parent (get21 ix i))
    (hk : k.val + 32 ≤ nodes.val.length) (a b : Digest)
    (ha : Prefixed (get21 src i) a) (hb : bytes ((nodes.val.drop k.val).take 32) = octets b)
    (ht : tag buf) :
    ∃ buf', tag buf' ∧ parent_level_loop.body sha s n (Slice.len nodes) src nodes ix k buf dst i w =
      Result.ok (.cont (put ix w (parent (get21 ix i)), nextAt k, buf',
        put dst w (replaceD (get21 dst w) (H (sideKey (get21 ix i) a b))),inc i,inc w))
```

</details>

<details>
<summary>Path.lean</summary>

[Source](refine/Path.lean)

```lean
theorem truncated (s : SolanaDigest) (n k : Usize) (src dst : Buffer) (nodes : Slice U8)
    (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n)
    (alone : inc i < n → parent (get21 ix (inc i)) ≠ parent (get21 ix i))
    (short : nextAt k > Slice.len nodes) :
    ∃ dst', parent_level_loop.body sha s n (Slice.len nodes) src nodes ix k buf dst i w =
      Result.ok (.done (ix,k,buf,dst',i,w))

theorem path_step {H : Bytes → Block} {log : Trace} {a b : Digest}
    {data : Bytes} {idx level : ℕ} (cur : U32) (pos : cur.val = idx / 2^level)
    (hit : event H (sideKey cur a b) ∈ log)
    (child : Checked log a (Strict.Run.path idx level) data) :
    Checked log (value (H (sideKey cur a b))) (Strict.Run.path idx (level+1)) data

theorem paired_keys (x y : U32) (lt : x.val < y.val) (eq : parent y = parent x) :
    x.val % 2 = 0 ∧ y.val % 2 = 1 ∧ y.val = x.val + 1

theorem path_checked (H : Bytes → Block) (log : Trace) (idx : ℕ) (data : Bytes)
    (sib : ℕ → Digest) (keys : ℕ → U32) (n : ℕ)
    (valid : leaf data) (first : event H data ∈ log)
    (pos : ∀ k < n, (keys k).val = idx / 2^k)
    (hits : ∀ k < n, event H (sideKey (keys k)
      (climb H idx (value (H data)) sib k) (sib k)) ∈ log) :
    Checked log (climb H idx (value (H data)) sib n) (Strict.Run.path idx n) data
```

</details>

<details>
<summary>CheckedNodes.lean</summary>

[Source](refine/CheckedNodes.lean)

```lean
theorem get_after_put {α : Type} [Inhabited α] (a : Array α 21#usize) (i : Usize)
    (x : α) (hi : i.val < 21) : get21 (put a i x) i = x

theorem store_checked {log : Trace} {idx level : ℕ} {data : Bytes}
    (dst : Buffer) (ix : Keys) (w : Usize) (hw : w.val < 21) (ht : tag (get21 dst w))
    (cur : U32) (pos : cur.val = idx / 2^level) (d : Block)
    (checked : Checked log (value d) (Strict.Run.path idx (level+1)) data) :
    AtNode log (put ix w (parent cur)) (put dst w (replaceD (get21 dst w) d))
      w idx (level+1) data

theorem lone_checked (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest) (n k : Usize)
    (src dst : Buffer) (nodes : Slice U8) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n)
    (alone : inc i < n → parent (get21 ix (inc i)) ≠ parent (get21 ix i))
    (hk : k.val + 32 ≤ nodes.val.length) (a b : Digest)
    (ha : Prefixed (get21 src i) a) (hb : bytes ((nodes.val.drop k.val).take 32) = octets b)
    (ht : tag buf) (tagged : tag (get21 dst w)) (log : Trace) (idx level : ℕ) (data : Bytes)
    (pos : (get21 ix i).val = idx / 2^level)
    (child : Checked log a (Strict.Run.path idx level) data)
    (hit : event H (sideKey (get21 ix i) a b) ∈ log) :
    ∃ ix' buf' dst', parent_level_loop.body sha s n (Slice.len nodes) src nodes ix k buf dst i w =
      Result.ok (.cont (ix', nextAt k, buf',dst',inc i,inc w)) ∧
      tag buf' ∧ AtNode log ix' dst' w idx (level+1) data

theorem paired_checked (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest) (n k : Usize)
    (src dst : Buffer) (nodes : Slice U8) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n) (hj : inc i < n)
    (same : parent (get21 ix (inc i)) = parent (get21 ix i)) (a b : Digest)
    (ha : Prefixed (get21 src i) a) (hb : Prefixed (get21 src (inc i)) b)
    (lt : (get21 ix i).val < (get21 ix (inc i)).val)
    (tagged : tag (get21 dst w)) (log : Trace) (x y level : ℕ) (u v : Bytes)
    (px : (get21 ix i).val = x / 2^level) (py : (get21 ix (inc i)).val = y / 2^level)
    (left : Checked log a (Strict.Run.path x level) u)
    (right : Checked log b (Strict.Run.path y level) v)
    (hit : event H (branch a b) ∈ log) :
    ∃ ix' dst', parent_level_loop.body sha s n (Slice.len nodes) src nodes ix k buf dst i w =
      Result.ok (.cont (ix',k,buf,dst',Usize.wrapping_add i 2#usize,inc w)) ∧
      AtNode log ix' dst' w x (level+1) u ∧ AtNode log ix' dst' w y (level+1) v
```

</details>

<details>
<summary>Header.lean</summary>

[Source](refine/Header.lean)

```lean
theorem prefix_copy {n : Usize} (z : Array U8 n) (h : 32 ≤ n.val) (d : Block) :
    ∃ a back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) z {«end» := 32#usize}
        = Result.ok (a,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 a (Array.to_slice d) =
        Result.ok (Array.to_slice d) ∧
      (back (Array.to_slice d)).val = d.val ++ z.val.drop 32

theorem set_byte {n : Usize} (x : Array U8 n) (i : Usize) (b : U8)
    (h : i.val < n.val) :
    ∃ y, Array.update x i b = Result.ok y ∧ y.val = x.val.set i.val b

theorem suffix_copy (x : Array U8 38#usize) (w : U32) :
    ∃ a back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) x {start := 34#usize,«end» := 38#usize}
        = Result.ok (a,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 a (Array.to_slice (core.num.U32.to_le_bytes w)) =
        Result.ok (Array.to_slice (core.num.U32.to_le_bytes w)) ∧
      (back (Array.to_slice (core.num.U32.to_le_bytes w))).val =
        x.val.take 34 ++ (core.num.U32.to_le_bytes w).val

theorem row_byte (r : U8) :
    byte (U8.wrapping_add 160#u8 r) = (160+r.val).toUInt8

theorem header_bytes (d : Block) (r : U8) (w : U32) :
    let l := d.val ++ List.replicate 6 0#u8
    let z := (l.set 32 0#u8).set 33 (U8.wrapping_add 160#u8 r)
    bytes (z.take 34 ++ (core.num.U32.to_le_bytes w).val) =
      octets (value d) ++ ([0,(160+r.val).toUInt8] ++ le32 w.val)

theorem advance_bytes (d : Block) (k b : U8) :
    bytes ((d.val ++ [k]).set 32 b) = octets (value d) ++ [byte b]
```

</details>

<details>
<summary>Transcript.lean</summary>

[Source](refine/Transcript.lean)

```lean
theorem absorb (H : Bytes → Block) (h : SHA H) (st : State) (row : U8)
    (data : Slice U8) (len : data.val.length < 2^32) :
    TranscriptF5.absorb sha st row data =
      Result.ok { st with state := H (absorbKey st row data) }

theorem block (H : Bytes → Block) (h : SHA H) (st : State) (row : U8)
    (data : Slice U8) (len : data.val.length < 2^32) :
    let d := H (absorbKey st row data)
    TranscriptF5.block sha st row data = Result.ok
      (H (suffix d 1), { st with state := H (suffix d 2) })
```

</details>

<details>
<summary>Reader.lean</summary>

[Source](refine/Reader.lean)

```lean
theorem lookup_event (H : Bytes → Block) (ks : List Bytes) (k : Bytes) (hit : k ∈ ks) :
    (ks.map (event H)).lookup k = some (value (H k))

theorem slot_input (H : Bytes → Block) (ks : List Bytes) (k : Bytes) (pre post : List Bytes)
    (eq : ks = post ++ k::pre) (j : Fin ks.length) (hj : j.val = pre.length) :
    input (ks.map (event H)) j = k

theorem ordinary_frame (x claims : Bytes) (r : U8) (data : Slice U8)
    (n : ℕ) (row : 27 < r.val) (shapeOK : shape r.val = some ([],n))
    (payload : pieces x claims r.val n = bytes data.val)
    (valid : wordsOK (bytes data.val) n) (not33 : r.val ≠ 33) :
    frameBytes x claims r.val = some (frame r data)

theorem block_step (H : Bytes → Block) (h : SHA H) (st : State) (row : U8)
    (data : Slice U8) (len : data.val.length < 2^32)
    (x claims : Bytes) (stops : Stops) (fr : frameBytes x claims row.val = some (frame row data))
    (ordinary : row.val ≠ 27 ∧ row.val ≠ 30 ∧ row.val ≠ 32 ∧ row.val ≠ 33 ∧ row.val ≠ 34)
    (keys pre post : List Bytes) (order : keys = post ++ blockKeys H st row data ++ pre)
    (b : Script keys.length)
    (pos : (b (stageOf row.val).1 (stageOf row.val).2).pos.val = pre.length) :
    ∃ d next, TranscriptF5.block sha st row data = Result.ok (d,next) ∧
      (keys.map (event H)).lookup (suffix (H (absorbKey st row data)) 1) = some (value d) ∧
      step (keys.map (event H)) b x claims stops (value st.state) row.val =
        some (value next.state)
```

</details>

<details>
<summary>Fold.lean</summary>

[Source](refine/Fold.lean)

```lean
theorem two_bytes (d : Block) (b : U8) :
    bytes (((d.val ++ [0#u8,0#u8]).set 32 1#u8).set 33 b) = drawKey d (byte b)

theorem short_bytes (d : Block) :
    let a := ((d.val ++ [0#u8,0#u8]).set 32 1#u8).set 33 1#u8
    bytes ((a.set 32 2#u8).take 33) = suffix d 2

theorem short_read (x : Array U8 34#usize) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) x { «end» := 33#usize }
      = Result.ok s ∧ s.val = x.val.take 33

theorem scalar_g (H : Bytes → Block) (h : SHA H) (st : State) (row : U8)
    (data : Slice U8) (len : data.val.length < 2^32) (nz : Bool) :
    let d := H (absorbKey st row data)
    TranscriptF5.scalar_g sha st row data nz = (do
      let q ← samplePair nz (H (drawKey d 0)) (H (drawKey d 1))
      Result.ok (q, { st with state := H (suffix d 2) }))

theorem fold_squeeze (H : Bytes → Block) (d : Block) (stops : Stops) (row : ℕ)
    (hr : row = 32 ∨ row = 33) (keys : List Bytes)
    (hit : ∀ i : Fin 2, drawKey d i.val.toUInt8 ∈ keys) (adv : suffix d 2 ∈ keys) :
    squeezeRow (keys.map (event H)) stops row (value d) = some (value (H (suffix d 2)))
```

</details>

<details>
<summary>Query.lean</summary>

[Source](refine/Query.lean)

```lean
theorem duplicate (a : Keys) (n : Usize) (c : U32) (k : Usize) (hn : n.val ≤ 21) :
    TranscriptF5.queries_loop0_loop0_loop0 a n c k =
      Result.ok (decide (c ∈ (seen a n).drop k.val))

theorem query_val (b : Block) (i : Usize) :
    (queryWord b i).val = Payload.word (bytes b.val) (4*i.val) % 2^21

theorem block_at (b : Block) (i : Usize) (hi : i.val < 32) :
    Array.index_usize b i = Result.ok (atByte (Array.to_slice b) i.val)
```

</details>

<details>
<summary>Scan.lean</summary>

[Source](refine/Scan.lean)

```lean
theorem query_step_bound (b : Block) (a : Keys) (n draws i : Usize)
    (hn : n.val < 21) (hd : draws.val < 64) (hi : i.val < 8) :
    let c := queryWord b i
    ∃ a' n', TranscriptF5.queries_loop0_loop0.body b a n draws i =
      Result.ok (.cont (a',n',inc draws,inc i)) ∧
      n'.val ≤ 21 ∧ seen a' n' = (if c ∈ seen a n then seen a n else seen a n ++ [c])

theorem query_step (b : Block) (a : Keys) (n draws i : Usize)
    (hn : n.val < 21) (hd : draws.val < 64) (hi : i.val < 8) :
    let c := queryWord b i
    ∃ a' n', TranscriptF5.queries_loop0_loop0.body b a n draws i =
      Result.ok (.cont (a',n',inc draws,inc i)) ∧
      seen a' n' = (if c ∈ seen a n then seen a n else seen a n ++ [c])

theorem scan_step (b : Block) (a : Keys) (n draws i : Usize)
    (hn : n.val < 21) (hd : draws.val < 64) (hi : i.val < 8)
    {m : ℕ} (x : Fin (m+1) → Option U32) (hx : x 0 = some (queryWord b i)) :
    ∃ a' n', TranscriptF5.queries_loop0_loop0.body b a n draws i =
      Result.ok (.cont (a',n',inc draws,inc i)) ∧
      Partial.scan (m+1) x (seen a n).toFinset =
        Partial.scan m (Fin.tail x) (seen a' n').toFinset

theorem word_boundary (b : Block) (a : Keys) (n draws : Usize) :
    TranscriptF5.queries_loop0_loop0.body b a n draws 8#usize =
      Result.ok (.done (a,n,draws,false))

theorem full_before_word (b : Block) (a : Keys) (draws i : Usize) (hi : i.val < 8) :
    TranscriptF5.queries_loop0_loop0.body b a 21#usize draws i =
      Result.ok (.done (a,21#usize,draws,true))
```

</details>

<details>
<summary>Boundary.lean</summary>

[Source](refine/Boundary.lean)

```lean
theorem already_full (b : Block) (a : Keys) (draws : Usize) :
    TranscriptF5.queries_loop0_loop0 a 21#usize draws b 0#usize =
      Result.ok (a,21#usize,draws,true)

theorem at_boundary (b : Block) (a : Keys) (draws : Usize) :
    TranscriptF5.queries_loop0_loop0 a 21#usize draws b 8#usize =
      Result.ok (a,21#usize,draws,false)

theorem trailing_block (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (a : Keys) (draws iter : Usize) (buf : Array U8 33#usize) (old d : Block) (hi : iter.val < 8) :
    TranscriptF5.queries_loop0.body sha s a 21#usize draws buf old d iter =
      Result.ok (.done (a,21#usize,H (suffix d 2)))

theorem exhausted (s : SolanaDigest) (a : Keys) (n draws : Usize)
    (buf : Array U8 33#usize) (old d : Block) :
    TranscriptF5.queries_loop0.body sha s a n draws buf old d 8#usize =
      Result.ok (.done (a,n,d))

theorem trailing_scan (H : Bytes → Block) (keys : List Bytes) (d : Block)
    (out : suffix d 1 ∈ keys) (adv : suffix d 2 ∈ keys) :
    scanBlocks (keys.map (event H)) 1 (value d) = some (value (H (suffix d 2)))
```

</details>

<details>
<summary>Frontier.lean</summary>

[Source](refine/Frontier.lean)

```lean
theorem untouched {α : Type} [Inhabited α] (a : Array α 21#usize) (w i : Usize)
    (x : α) (ne : w.val ≠ i.val) : get21 (put a w x) i = get21 a i

theorem span_put {d : Bool} {ix : Keys} {src : Bank} {n i w : Usize} {xs : List Cell}
    (h : Span d ix src n i xs) (lt : w.val < i.val) (k : U32) :
    Span d (put ix w k) src n i xs

theorem store_tag {d : Bool} {dst : Bank} (t : Tagged d dst) (w : Usize)
    (hw : w.val < 21) (a b : Block) : Tagged d (storeNode d dst w a b)

theorem store_holds {d : Bool} {dst : Bank} (t : Tagged d dst) (w : Usize)
    (hw : w.val < 21) (p : U32) (a b : Block) :
    Holds d (storeNode d dst w a b) w ⟨p,value a,value b⟩

theorem sibling_value (nodes : Slice U8) (k : Usize) (hk : k.val + 32 ≤ nodes.val.length) :
    ∃ b, bytes ((nodes.val.drop k.val).take 32) = octets b

theorem step_two (i n : Usize) (hi : i < n) (hj : inc i < n) :
    Usize.wrapping_add i 2#usize = inc (inc i)
```

</details>

<details>
<summary>Double.lean</summary>

[Source](refine/Double.lean)

```lean
theorem double_join (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n) (hj : inc i < n)
    (same : parent (get21 ix (inc i)) = parent (get21 ix i)) (x y : Cell)
    (ha : Holds true src i x) (hb : Holds true src (inc i) y) :
    let out := storeNode true dst w (H (branch x.a y.a)) (H (branch x.b y.b))
    parent_pair_level_loop.body sha s n (Slice.len nodes.1) src.1 nodes.1 src.2 nodes.2
      ix k buf dst.1 dst.2 i w =
      Result.ok (.cont (put ix w (parent (get21 ix i)),k,buf,out.1,out.2,
        Usize.wrapping_add i 2#usize,inc w))

theorem double_short (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n)
    (alone : inc i < n → parent (get21 ix (inc i)) ≠ parent (get21 ix i))
    (short : nextAt k > Slice.len nodes.1) :
    ∃ u v, parent_pair_level_loop.body sha s n (Slice.len nodes.1) src.1 nodes.1 src.2 nodes.2
      ix k buf dst.1 dst.2 i w = Result.ok (.done (ix,k,buf,u,v,i,w))

theorem fill_left (buf : PrefixedNode) (ht : tag buf) (sib : Slice U8) (len : sib.val.length = 32)
    (b : Digest) (bs : bytes sib.val = octets b) :
    ∃ a back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) buf {start := 8#usize,«end» := 40#usize}
      = Result.ok (a,back) ∧ core.slice.Slice.copy_from_slice core.marker.CopyU8 a sib = Result.ok sib ∧
      tag (back sib) ∧ Prefixed (back sib) b
```

</details>

<details>
<summary>DoubleRead.lean</summary>

[Source](refine/DoubleRead.lean)

```lean
theorem double_lone (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n)
    (alone : inc i < n → parent (get21 ix (inc i)) ≠ parent (get21 ix i))
    (hk : k.val+32 ≤ nodes.1.val.length) (hk' : k.val+32 ≤ nodes.2.val.length)
    (x : Cell) (a b : Digest) (ha : Holds true src i x)
    (hb : bytes ((nodes.1.val.drop k.val).take 32) = octets a)
    (hc : bytes ((nodes.2.val.drop k.val).take 32) = octets b)
    (ht : tag buf) :
    let out := storeNode true dst w (H (sideKey (get21 ix i) x.a a)) (H (sideKey (get21 ix i) x.b b))
    ∃ buf', tag buf' ∧ parent_pair_level_loop.body sha s n (Slice.len nodes.1)
      src.1 nodes.1 src.2 nodes.2 ix k buf dst.1 dst.2 i w =
      Result.ok (.cont (put ix w (parent (get21 ix i)),nextAt k,buf',out.1,out.2,inc i,inc w))
```

</details>

<details>
<summary>Drive.lean</summary>

[Source](refine/Drive.lean)

```lean
theorem drive_end (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (w : Usize) :
    drive d s n k src dst nodes ix buf n w = Result.ok (ix,k,buf,dst,n,w)

theorem drive_join (H : Bytes → Block) (hash : SHA H) (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n) (hj : inc i < n)
    (same : parent (get21 ix (inc i)) = parent (get21 ix i)) (x y : Cell)
    (ha : Holds d src i x) (hb : Holds d src (inc i) y) :
    drive d s n k src dst nodes ix buf i w =
      drive d s n k src (storeNode d dst w (H (branch x.a y.a)) (H (branch x.b y.b)))
        nodes (put ix w (parent (get21 ix i))) buf (inc (inc i)) (inc w)

theorem drive_short (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n)
    (alone : inc i < n → parent (get21 ix (inc i)) ≠ parent (get21 ix i))
    (short : nextAt k > Slice.len nodes.1) :
    ∃ out, drive d s n k src dst nodes ix buf i w = Result.ok (ix,k,buf,out,i,w)

theorem drive_lone (H : Bytes → Block) (hash : SHA H) (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (hw : w.val < 21) (hn : n.val ≤ 21) (hi : i < n)
    (alone : inc i < n → parent (get21 ix (inc i)) ≠ parent (get21 ix i))
    (hk : k.val+32 ≤ nodes.1.val.length) (hk' : k.val+32 ≤ nodes.2.val.length)
    (x : Cell) (a b : Digest) (ha : Holds d src i x)
    (hb : bytes ((nodes.1.val.drop k.val).take 32) = octets a)
    (hc : bytes ((nodes.2.val.drop k.val).take 32) = octets b)
    (ht : tag buf) :
    ∃ buf', tag buf' ∧ drive d s n k src dst nodes ix buf i w =
      drive d s n (nextAt k) src (storeNode d dst w (H (sideKey (get21 ix i) x.a a))
        (H (sideKey (get21 ix i) x.b b))) nodes (put ix w (parent (get21 ix i))) buf' (inc i) (inc w)
```

</details>

<details>
<summary>Sweep.lean</summary>

[Source](refine/Sweep.lean)

```lean
theorem hop_order {nodes : Slots} {x : Cell} {xs ys : List Cell} {k l : ℕ} {a b : Bytes}
    (h : Hop nodes x k xs ys l a b) (ord : Sorted (x::xs)) :
    Sorted ys ∧ (∀ z ∈ ys, x.key.val/2 < z.key.val/2) ∧ ys.length ≤ xs.length

theorem sweep_order {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs : List Cell}
    {k : ℕ} {keys : List Bytes} {r : Answer} (h : Sweep H d nodes xs k keys r)
    (ord : Sorted xs) : ∀ ys l, r = some (ys,l) →
      Sorted ys ∧ (∀ z ∈ ys, ∃ x ∈ xs, z.key.val = x.key.val/2)
```

</details>

<details>
<summary>Iteration.lean</summary>

[Source](refine/Iteration.lean)

```lean
theorem alone_read {d : Bool} {ix : Keys} {src : Bank} {n i : Usize} {x : Cell} {xs : List Cell}
    (e : get21 ix i = x.key) (t : Span d ix src n (inc i) xs) (h : Alone x xs) :
    inc i < n → parent (get21 ix (inc i)) ≠ parent (get21 ix i)

theorem iteration (H : Bytes → Block) (hash : SHA H) (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (x : Cell) (xs : List Cell) (span : Span d ix src n i (x::xs))
    (hn : n.val ≤ 21) (wi : w.val ≤ i.val) (ht : tag buf)
    (safe : Safe nodes) (hk : k.val ≤ nodes.1.val.length) :
    (Alone x xs ∧ nodes.1.val.length < k.val+32 ∧
      ∃ out, drive d s n k src dst nodes ix buf i w = Result.ok (ix,k,buf,out,i,w)) ∨
    ∃ ys, ∃ l : Usize, ∃ a b, ∃ j : Usize, ∃ v, Hop nodes x k.val xs ys l.val a b ∧
      tag v ∧ (inc w).val ≤ j.val ∧ l.val ≤ nodes.1.val.length ∧
      Span d (put ix w (parent x.key)) src n j ys ∧
      drive d s n k src dst nodes ix buf i w = drive d s n l src (storeNode d dst w (H a) (H b))
        nodes (put ix w (parent x.key)) v j (inc w)
```

</details>

<details>
<summary>Level.lean</summary>

[Source](refine/Level.lean)

```lean
theorem retain {d : Bool} {ix ix' : Keys} {dst out : Bank} {w : Usize} {p : U32} {a b : Block}
    (hw : w.val < 21)
    (h : Saved d (put ix w p) (storeNode d dst w a b) (inc w) ix' out) :
    Saved d ix dst w ix' out

theorem sweep_loop (H : Bytes → Block) (hash : SHA H) (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (i w : Usize)
    (xs : List Cell) (span : Span d ix src n i xs) (ord : Sorted xs)
    (hn : n.val ≤ 21) (wi : w.val ≤ i.val) (ht : tag buf) (tags : Tagged d dst)
    (safe : Safe nodes) (hk : k.val ≤ nodes.1.val.length) :
    ∃ ix' l v out j m ks r, drive d s n k src dst nodes ix buf i w = Result.ok (ix',l,v,out,j,m) ∧
      Sweep H d nodes xs k.val ks r ∧
      match r with
      | none => j ≠ n
      | some (ys,u) => j = n ∧ u = l.val ∧ Saved d ix dst w ix' out ∧
          Complete d nodes w ix' l v out m ys
```

</details>

<details>
<summary>Swap.lean</summary>

[Source](refine/Swap.lean)

```lean
theorem level_parity (lev : Usize) : evenLevel lev ↔ lev.val % 2 = 0

theorem stages_end (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (lev : Usize)
    (endLev : lev.val = 21) :
    stages d s n k src dst nodes ix buf lev = Result.ok (ix,dst,n,src,k,lev)

theorem stages_step (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (lev : Usize)
    (lt : lev.val < 21) (ix' : Keys) (l : Usize) (v : PrefixedNode) (out : Bank) (j m : Usize)
    (run : drive d s n k src dst nodes ix buf 0#usize 0#usize = Result.ok (ix',l,v,out,j,m)) :
    stages d s n k src dst nodes ix buf lev =
      if j = n then stages d s m l out src nodes ix' v (inc lev)
      else Result.ok (ix',if evenLevel lev then src else out,n,
        if evenLevel lev then out else src,k,lev)
```

</details>

<details>
<summary>Traversal.lean</summary>

[Source](refine/Traversal.lean)

```lean
theorem traversal (H : Bytes → Block) (hash : SHA H) (d : Bool) (s : SolanaDigest) (n k : Usize)
    (src dst : Bank) (nodes : Slots) (ix : Keys) (buf : PrefixedNode) (lev : Usize)
    (xs : List Cell) (span : Span d ix src n 0#usize xs) (ord : Sorted xs)
    (hn : n.val ≤ 21) (ht : tag buf) (t : Tagged d src) (tags : Tagged d dst)
    (safe : Safe nodes) (hk : k.val ≤ nodes.1.val.length) (depth : ℕ) (len : lev.val + depth = 21) :
    ∃ ix' a m b l z ks r, stages d s n k src dst nodes ix buf lev = Result.ok (ix',a,m,b,l,z) ∧
      Traverse H d nodes depth xs k.val ks r ∧
      match r with
      | none => z.val < 21
      | some (ys,u) => z.val = 21 ∧ u = l.val ∧ u ≤ nodes.1.val.length ∧
          m.val ≤ 21 ∧ Span d ix' b m 0#usize ys

theorem traverse_order {H : Bytes → Block} {d : Bool} {nodes : Slots} {depth k : ℕ}
    {xs : List Cell} {keys : List Bytes} {r : Answer} (h : Traverse H d nodes depth xs k keys r)
    (ord : Sorted xs) : ∀ ys l, r = some (ys,l) →
      Sorted ys ∧ (∀ z ∈ ys, ∃ x ∈ xs, z.key.val = x.key.val / 2^depth)
```

</details>

<details>
<summary>Routes.lean</summary>

[Source](refine/Routes.lean)

```lean
theorem routed_step (H : Bytes → Block) (d : Bool) {nodes : Slots} {x : Cell}
    {xs ys : List Cell} {k l : ℕ} {a b : Bytes} (hop : Hop nodes x k xs ys l a b)
    (ord : Sorted (x::xs)) (z : Cell) (hz : z ∈ x::xs) :
    Routed H d (calls d a b) z (up H x a b) ∨ z ∈ ys

theorem routes {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs : List Cell}
    {k : ℕ} {keys : List Bytes} {r : Answer} (h : Sweep H d nodes xs k keys r)
    (ord : Sorted xs) : ∀ ys l, r = some (ys,l) → ∀ x ∈ xs, ∃ y ∈ ys, Routed H d keys x y

theorem routes_checked {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs : List Cell}
    {depth k : ℕ} {ks : List Bytes} {r : Answer} (h : Traverse H d nodes depth xs k ks r)
    (ord : Sorted xs) (t : Trace) (recorded : ∀ key ∈ ks, event H key ∈ t)
    (idx : ℕ) (data : Bytes) (b : Bool) (valid : b → d) :
    ∀ ys l, r = some (ys,l) → ∀ x ∈ xs, ∀ n, x.key.val = idx / 2^n →
      Checked t (lane x b) (Strict.Run.path idx n) data →
      ∃ y ∈ ys, Checked t (lane y b) (Strict.Run.path idx (n+depth)) data
```

</details>

<details>
<summary>PaddingWord.lean</summary>

[Source](refine/PaddingWord.lean)

```lean
theorem word64_zero (a : WordBytes) :
    core.num.U64.from_le_bytes a = 0#u64 ↔ a.val = List.replicate 8 0#u8

theorem padding_tail (nodes : Slice U8) (k : Usize) (hk : k.val ≤ nodes.val.length) :
    ∃ rem, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      nodes { start := k } = Result.ok rem ∧ rem.val = nodes.val.drop k.val

theorem zero_split (xs : List U8) (h : 8 ≤ xs.length) :
    zeroPad xs ↔ zeroPad (xs.take 8) ∧ zeroPad (xs.drop 8)

theorem or_zero (x y : U64) : (x ||| y) = 0#u64 ↔ x = 0#u64 ∧ y = 0#u64
```

</details>

<details>
<summary>Padding.lean</summary>

[Source](refine/Padding.lean)

```lean
theorem first_word (a : Slice U8) (h : 8 ≤ a.val.length) :
    core.num.U64.from_le_bytes (Array.make 8#usize
      [atByte a 0,atByte a 1,atByte a 2,atByte a 3,
      atByte a 4,atByte a 5,atByte a 6,atByte a 7]) = 0#u64 ↔ zeroPad (a.val.take 8)

theorem pad_one (a : Slice U8) (n : ℕ) (len : a.val.length = 8*n) :
    padding_check_loop a = Result.ok (paddingVerdict (zeroPad a.val))
```

</details>

<details>
<summary>PaddingPair.lean</summary>

[Source](refine/PaddingPair.lean)

```lean
theorem pad_two (a b : Slice U8) (n : ℕ) (len : a.val.length = 8*n) (len' : b.val.length = 8*n) :
    padding_pair_check_loop a b = Result.ok (paddingVerdict (zeroPad a.val ∧ zeroPad b.val))

theorem padding (a b : Slice U8) (k : Usize) (len : a.val.length = b.val.length)
    (le : k.val ≤ a.val.length) (div : 8 ∣ a.val.length - k.val) :
    padding_check a k = Result.ok (paddingVerdict (zeroPad (a.val.drop k.val))) ∧
    padding_pair_check a b k =
      Result.ok (paddingVerdict (zeroPad (a.val.drop k.val) ∧ zeroPad (b.val.drop k.val)))
```

</details>

<details>
<summary>Order.lean</summary>

[Source](refine/Order.lean)

```lean
theorem pred_val (j : Usize) (hj : 0 < j.val) : (predIx j).val = j.val - 1

theorem order_loop (ix : Keys) (n i : Usize) (hi : 0 < i.val) (hn : n.val ≤ 21) :
    ∃ j, strict_order_loop ix n i = Result.ok j ∧ (¬j < n ↔ Increasing ix n i)

theorem order_test (ix : Keys) (n : Usize) (hn : n.val ≤ 21) :
    strict_order ix n = Result.ok (paddingVerdict (Increasing ix n 1#usize))

theorem span_key {d : Bool} {ix : Keys} {src : Bank} {n i : Usize} {xs : List Cell}
    (h : Span d ix src n i xs) (j : Usize) (le : i.val ≤ j.val) (lt : j < n) :
    ∃ x ∈ xs, get21 ix j = x.key

theorem span_lt {d : Bool} {ix : Keys} {src : Bank} {n i : Usize} {xs : List Cell}
    (h : Span d ix src n i xs) (ord : Sorted xs) (j k : Usize)
    (le : i.val ≤ j.val) (lt : j.val < k.val) (kn : k < n) :
    (get21 ix j).val < (get21 ix k).val
```

</details>

<details>
<summary>Top.lean</summary>

[Source](refine/Top.lean)

```lean
theorem sweep_align {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs : List Cell}
    {k : ℕ} {ks : List Bytes} {r : Answer} (h : Sweep H d nodes xs k ks r) (aligned : 32 ∣ k) :
    ∀ ys l, r = some (ys,l) → 32 ∣ l ∧ (xs ≠ [] → ys ≠ [])

theorem traverse_align {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs : List Cell}
    {depth k : ℕ} {ks : List Bytes} {r : Answer} (h : Traverse H d nodes depth xs k ks r)
    (aligned : 32 ∣ k) (live : xs ≠ []) :
    ∀ ys l, r = some (ys,l) → 32 ∣ l ∧ ys ≠ []

theorem at_top {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs ys : List Cell}
    {ks : List Bytes} {l : ℕ} (h : Traverse H d nodes 21 xs 0 ks (some (ys,l)))
    (ord : Sorted xs) (range : Bounded xs) (live : xs ≠ []) :
    32 ∣ l ∧ ∃ y, ys = [y] ∧ y.key = 0#u32

theorem top_span {d : Bool} {ix : Keys} {src : Bank} {m : Usize} {y : Cell}
    (sp : Span d ix src m 0#usize [y]) (eq : y.key = 0#u32) :
    m = 1#usize ∧ get21 ix 0#usize = 0#u32 ∧ Holds d src 0#usize y

theorem all_paths {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs : List Cell}
    {ks : List Bytes} {l : ℕ} {y : Cell} (h : Traverse H d nodes 21 xs 0 ks (some ([y],l)))
    (ord : Sorted xs) : Authenticated H d xs ks y
```

</details>

<details>
<summary>Root.lean</summary>

[Source](refine/Root.lean)

```lean
theorem octets_injective : Function.Injective octets

theorem root_read (law : RootLaw) (pn : PrefixedNode) (a : Digest) (r : Block) (h : Prefixed pn a) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) pn { start := 8#usize, «end» := 40#usize }
      = Result.ok s ∧ core.cmp.impls.PartialEqShared.ne
        (Slice.Insts.CoreCmpPartialEqArray 32#usize core.cmp.PartialEqU8) s r =
        Result.ok (decide (a ≠ value r))

theorem root_copy (first last : PrefixedNode) (d : Digest) (h : Prefixed last d) :
    ∃ u back s,
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) first {start := 8#usize,«end» := 40#usize}
        = Result.ok (u,back) ∧
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) last {start := 8#usize,«end» := 40#usize}
        = Result.ok s ∧ core.slice.Slice.copy_from_slice core.marker.CopyU8 u s = Result.ok s ∧
      bytes ((back s).val.drop 8) = octets d

theorem last_ok {d : Bool} {ix : Keys} {src : Bank} {n : Usize} {xs : List Cell}
    (span : Span d ix src n 0#usize xs) (ord : Sorted xs) (range : Bounded xs)
    (hn : n.val ≤ 21) (pos : 0 < n.val) :
    Array.index_usize ix (predIx n) = Result.ok (get21 ix (predIx n)) ∧
    ¬ get21 ix (predIx n) ≥ U32.wrapping_shl 1#u32 (UScalar.cast .U32 TREE_LEVELS) ∧
    strict_order ix n = Result.ok (.Ok ())

theorem repeated_tag (d : Bool) (v : PrefixedNode) (hv : tag v) :
    Tagged d (Array.repeat 21#usize v,Array.repeat 21#usize v)
```

</details>

<details>
<summary>Verdict.lean</summary>

[Source](refine/Verdict.lean)

```lean
theorem copied_read (law : RootLaw) (pn : PrefixedNode) (a : Digest) (r : Block)
    (h : bytes (pn.val.drop 8) = octets a) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) pn { start := 8#usize, «end» := 40#usize }
      = Result.ok s ∧ compareRoot s r = Result.ok (decide (a ≠ value r))

theorem prepared_loop (H : Bytes → Block) (hash : SHA H) (d : Bool) (s : SolanaDigest)
    (ix : Keys) (src : Bank) (n : Usize) (nodes : Slots) (xs : List Cell)
    (ready : Prepared d ix src n nodes xs) (v : PrefixedNode) (t : tag v) :
    ∃ i a m b l z ks, stages d s n 0#usize src (Array.repeat 21#usize v,Array.repeat 21#usize v)
      nodes ix v 0#usize = Result.ok (i,a,m,b,l,z) ∧
      ((z ≠ TREE_LEVELS ∧ Traverse H d nodes 21 xs 0 ks none) ∨
       ∃ y, z = TREE_LEVELS ∧ m = 1#usize ∧ get21 i 0#usize = 0#u32 ∧ Holds d b 0#usize y ∧
         Traverse H d nodes 21 xs 0 ks (some ([y],l.val)) ∧ y.key = 0#u32 ∧
         Authenticated H d xs ks y ∧ 32 ∣ l.val ∧ l.val ≤ nodes.1.val.length)
```

</details>

<details>
<summary>PairVerdict.lean</summary>

[Source](refine/PairVerdict.lean)

```lean
theorem pair_verdict (H : Bytes → Block) (hash : SHA H) (law : RootLaw) (s : SolanaDigest)
    (r q : Block) (ix : Keys) (src : Bank) (n : Usize) (nodes : Slots) (xs : List Cell)
    (ready : Prepared true ix src n nodes xs) :
    ∃ ks result j u v, verify_parents_pair_prefixed_f5 sha s r q ix src.1 src.2 n nodes.1 nodes.2 =
      Result.ok (result,j,u,v) ∧ Report H true nodes xs r q ks result
```

</details>

<details>
<summary>SingleVerdict.lean</summary>

[Source](refine/SingleVerdict.lean)

```lean
theorem single_verdict (H : Bytes → Block) (hash : SHA H) (law : RootLaw) (s : SolanaDigest)
    (r : Block) (ix : Keys) (src : Bank) (n : Usize) (nodes : Slots) (xs : List Cell)
    (ready : Prepared false ix src n nodes xs) :
    ∃ ks result j u, verify_parents_prefixed_f5 sha s r ix src.1 n nodes.1 =
      Result.ok (result,j,u) ∧ Report H false nodes xs r r ks result
```

</details>

<details>
<summary>LeafBytes.lean</summary>

[Source](refine/LeafBytes.lean)

```lean
theorem usize_add_result (x y z : Usize) (h : x.val + y.val = z.val) :
    (x + y : Result Usize) = .ok z

theorem usize_mul_result (x y z : Usize) (h : x.val * y.val = z.val) :
    (x * y : Result Usize) = .ok z

theorem usize_wrapping_add_eq (x y z : Usize) (h : x.val + y.val = z.val) :
    Usize.wrapping_add x y = z

theorem first_len : C1_LEAF_BYTES = Result.ok 512#usize

theorem second_len : C2_LEAF_BYTES = Result.ok 160#usize

theorem folded_len : FOLDED_LEAF_BYTES = Result.ok 160#usize

theorem fold_offset : batch_leaf_into_f5.FOLD_OFF = Result.ok 736#usize

theorem leaf_slice (q : Slice U8) (i j : Usize) (h : i.val ≤ j.val) (hj : j.val ≤ q.val.length) :
    ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      q { start := i, «end» := j } = Result.ok s ∧
      bytes s.val = slice (bytes q.val) i.val (j.val-i.val)

theorem key_three (a b c : Slice U8) :
    keyBytes (Array.to_slice (Array.make 3#usize [a,b,c])) =
      bytes a.val ++ bytes b.val ++ bytes c.val
```

</details>

<details>
<summary>Leaves.lean</summary>

[Source](refine/Leaves.lean)

```lean
theorem leaf_hashes (H : Bytes → Block) (hash : SHA H) (s : SolanaDigest)
    (q : Slice U8) (hq : q.val.length = 928) (out : Block) :
    let keys := leafKeys (bytes q.val)
    batch_leaf_into_f5 sha s 0#usize q out = Result.ok (H keys.1) ∧
    batch_leaf_into_f5 sha s 1#usize q out = Result.ok (H keys.2.1) ∧
    batch_leaf_into_f5 sha s 2#usize q out = Result.ok (H keys.2.2)

theorem leaf_format (x : Bytes) (len : x.length = 928) :
    leaf (leafKeys x).1 ∧ leaf (leafKeys x).2.1 ∧ leaf (leafKeys x).2.2

theorem wire_leaves (x : Bytes) (j : Fin 21) :
    leafKeys (slice x (12952 + 928*j.val) 928) = openingsAt x j
```

</details>

<details>
<summary>Words.lean</summary>

[Source](refine/Words.lean)

```lean
theorem count_seen {a : Keys} {n : Usize} (h : Good a n) :
    (seen a n).toFinset.card = n.val

theorem read_full (m : ℕ) (xs : List U32) (s : Finset U32) (full : s.card = 21) :
    readWords m xs s = some s

theorem read_next (m : ℕ) (c : U32) (xs : List U32) (s : Finset U32) (lt : s.card < 21) :
    readWords (m+1) (c::xs) s = readWords m xs (insert c s)

theorem push_set (xs : List U32) (c : U32) :
    (pushWord xs c).toFinset = insert c xs.toFinset

theorem good_step (b : Block) (a : Keys) (n draws i : Usize)
    (ok : Good a n) (hn : n.val < 21) (hd : draws.val < 64) (hi : i.val < 8) :
    ∃ a' n', TranscriptF5.queries_loop0_loop0.body b a n draws i =
      Result.ok (.cont (a',n',inc draws,inc i)) ∧ Good a' n' ∧
      seen a' n' = pushWord (seen a n) (queryWord b i)

theorem words_loop (b : Block) (a : Keys) (n draws i : Usize) (k : ℕ)
    (ok : Good a n) (hd : draws.val+k ≤ 64) (hi : i.val+k = 8) :
    ∃ u v w stop, TranscriptF5.queries_loop0_loop0 a n draws b i = Result.ok (u,v,w,stop) ∧
      Good u v ∧ (if stop then v.val = 21 else w.val = draws.val+k) ∧
      ∀ (m : ℕ) tail, readWords (k+m) (words b i k ++ tail) (seen a n).toFinset =
        readWords m tail (seen u v).toFinset
```

</details>

<details>
<summary>Blocks.lean</summary>

[Source](refine/Blocks.lean)

```lean
theorem block_body (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (a : Keys) (n draws iter : Usize) (buf : Array U8 33#usize) (old d : Block)
    (hi : iter.val < 8) (u : Keys) (v w : Usize) (stop : Bool)
    (run : TranscriptF5.queries_loop0_loop0 a n draws (H (suffix d 1)) 0#usize =
      Result.ok (u,v,w,stop)) :
    ∃ buf', TranscriptF5.queries_loop0.body sha s a n draws buf old d iter =
      Result.ok (if stop then .done (u,v,H (suffix d 2))
        else .cont (u,v,w,buf',H (suffix d 1),H (suffix d 2),inc iter))

theorem blocks_loop (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (a : Keys) (n draws iter : Usize) (buf : Array U8 33#usize) (old d : Block)
    (k : ℕ) (hi : iter.val+k = 8) (hd : draws.val+8*k = 64) (ok : Good a n) :
    ∃ u v p, TranscriptF5.queries_loop0 sha s a n draws buf old d iter =
      Result.ok (u,v,afterBlocks H p d) ∧ Good u v ∧ p ≤ k ∧ (0 < k → 0 < p) ∧
      (p < k → v.val = 21) ∧
      readWords (8*k) (outputs H p d) (seen a n).toFinset = some (seen u v).toFinset
```

</details>

<details>
<summary>Queries.lean</summary>

[Source](refine/Queries.lean)

```lean
theorem scan_calls (H : Bytes → Block) (p : ℕ) (d : Block) (keys : List Bytes)
    (mem : ∀ k ∈ queryCalls H p d, k ∈ keys) :
    scanBlocks (keys.map (event H)) p (value d) = some (value (afterBlocks H p d))

theorem queries (H : Bytes → Block) (h : SHA H) (st : State) (data : Slice U8)
    (len : data.val.length < 2^32) :
    let key := absorbKey st 34#u8 data
    let d := H key
    ∃ u v, ∃ last : Fin 8, let p := last.val+1
      let z := afterBlocks H p d
      TranscriptF5.queries sha st 34#u8 data = Result.ok (queryResult u v,{st with state := z}) ∧
      Good u v ∧ (v.val < 21 → p = 8) ∧
      readWords 64 (outputs H p d) ∅ = some (seen u v).toFinset ∧
      ∀ (x claims : Bytes) (stops : Stops), stops.scan = last →
        frameBytes x claims 34 = some (frame 34#u8 data) →
        ∀ (keys pre post : List Bytes), keys = post ++ (queryCalls H p d).reverse ++ key::pre →
          ∀ b : Script keys.length, (b (stageOf 34).1 (stageOf 34).2).pos.val = pre.length →
          step (keys.map (event H)) b x claims stops (value st.state) 34 = some (value z)
```

</details>

<details>
<summary>Carry.lean</summary>

[Source](refine/Carry.lean)

```lean
theorem carry_digit (a : U64) (ha : a.val < 2^48) :
    CanonM31 (digit a) ∧ (carry a).val < 2^18 ∧
      a.val = (digit a).val + 2147483647 * (carry a).val

theorem weighted_byte (x : Bytes) (i n : ℕ) :
    weighted x i (n+1) = (x[i]?.getD 0).toNat + 256 * weighted x (i+1) n

theorem weighted_word (x : Bytes) (i n : ℕ) :
    weighted x i (n+4) = Payload.word x i + 4294967296 * weighted x (i+4) n

theorem digest_number (b : Block) :
    (value b).val = weighted (bytes b.val) 0 32
```

</details>

<details>
<summary>SamplerRows.lean</summary>

[Source](refine/SamplerRows.lean)

```lean
theorem row0_val (x : WideWords) (h : SmallWords x) :
    (row0 x).val = binomial0 x

theorem row1_val (x : WideWords) (h : SmallWords x) (c : U64) (hc : c.val < 2^18) :
    (row1 x c).val = c.val + binomial1 x

theorem row2_val (x : WideWords) (h : SmallWords x) (c : U64) (hc : c.val < 2^18) :
    (row2 x c).val = c.val + binomial2 x

theorem row3_val (x : WideWords) (h : SmallWords x) (c : U64) (hc : c.val < 2^18) :
    (row3 x c).val = c.val + binomial3 x

theorem row4_val (x : WideWords) (h : SmallWords x) (c : U64) (hc : c.val < 2^18) :
    (row4 x c).val = c.val + binomial4 x

theorem binomial_bounds (x : WideWords) (h : SmallWords x) :
    binomial0 x < 2^48 ∧ binomial1 x + 2^18 < 2^48 ∧ binomial2 x + 2^18 < 2^48 ∧
    binomial3 x + 2^18 < 2^48 ∧ binomial4 x + 2^18 < 2^48
```

</details>

<details>
<summary>SampleMod.lean</summary>

[Source](refine/SampleMod.lean)

```lean
theorem expand_number (x : WideWords) :
    ∃ u, number x = binomial0 x + 2147483647 * (binomial1 x + 2147483647 * (binomial2 x + 2147483647 * (binomial3 x + 2147483647 * (binomial4 x)))) +
      2147483647^5 * u

theorem digit_bound (t : Quintic) (h : CanonF t) : digits t < p^5

theorem digits_five (a b c d e : U32) :
    digits (five a b c d e) = a.val + 2147483647 * (b.val + 2147483647 *
      (c.val + 2147483647 * (d.val + 2147483647 * e.val)))

theorem sample_mod (x : WideWords) (h : SmallWords x) :
    CanonF (sampleWords x) ∧ digits (sampleWords x) = number x % p^5
```

</details>

<details>
<summary>SampleRead.lean</summary>

[Source](refine/SampleRead.lean)

```lean
theorem raw_small (b : Block) : SmallWords (rawWords b)

theorem raw_number (b : Block) : number (rawWords b) = (value b).val

theorem raw_read (b : Block) (i j : Usize) (e : i.val+4 = j.val) (bound : j.val ≤ 32) :
    ∃ s y, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) b { start := i, «end» := j } = Result.ok s ∧
      core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s =
        Result.ok (.Ok y) ∧ UScalar.cast .U64 (core.num.U32.from_le_bytes y) = raw b i.val
```

</details>

<details>
<summary>Ordinary.lean</summary>

[Source](refine/Ordinary.lean)

```lean
theorem sample_bytes (b : Block) :
    ordinary_sample_f b = Result.ok (sampleWords (rawWords b))

theorem ordinary_mod (b : Block) :
    ∃ t, ordinary_sample_f b = Result.ok t ∧ CanonF t ∧ digits t = (value b).val % p^5
```

</details>

<details>
<summary>Reduction.lean</summary>

[Source](refine/Reduction.lean)

```lean
theorem basis_digits (t : Quintic) (can : CanonF t) :
    (sampleBasis.symm (absF t)).val = digits t

theorem ordinary_reduce (b : Block) :
    ∃ t, ordinary_sample_f b = Result.ok t ∧ CanonF t ∧ absF t = RO.reduce sampleBasis (value b)
```

</details>

<details>
<summary>Square.lean</summary>

[Source](refine/Square.lean)

```lean
theorem twice_fit {x : U64} {a : M} {n : ℕ} (hx : Fits x n a)
    (bound : 2*n < 18446744073709551616) :
    Fits (U64.wrapping_mul 2#u64 x) (2*n) (2*a)

theorem eval_square (a b c d e : M) :
    let s := 2*(b*e+c*d)
    let t := 2*(c*e)+d*d
    let u := 2*(d*e)
    let v := e*e
    eval5 (a*a+6*s) (2*(a*b)+s+6*t) (2*(a*c)+b*b+t+6*u)
      (2*(a*d+b*c)+u+6*v) (2*(a*e+b*d)+c*c+v) = eval5 a b c d e ^ 2

theorem f_square (x : Quintic) (hx : CanonF x) :
    ∃ z, Quintic.square x = Result.ok z ∧ CanonF z ∧ absF z = absF x ^ 2
```

</details>

<details>
<summary>CircleDraw.lean</summary>

[Source](refine/CircleDraw.lean)

```lean
theorem base_value (x : Quintic) (hx : CanonF x) : UpperZero x ↔ absF x ∈ Record.excluded

theorem upper_zero (x : Quintic) :
    (((limb x 1 ||| limb x 2) ||| limb x 3) ||| limb x 4) = 0#u32 ↔ UpperZero x

theorem den_ne (t : F) : t^2 + 1 ≠ 0

theorem circle_draw (law : OptionLaws) (x : Quintic) (hx : CanonF x) :
    ∃ r, circle_point_from_param_f x = Result.ok r ∧
      (r = none ↔ absF x ∈ Record.excluded) ∧ ∀ u, r = some u → onCircle (absF x) u
```

</details>

<details>
<summary>Retry.lean</summary>

[Source](refine/Retry.lean)

```lean
theorem retry_input (buf : Scratch) (d : Block) (k c : U8) (h : Ready buf d k) :
    ∃ v s, Array.update buf 34#usize c = Result.ok v ∧ Ready v d k ∧
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) v { «end» := 35#usize } =
        Result.ok s ∧ bytes s.val = attemptKey d k c.val

theorem draw_index (k : U8) (h : k.val < 3) : (drawIx k).val = k.val

theorem put_draw {α : Type} (a : Array α 3#usize) (k : U8) (h : k.val < 3) (x : α) :
    Array.update a (drawIx k) x = Result.ok (Aeneas.Std.Array.set a (drawIx k) x)

theorem attempt_body (H : Bytes → Block) (h : SHA H) (law : OptionLaws) (s : SolanaDigest)
    (d : Block) (k c : U8) (buf : Scratch) (old : Block) (pts : Points) (ct : Counters)
    (ready : Ready buf d k) (hk : k.val < 3) (hc : c.val < 16) :
    let block := H (attemptKey d k c.val)
    let t := parameter H d k c.val
    ∃ v, Ready v d k ∧
      ((t ∈ Record.excluded ∧ sample_ood_f_simul_loop0_loop0.body sha s pts ct k buf old c =
        Result.ok (.cont (v,block,bump c))) ∨
       (t ∉ Record.excluded ∧ ∃ u, onCircle t u ∧
        sample_ood_f_simul_loop0_loop0.body sha s pts ct k buf old c =
          Result.ok (.done (v,block,Aeneas.Std.Array.set pts (drawIx k) u,Aeneas.Std.Array.set ct (drawIx k) c,true))))
```

</details>

<details>
<summary>RetryLoop.lean</summary>

[Source](refine/RetryLoop.lean)

```lean
theorem retry_loop (H : Bytes → Block) (h : SHA H) (law : OptionLaws) (s : SolanaDigest)
    (d : Block) (k c : U8) (buf : Scratch) (old : Block) (pts : Points) (ct : Counters)
    (ready : Ready buf d k) (hk : k.val < 3) (hc : c.val ≤ 16) :
    ∃ v b, Ready v d k ∧
      ((Miss H d k c.val 16 ∧ sample_ood_f_simul_loop0_loop0 sha s buf old pts ct k c =
        Result.ok (v,b,pts,ct,false)) ∨
       ∃ u j, First H d k c.val j u ∧
        sample_ood_f_simul_loop0_loop0 sha s buf old pts ct k c =
          Result.ok (v,b,Aeneas.Std.Array.set pts (drawIx k) u,Aeneas.Std.Array.set ct (drawIx k) j,true))

theorem outside_prefix {X Y : Type} (s : Finset Y) (f : X → Y) (x : ℕ → X)
    (stop : ℕ) (good : f (x stop) ∉ s) (start m : ℕ)
    (lo : start ≤ stop) (lt : stop < start+m)
    (miss : ∀ n, start ≤ n → n < stop → f (x n) ∈ s)
    (probe : Fin m → Option X) (seen : ∀ i : Fin m, start+i.val ≤ stop → probe i = some (x (start+i.val))) :
    Partial.outside s f m probe = some ⟨f (x stop),good⟩
```

</details>

<details>
<summary>Outside.lean</summary>

[Source](refine/Outside.lean)

```lean
theorem outside_first {H : Bytes → Block} {d : Block} {k c : U8} {u : QuinticCirclePoint}
    (ok : First H d k 0 c u) (probe : Fin 16 → Option Digest)
    (seen : ∀ i : Fin 16, i.val ≤ c.val → probe i = some (value (H (attemptKey d k i.val)))) :
    Partial.outside Record.excluded (RO.reduce sampleBasis) 16 probe =
      some ⟨parameter H d k c.val,ok.2.2.2.1⟩

theorem outside_log (H : Bytes → Block) (d : Block) (k c : U8) (u : QuinticCirclePoint)
    (ok : First H d k 0 c u) (keys : List Bytes)
    (logged : ∀ a ∈ attempts d k (c.val+1), a ∈ keys) :
    Partial.outside Record.excluded (RO.reduce sampleBasis) 16
      (fun i => (keys.map (event H)).lookup (attemptKey d k i.val)) =
      some ⟨parameter H d k c.val,ok.2.2.2.1⟩
```

</details>

<details>
<summary>Draws.lean</summary>

[Source](refine/Draws.lean)

```lean
theorem draw_loop (H : Bytes → Block) (h : SHA H) (law : OptionLaws) (s : SolanaDigest)
    (d : Block) (k : U8) (buf : Scratch) (old : Block) (pts : Points) (ct : Counters)
    (ready : ActiveDraw buf d) (hk : k.val < 3) :
    (Miss H d k 0 16 ∧ sample_ood_f_simul_loop0 sha s buf old pts ct k = Result.ok none) ∨
    ∃ u j v b, First H d k 0 j u ∧ ActiveDraw v d ∧
       sample_ood_f_simul_loop0 sha s buf old pts ct k =
       sample_ood_f_simul_loop0 sha s v b (set3 pts k u) (set3 ct k j) (bump k)

theorem point_compare (a b : QuinticCirclePoint) :
    ∃ z, QuinticCirclePoint.Insts.CoreCmpPartialEqQuinticCirclePoint.eq a b = Result.ok z ∧
      (z = true ↔ samePoint a b)

theorem set_three {α : Type} (a : Array α 3#usize) (u v w : α) :
    set3 (set3 (set3 a 0#u8 u) 1#u8 v) 2#u8 w = triple u v w
```

</details>

<details>
<summary>Counters.lean</summary>

[Source](refine/Counters.lean)

```lean
theorem write_counters (buf : Scratch) (d : Block) (h : ActiveDraw buf d) (a b c : U8) :
    ∃ u v w z, Array.update buf 32#usize 2#u8 = Result.ok u ∧
      Array.update u 33#usize a = Result.ok v ∧ Array.update v 34#usize b = Result.ok w ∧
      Array.update w 35#usize c = Result.ok z ∧ bytes z.val = stateKey d a b c

theorem draw_finish (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (d : Block) (buf : Scratch) (old : Block) (ready : ActiveDraw buf d)
    (u v w : QuinticCirclePoint) (a b c : U8) :
    sample_ood_f_simul_loop0 sha s buf old (triple u v w) (triple a b c) 3#u8 =
      Result.ok (if Different u v w then some (triple u v w,H (stateKey d a b c)) else none)
```

</details>

<details>
<summary>Absorb27.lean</summary>

[Source](refine/Absorb27.lean)

```lean
theorem absorb27 (H : Bytes → Block) (h : SHA H) (s : SolanaDigest) (state : Block)
    (data : Slice U8) :
    ∃ buf old pts ct, ActiveDraw buf (H (row27 state data)) ∧
      sample_ood_f_simul sha state data s = sample_ood_f_simul_loop0 sha s buf old pts ct 0#u8
```

</details>

<details>
<summary>Simul.lean</summary>

[Source](refine/Simul.lean)

```lean
theorem simultaneous (H : Bytes → Block) (h : SHA H) (law : OptionLaws)
    (s : SolanaDigest) (state : Block) (data : Slice U8) :
    let d := H (row27 state data)
    let r := sample_ood_f_simul sha state data s
    (Miss H d 0#u8 0 16 ∧ r = Result.ok none) ∨
    ∃ u a, First H d 0#u8 0 a u ∧ ((Miss H d 1#u8 0 16 ∧ r = Result.ok none) ∨
    ∃ v b, First H d 1#u8 0 b v ∧ ((Miss H d 2#u8 0 16 ∧ r = Result.ok none) ∨
    ∃ w c, First H d 2#u8 0 c w ∧
      r = Result.ok (if Different u v w then some (triple u v w,H (stateKey d a b c)) else none)))
```

</details>

<details>
<summary>Reseed.lean</summary>

[Source](refine/Reseed.lean)

```lean
theorem reseed_call (H : Bytes → Block) (h : SHA H) (state : Block) (s : SolanaDigest) :
    TranscriptF5.new sha s state .S2 = Result.ok ⟨H (seedKey state),s⟩

theorem retry_present (H : Bytes → Block) (d : Block) (a b c : U8)
    (keys : List Bytes) (recorded : ∀ k ∈ retries d a b c, k ∈ keys)
    (stops : Stops) (last : LastDraw stops a b c) :
    ∀ i : Fin 3, ∀ n ≤ (stops.outside i).val,
      presentHash (keys.map (event H)) (value d) [1,i.val.toUInt8,n.toUInt8] = true
```

</details>

<details>
<summary>Read27.lean</summary>

[Source](refine/Read27.lean)

```lean
theorem read27 {N : ℕ} (t : Trace) (j : Script N) (x claims : Bytes) (stops : Stops)
    (state d next z : Digest) (f : Bytes)
    (fr : frameBytes x claims 27 = some f)
    (read : input t (j (stageOf 27).1 (stageOf 27).2).pos = octets state ++ f)
    (absorb : t.lookup (octets state ++ f) = some d)
    (seen : ∀ i : Fin 3, ∀ n ≤ (stops.outside i).val,
        presentHash t d [1,i.val.toUInt8,n.toUInt8] = true)
    (out : advance t d (2 :: List.ofFn (fun i => (stops.outside i).val.toUInt8)) = some next)
    (seed : t.lookup (reseed ++ octets next) = some z) :
    step t j x claims stops state 27 = some z
```

</details>

<details>
<summary>Row27.lean</summary>

[Source](refine/Row27.lean)

```lean
theorem step27 (H : Bytes → Block) (state : Block) (data : Slice U8)
    (x claims : Bytes) (fr : frameBytes x claims 27 = some ([0,187] ++ bytes data.val))
    (stops : Stops) (a b c : U8) (last : LastDraw stops a b c)
    (keys pre post : List Bytes) :
    let d := H (row27 state data)
    let next := H (stateKey d a b c)
    keys = post ++ seedKey next :: stateKey d a b c :: ((retries d a b c).reverse ++ row27 state data :: pre) →
    ∀ j : Script keys.length, (j (stageOf 27).1 (stageOf 27).2).pos.val = pre.length →
      step (keys.map (event H)) j x claims stops (value state) 27 =
        some (value (H (seedKey next)))
```

</details>

<details>
<summary>Horner.lean</summary>

[Source](refine/Horner.lean)

```lean
theorem addend {x : U32} (h : CanonM31 x) :
    Fits (UScalar.cast .U64 x) 2147483647 (absM31 x)

theorem f_mul_add (x y w : Quintic) (hx : CanonF x) (hy : CanonF y) (hw : CanonF w) :
    ∃ z, Quintic.mul_add x y w = Result.ok z ∧ CanonF z ∧ absF z = absF x * absF y + absF w

theorem g_scale_add (x w : Decic) (y : Quintic) (hx : CanonG x) (hw : CanonG w) (hy : CanonF y) :
    ∃ z, Decic.mul_f_add x y w = Result.ok z ∧ CanonG z ∧
      absG z = absG x * algebraMap F G (absF y) + absG w
```

</details>

<details>
<summary>Cubic.lean</summary>

[Source](refine/Cubic.lean)

```lean
theorem fused_off64 : Decic.mul_add.OFF64 = Result.ok 137438953408#u64

theorem fused_off128 : Decic.mul_add.OFF128 = Result.ok 274877906816#u64

theorem g_mul_add (x y w : Decic) (hx : CanonG x) (hy : CanonG y) (hw : CanonG w) :
    ∃ z, Decic.mul_add x y w = Result.ok z ∧ CanonG z ∧ absG z = absG x * absG y + absG w

theorem cubic (x a b c d : Decic) (hx : CanonG x) (ha : CanonG a) (hb : CanonG b)
    (hc : CanonG c) (hd : CanonG d) :
    ∃ z, cubic_g x (Array.make 4#usize [a,b,c,d]) = Result.ok z ∧ CanonG z ∧
      absG z = absG a + absG b * absG x + absG c * absG x ^ 2 + absG d * absG x ^ 3
```

</details>

<details>
<summary>Coeff.lean</summary>

[Source](refine/Coeff.lean)

```lean
theorem pair_at (b : Slice U8) (laws : OptionLaws) :
    (¬ validPair (bytes b.val) ∧ Decic.from_le_bytes b = Result.ok none) ∨
    ∃ a, validPair (bytes b.val) ∧ Decic.from_le_bytes b = Result.ok (some a) ∧
      CanonG a ∧ absG a = readG (bytes b.val) 0

theorem coefficients (b : Slice U8) (len : b.val.length = 80) :
    ∃ l r : Slice U8,
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      b { «end» := 40#usize } = Result.ok l ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      b { start := 40#usize, «end» := 80#usize } = Result.ok r ∧
    bytes l.val = (bytes b.val).take 40 ∧ bytes r.val = (bytes b.val).drop 40 ∧
    readG (bytes l.val) 0 = readG (bytes b.val) 0 ∧ readG (bytes r.val) 0 = readG (bytes b.val) 1

theorem next_round (i : Usize) (hi : i.val < 6) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize (finalRange i) =
      Result.ok (some i,finalRange (inc i))
```

</details>

<details>
<summary>Quadratic.lean</summary>

[Source](refine/Quadratic.lean)

```lean
theorem restore_boundary (b a c : G) :
    restoreEval b a c 0 + restoreEval b a c 1 = b

theorem scalar_ordinary (H : Bytes → Block) (h : SHA H) (t : State) (row : U8)
    (b : Slice U8) (len : b.val.length < 2^32) :
    let d := H (absorbKey t row b)
    ∃ q, TranscriptF5.scalar_f sha t row b false =
      Result.ok (q,{t with state := H (suffix d 2)}) ∧ CanonF q ∧ absF q = ordinaryCoin H d

theorem set_draw (r : DrawArray) (i : Usize) (hi : i.val < 6) (q : Quintic) :
    let r' := Aeneas.Std.Array.set r i q
    Array.update r i q = Result.ok r' ∧ Array.index_usize r' i = Result.ok q

theorem round_slice (cert : Slice U8) (len : cert.val.length = 480) (i : Usize) (hi : i.val < 6) :
    let j := Usize.wrapping_mul 80#usize i
    ∃ b, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
       cert { start := j, «end» := Usize.wrapping_add j 80#usize } = Result.ok b ∧
       b.val.length = 80 ∧ bytes b.val = slice (bytes cert.val) (80*i.val) 80
```

</details>

<details>
<summary>RoundStep.lean</summary>

[Source](refine/RoundStep.lean)

```lean
theorem round_key (t : State) (i : Usize) (hi : i.val < 6) (b : Slice U8)
    (len : b.val.length = 80) :
    absorbKey t (RoundRow i) b = roundKey t i.val (bytes b.val)

theorem round_step (H : Bytes → Block) (h : SHA H) (laws : OptionLaws) (cert : Slice U8)
    (len : cert.val.length = 480) (i : Usize) (hi : i.val < 6)
    (t : State) (v : Decic) (hv : CanonG v) (r : DrawArray) :
    let x := slice (bytes cert.val) (80*i.val) 80
    let d := H (roundKey t i.val x)
    let run := final_rounds_g_loop.body sha cert (finalRange i) t v r
    (¬ WellFormed x ∧ run = Result.ok (.done (.Err .Parse,t))) ∨
    (WellFormed x ∧ ∃ w q, CanonG w ∧ CanonF q ∧ absF q = ordinaryCoin H d ∧
       absG w = evaluate x (absG v) (absF q) ∧
       run = Result.ok (.cont (finalRange (inc i),{t with state := H (suffix d 2)},w,
         Aeneas.Std.Array.set r i q)))
```

</details>

<details>
<summary>FinalRounds.lean</summary>

[Source](refine/FinalRounds.lean)

```lean
theorem round_loop (H : Bytes → Block) (h : SHA H) (law : OptionLaws) (cert : Slice U8)
    (len : cert.val.length = 480) (n : ℕ) (i : Usize) (hi : i.val + n = 6)
    (t : State) (v : Decic) (hv : CanonG v) (r : DrawArray) :
    let m := readFinal H (bytes cert.val) n i.val t (absG v)
    ∃ out, final_rounds_g_loop sha (finalRange i) t cert v r = Result.ok (out,m.state) ∧
      FinalMatch out m r i.val
```

</details>

<details>
<summary>Six.lean</summary>

[Source](refine/Six.lean)

```lean
theorem final_count (H : Bytes → Block) (cert : Bytes) (n i : ℕ) (t : State) (v : G) :
    let m := readFinal H cert n i t v
    m.calls.length = 3*m.coins.length ∧
    (m.result.isSome = true ↔ m.coins.length = n) ∧
    (m.result.isSome = true ↔ ∀ j < n, WellFormed (slice cert (80*(i+j)) 80))

theorem final_rounds (H : Bytes → Block) (h : SHA H) (law : OptionLaws) (cert : Slice U8)
    (len : cert.val.length = 480) (t : State) (v : Decic) (hv : CanonG v) :
    let m := readFinal H (bytes cert.val) 6 0 t (absG v)
    ∃ out, final_rounds_g sha t cert v = Result.ok (out,m.state) ∧
      match out with
      | .Err e => e = aspis_r1_cost_probe.verifier.Error.Parse ∧ m.result = none
      | .Ok (w,qs) => CanonG w ∧ m.result = some (absG w) ∧
          qs.val.map absF = m.coins ∧ (∀ q ∈ qs.val, CanonF q) ∧ m.calls.length = 18
```

</details>

<details>
<summary>Line.lean</summary>

[Source](refine/Line.lean)

```lean
theorem digest_words (b : Block) :
    digits32 (value b) = raw32 b

theorem low_index (v : Line₁ × Fin 2048) : (word v).val % 2^21 = (line v.1).val

theorem query_line (b : Block) (j : Fin 8) (i : Usize) (hi : i.val = j.val) :
    lineIndex (word.symm (digits32 (value b) j)).1 =
      queryWord b i
```

</details>

<details>
<summary>Packed.lean</summary>

[Source](refine/Packed.lean)

```lean
theorem scan_map {A B : Type} (e : A ↪ B) (n : ℕ) (x : Fin n → Option A) (s : Finset A) :
    Partial.scan n (fun i => (x i).map e) (s.map e) =
      (Partial.scan n x s).map (Finset.map e)

theorem word_length (d : Block) (k : ℕ) (i : Usize) : (words d i k).length = k

theorem word_position (d : Block) (k : ℕ) (i : Usize) (j : Fin 8)
    (lo : i.val ≤ j.val) (hi : j.val < i.val+k) :
    (words d i k)[j.val-i.val]? = some (lineIndex (word.symm (digits32 (value d) j)).1)

theorem output_position (H : Bytes → Block) (p : ℕ) (d : Block) (i : ℕ) (j : Fin 8) :
    (outputs H p d)[j.val + 8*i]? =
      (probeBlock H p d i).map (fun u => lineIndex (word.symm (digits32 u j)).1)

theorem unpack_position (H : Bytes → Block) (p : ℕ) (d : Block) (i : Fin 64) :
    (outputs H p d)[i.val]? =
      (Partial.unpack (fun j => probeBlock H p d j.val) i).map lineIndex
```

</details>

<details>
<summary>LineScan.lean</summary>

[Source](refine/LineScan.lean)

```lean
theorem scan_extend {A : Type} (m : ℕ) (x y : Fin m → Option A) (s : Finset A)
    (agree : ∀ i v, x i = some v → y i = some v) (u : Finset A)
    (ok : Partial.scan m x s = some u) :
    Partial.scan m y s = some u

theorem line_scan (H : Bytes → Block) (p : ℕ) (d : Block) (s : Finset U32)
    (scan : readWords 64 (outputs H p d) ∅ = some s)
    (probe : Fin 8 → Option Digest)
    (record : ∀ j : Fin 8, j.val < p → probe j = some (value (H (suffix (afterBlocks H j.val d) 1)))) :
    ∃ lines : Finset Line₁, Partial.scan 64 (Partial.unpack probe) ∅ = some lines ∧
      lines.map lineIndex = s

theorem query_lines (H : Bytes → Block) (h : SHA H) (st : State) (data : Slice U8)
    (len : data.val.length < 2^32) :
    let d := H (absorbKey st 34#u8 data)
    ∃ u v, ∃ last : Fin 8, let p := last.val+1
      TranscriptF5.queries sha st 34#u8 data =
        Result.ok (queryResult u v,{st with state := afterBlocks H p d}) ∧
      Good u v ∧ (v.val < 21 → p = 8) ∧
      ∀ probe : Fin 8 → Option Digest,
        (∀ j : Fin 8, j.val < p → probe j = some (value (H (suffix (afterBlocks H j.val d) 1)))) →
        ∃ lines : Finset Line₁, Partial.scan 64 (Partial.unpack probe) ∅ = some lines ∧
          lines.map lineIndex = (seen u v).toFinset ∧ lines.card = v.val
```

</details>

<details>
<summary>Missing.lean</summary>

[Source](refine/Missing.lean)

```lean
theorem member_key (i : ℕ) (xs : List Cell) :
    i ∈ positions xs ↔ ∃ x ∈ xs, x.key.val = i

theorem sib_half (i : ℕ) : sibling i / 2 = i / 2

theorem sib_sib (i : ℕ) : sibling (sibling i) = i

theorem absent_iff (i : ℕ) (s : Finset ℕ) : i ∈ absent s ↔ sibling i ∈ s ∧ i ∉ s

theorem positions_cons (x : Cell) (xs : List Cell) :
    positions (x::xs) = insert x.key.val (positions xs)

theorem later_key {i : ℕ} {xs : List Cell} (lt : Later i xs) {j : ℕ} (h : j ∈ positions xs) :
    i/2 < j/2

theorem later_gap {i : ℕ} {xs : List Cell} (lt : Later i xs) {j : ℕ} (h : j ∈ gaps xs) :
    i/2 < j/2

theorem gaps_one (x : Cell) (xs : List Cell) (lt : Later x.key.val xs) :
    gaps (x::xs) = sibling x.key.val :: gaps xs

theorem gaps_two (x y : Cell) (xs : List Cell) (lt : Later x.key.val xs)
    (pair : y.key.val = sibling x.key.val) : gaps (x::y::xs) = gaps xs
```

</details>

<details>
<summary>Layer.lean</summary>

[Source](refine/Layer.lean)

```lean
theorem patch_tail {i : ℕ} {xs : List Cell} (lt : Later i xs) (f : Layer) (a b : Digest) :
    gapsAt xs (patchLayer f i a b) = gapsAt xs f ∧
      ∀ z ∈ xs, patchLayer f i a b z.key.val = f z.key.val

theorem patch_eq (f : Layer) (i : ℕ) (a b : Digest) :
    patchLayer f i a b i = a ∧ patchLayer f i a b (sibling i) = b

theorem patch_join (f : Layer) (i : U32) (a b : Digest) :
    joins (patchLayer f i.val a b) (parent i).val = sideKey i a b

theorem slot_chunk {nodes : Slots} {k : ℕ} {a c : Digest}
    (l : bytes ((nodes.1.val.drop k).take 32) = octets a)
    (r : bytes ((nodes.2.val.drop k).take 32) = octets c) (b : Bool) :
    (slotBytes nodes b).drop k = octets (if b then c else a) ++ (slotBytes nodes b).drop (k+32)
```

</details>

<details>
<summary>LevelData.lean</summary>

[Source](refine/LevelData.lean)

```lean
theorem hop_layer {nodes : Slots} {x : Cell} {xs ys : List Cell} {k l : ℕ} {a c : Bytes}
    (h : Hop nodes x k xs ys l a c) (ord : Sorted (x::xs))
    (b : Bool) (f : Layer) (fit : FitsLayer ys b f) :
    ∃ g, FitsLayer (x::xs) b g ∧ joins g (parent x.key).val = (if b then c else a) ∧
      (∀ j, x.key.val/2 < j → joins g j = joins f j) ∧
      ∀ tail, (slotBytes nodes b).drop l = gapsAt ys f ++ tail →
        (slotBytes nodes b).drop k = gapsAt (x::xs) g ++ tail
```

</details>

<details>
<summary>LevelLog.lean</summary>

[Source](refine/LevelLog.lean)

```lean
theorem sweep_layer {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs : List Cell}
    {k : ℕ} {keys : List Bytes} {r : Answer} (h : Sweep H d nodes xs k keys r)
    (ord : Sorted xs) (b : Bool) (hb : b → d) : ∀ ys l, r = some (ys,l) →
    ∃ f, FitsLayer xs b f ∧
      (∀ y ∈ ys, joins f y.key.val ∈ keys ∧ lane y b = value (H (joins f y.key.val))) ∧
      (slotBytes nodes b).drop k = gapsAt xs f ++ (slotBytes nodes b).drop l

theorem active_next {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs ys : List Cell}
    {k l : ℕ} {keys : List Bytes} (h : Sweep H d nodes xs k keys (some (ys,l)))
    (ord : Sorted xs) (u : Locations) (n : ℕ) (p : positions xs = active u n) :
    positions ys = active u (n+1)
```

</details>

<details>
<summary>Layers.lean</summary>

[Source](refine/Layers.lean)

```lean
theorem required_step (u : Locations) (n m : ℕ) (a : Layers) (f : Layer) (xs : List Cell)
    (p : positions xs = active u n) :
    (List.range' n (m+1)).flatMap (required u (extendLayer a n f)) =
      gapsAt xs f ++ (List.range' (n+1) m).flatMap (required u a)

theorem tree_layers {H : Bytes → Block} {d : Bool} {nodes : Slots} {m k l : ℕ} {xs : List Cell}
    {ks : List Bytes} {z : Cell} (h : Traverse H d nodes m xs k ks (some ([z],l)))
    (ord : Sorted xs) (b : Bool) (hb : b → d) (u : Locations) (n : ℕ)
    (p : positions xs = active u n) :
    ∃ a : Layers, FitsLayer xs b (a n) ∧ a (n+m) 0 = lane z b ∧
      (∀ j, n ≤ j → j < n+m → ∀ i ∈ active u (j+1),
        joins (a j) i ∈ ks ∧ a (j+1) i = value (H (joins (a j) i))) ∧
      (slotBytes nodes b).drop k = (List.range' n m).flatMap (required u a) ++
        (slotBytes nodes b).drop l
```

</details>

<details>
<summary>Merge.lean</summary>

[Source](refine/Merge.lean)

```lean
theorem report_ok {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs : List Cell}
    {r q : Block} {ks : List Bytes} (rep : Report H d nodes xs r q ks (.Ok ()))
    (b : Bool) (hb : b → d) :
    ∃ y l, Traverse H d nodes 21 xs 0 ks (some ([y],l)) ∧
      lane y b = value (if b then q else r) ∧
      zeroPad ((if b then nodes.2.val else nodes.1.val).drop l)

theorem padded_area {xs : List U8} {x used : Bytes} {start cap l : ℕ}
    (len : (bytes xs).length = 32*cap) (atSlot : slice x start (32*cap) = bytes xs)
    (read : bytes xs = used ++ (bytes xs).drop l) (pad : zeroPad (xs.drop l)) :
    area x start cap used

theorem merged {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs : List Cell}
    {r q : Block} {ks : List Bytes} (rep : Report H d nodes xs r q ks (.Ok ()))
    (ord : Sorted xs) (bound : Bounded xs) (b : Bool) (hb : b → d)
    (u : Locations) (data : Fin 21 → Bytes) (pre post : Trace) (cov : Covers xs b u data pre)
    (x : Bytes) (start cap : ℕ) (len : (slotBytes nodes b).length = 32*cap)
    (atSlot : slice x start (32*cap) = slotBytes nodes b) :
    ∃ a, Merge (post ++ ks.reverse.map (event H) ++ pre) u data (value (if b then q else r)) a ∧
      area x start cap (siblings u a)
```

</details>

<details>
<summary>FoldPair.lean</summary>

[Source](refine/FoldPair.lean)

```lean
theorem ordinary_pair (x y : Block) :
    ∃ z, ordinary_sample_g x y = Result.ok z ∧ CanonG z ∧ absG z = pairedCoin x y

theorem fold_pair (H : Bytes → Block) (h : SHA H) (st : State) (row : U8)
    (data : Slice U8) (len : data.val.length < 2^32) :
    let d := H (absorbKey st row data)
    ∃ z, TranscriptF5.scalar_g sha st row data false =
      Result.ok (z,{st with state := H (suffix d 2)}) ∧ CanonG z ∧
      absG z = pairedCoin (H (drawKey d 0)) (H (drawKey d 1))

theorem one_pair : CanonG Decic.ONE ∧ absG Decic.ONE = 1
```

</details>

<details>
<summary>AffineStep.lean</summary>

[Source](refine/AffineStep.lean)

```lean
theorem batch_next {H : Bytes → Block} {d : Block} {out : Batch} {j : Usize}
    (pre : BatchPrefix H d out j.val) (lt : j.val < 30)
    {z : Decic} (hz : CanonG z) (e : absG z = weight H d j.val) :
    ∃ out', Array.update out j z = Result.ok out' ∧ BatchPrefix H d out' (j.val+1)

theorem affine_step (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (d : Block) (buf : Buf35) (x y : Block) (out : Batch) (j : Usize)
    (ready : seeded buf d) (pre : BatchPrefix H d out j.val) (lo : 0 < j.val) (lt : j.val < 30) :
    ∃ v a b u, TranscriptF5.sample_affine_g_loop.body sha s buf x y out j =
        Result.ok (.cont (v,a,b,u,inc j)) ∧ seeded v d ∧ BatchPrefix H d u (j.val+1)
```

</details>

<details>
<summary>Affine.lean</summary>

[Source](refine/Affine.lean)

```lean
theorem affine_loop (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (d : Block) (buf : Buf35) (x y : Block) (out : Batch) (j : Usize)
    (ready : seeded buf d) (pre : BatchPrefix H d out j.val) (lo : 0 < j.val) (le : j.val ≤ 30) :
    ∃ v u, TranscriptF5.sample_affine_g_loop sha s buf x y out j =
        Result.ok (v,u) ∧ seeded v d ∧ BatchPrefix H d u 30

theorem affine (H : Bytes → Block) (h : SHA H) (t : State) (data : Slice U8)
    (len : data.val.length < 2^32) :
    let d := H (absorbKey t 30#u8 data)
    ∃ out, TranscriptF5.sample_affine_g sha t 30#u8 data =
        Result.ok (out,{t with state := H (suffix d 2)}) ∧ BatchPrefix H d out 30
```

</details>

<details>
<summary>ReadSpecial.lean</summary>

[Source](refine/ReadSpecial.lean)

```lean
theorem reader_step {N : ℕ} (t : Trace) (j : Script N) (x claims : Bytes) (stops : Stops)
    (row : ℕ) (state d next : Digest) (f : Bytes)
    (fr : frameBytes x claims row = some f)
    (read : input t (j (stageOf row).1 (stageOf row).2).pos = octets state ++ f)
    (absorb : t.lookup (octets state ++ f) = some d)
    (endRow : squeezeRow t stops row d = some next) :
    step t j x claims stops state row = some next

theorem reader_affine (t : Trace) (stops : Stops) (d next : Digest)
    (seen : ∀ i : Fin 29, ∀ j : Fin 2, presentHash t d [1,(i.val+1).toUInt8,j.val.toUInt8] = true)
    (adv : advance t d [2] = some next) :
    squeezeRow t stops 30 d = some next
```

</details>

<details>
<summary>SpecialRows.lean</summary>

[Source](refine/SpecialRows.lean)

```lean
theorem affine_squeeze (H : Bytes → Block) (d : Block) (stops : Stops) (keys : List Bytes)
    (hit : ∀ k ∈ affineCalls d, k ∈ keys) (adv : suffix d 2 ∈ keys) :
    squeezeRow (keys.map (event H)) stops 30 (value d) = some (value (H (suffix d 2)))

theorem special_step (H : Bytes → Block) (st : State) (row : U8)
    (data : Slice U8) (x claims : Bytes) (stops : Stops)
    (fr : frameBytes x claims row.val = some (frame row data))
    (hr : row.val = 30 ∨ row.val = 32 ∨ row.val = 33) (keys pre post : List Bytes) :
    let k := absorbKey st row data
    let d := H k
    let out := if row.val = 30 then affineCalls d else doubleCalls d
    keys = post ++ suffix d 2 :: (out.reverse ++ k :: pre) →
    ∀ j : Script keys.length, (j (stageOf row.val).1 (stageOf row.val).2).pos.val = pre.length →
      step (keys.map (event H)) j x claims stops (value st.state) row.val =
        some (value (H (suffix d 2)))
```

</details>

<details>
<summary>OpeningLog.lean</summary>

[Source](refine/OpeningLog.lean)

```lean
theorem covers_log {H : Bytes → Block} {xs : List Cell} {b : Bool} {u : Locations}
    {data : DataAt} (bound : BoundLeaves H xs b u data) (valid : ∀ j, leaf (data j))
    (keys : List Bytes) (history : Trace) (logged : ∀ j, data j ∈ keys) :
    Covers xs b u data (recorded H keys ++ history)

theorem logged_pair (a b : DataAt) (i : Fin 21) :
    a i ∈ interleaved a b ∧ b i ∈ interleaved a b

theorem opening_valid (x : Bytes) (len : 32440 ≤ x.length) (j : Fin 21) :
    leaf (openingsAt x j).1 ∧ leaf (openingsAt x j).2.1 ∧ leaf (openingsAt x j).2.2

theorem folded_index (i : Line₁) : (line i).val / 4 = i.1.val
```

</details>

<details>
<summary>ThreeTrees.lean</summary>

[Source](refine/ThreeTrees.lean)

```lean
theorem three_trees {H : Bytes → Block} {p f : Slots} {xs ys : List Cell}
    {r s q : Block} {ks ts : List Bytes}
    (pair : Report H true p xs r s ks (.Ok ())) (single : Report H false f ys q q ts (.Ok ()))
    (ox : Sorted xs) (bx : Bounded xs) (oy : Sorted ys) (by' : Bounded ys)
    (x : Bytes) (len : 64472 ≤ x.length) (perm : Rows) (lines : Fin 21 → Line₁)
    (p0 : slice x 32440 (32*347) = slotBytes p false)
    (p1 : slice x 43544 (32*347) = slotBytes p true)
    (p2 : slice x 54648 (32*307) = slotBytes f false)
    (pre post : Trace) :
    let u := fun j => (line (lines j)).val
    let v := fun j => (lines j).1.val
    let a := fun j => (openingsAt x (perm j)).1
    let b := fun j => (openingsAt x (perm j)).2.1
    let c := fun j => (openingsAt x (perm j)).2.2
    let t := post ++ recorded H (merkleCalls a b c ks ts) ++ pre
    BoundLeaves H xs false u a → BoundLeaves H xs true u b → BoundLeaves H ys false v c →
    ∃ l m n, Merge t u a (value r) l ∧ Merge t u b (value s) m ∧ Merge t v c (value q) n ∧
      area x 32440 347 (siblings u l) ∧ area x 43544 347 (siblings u m) ∧
      area x 54648 307 (siblings v n)
```

</details>

<details>
<summary>Polynomial.lean</summary>

[Source](refine/Polynomial.lean)

```lean
theorem skip_eval {K : Type} [Field K] (a : Fin 2 → K) (t : K) :
    (skip (d := 1) a).val.eval t = a 0 + a 1*t^2

theorem evaluate_quad (x : Bytes) (b : G) (t : F) :
    evaluate x b t = (restore (d := 1) (quad x) b).val.eval (algebraMap F G t)

theorem cubic_fold {I : Type} (h : IOP.Block I G) (i : I) (x a b c d : Decic)
    (hx : CanonG x) (ha : CanonG a) (hb : CanonG b) (hc : CanonG c) (hd : CanonG d)
    (e₀ : h (i,0) = absG a) (e₁ : h (i,1) = absG b)
    (e₂ : h (i,2) = absG c) (e₃ : h (i,3) = absG d) :
    ∃ z, cubic_g x (Array.make 4#usize [a,b,c,d]) = Result.ok z ∧ CanonG z ∧
      absG z = IOP.fold (absG x) h i
```

</details>

<details>
<summary>Running.lean</summary>

[Source](refine/Running.lean)

```lean
theorem running_eq (H : Bytes → Block) (cert : Bytes) (coins : Fin 6 → F) (v : G)
    (t : State) (n i : ℕ) (hi : i+n = 6) :
    let m := readFinal H cert n i t (runningG cert coins v i)
    (∀ j : Fin 6, i ≤ j.val → m.coins[j.val-i]? = some (coins j)) →
    m.result = some (runningG cert coins v 6)

theorem emitted_running (H : Bytes → Block) (h : SHA H) (law : OptionLaws) (cert : Slice U8)
    (len : cert.val.length = 480) (t : State) (v w : Decic) (hv : CanonG v)
    (qs : DrawArray) (last : State)
    (run : final_rounds_g sha t cert v = Result.ok (.Ok (w,qs),last)) :
    CanonG w ∧ absG w = runningG (bytes cert.val) (atCoin qs) (absG v) 6
```

</details>
