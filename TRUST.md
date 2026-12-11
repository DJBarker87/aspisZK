# What I assume

## The verifier

I model SHA-256 as a random oracle. When the attacker and the verifier hash the same bytes they get the same answer, and on a new input they get an independent uniform answer. I count the chance that different inputs give the same answer. For the security of a payment I also rely on the difficulty of recovering spending secrets from public commitments. I discuss the remaining work on that calculation in [Coverage](docs/COVERAGE.md).

In the [Rust soundness theorem](proofs/soundness/rust-verifier/src/AspisBlitzRustCleanFinal.lean#L194-L204) I assume two properties of the standard library. When I split a byte slice into [complete groups of eight](proofs/soundness/verifier-and-pool/refine/contracts/CoreIteratorAny_chunksExactU8.lean#L21-L28) and apply a predicate that returns normally on every group, I get true from `any` precisely when the predicate holds on at least one group. When [a request for more space](proofs/soundness/verifier-and-pool/refine/contracts/AllocatorABICompilerSourceToELF_tryReserveExact.lean#L21-L27) returns, the vector still contains the same elements in the same order, even if the allocator refused the request.

You can see why the distinction matters in the [example of acceptance](proofs/soundness/verifier-and-pool/refine/AspisBlitzRustNV5Consistent.lean#L182-L201). To exhibit an execution that succeeds I assume enough memory for the verifier. An attacker who runs out of memory and gets a rejection has gained no advantage in the soundness experiment.

## The wallet and the pool

For privacy I assume independent wallet randomness with the distribution in the [payment experiment](proofs/privacy/real-prover/release/Rel2RelRust.lean#L181-L231). The observer can choose the next payment from a fixed list after seeing previous proofs. A user who identifies themselves to a relayer over the network has told the relayer something outside that experiment.

For custody I assume Solana executes the recorded transactions with the specified account permissions, changes of ownership and rollback on failure. For token payments I also rely on the token program. The [accounting theorems](docs/COVERAGE.md) specify the allowed transactions and initial vault state separately for tokens and SOL.

## From Lean to devnet

I rely on the Lean kernel and its logical axioms, on Charon and Aeneas for the translation from Rust and on the behaviour of external functions in that translation. For example, the [pool and registry addresses](proofs/extracted/relayer-base/verifier/src/AspisX1/FunsExternal.lean#L212-L216) are opaque in Lean. The [devnet build](build/programs/build-programs-devnet.sh) fixes their values.

Compare the [axioms for the mathematical model](review/lean-audit.txt#L19) with the [external functions in the translated verifier](review/lean-audit.txt#L63-L81). With `#check` you can read the hypotheses of a theorem. With `#print axioms` you can also see which declarations Lean used without a proof, including external functions. A library contract passed as a hypothesis appears in the first list even if you see no mention of it in the second.

I rely on the compiler, loader and Solana runtime to execute the program as specified. To check the actual bytes, rebuild the two devnet programs and [compare their hashes](review/README.md#programs). A match identifies the binaries produced by that toolchain.
