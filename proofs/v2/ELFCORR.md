# From the PIN-6 verifier ELF to the Aeneas definitions

I proved local equivalences in Lean for one field reduction, two Merkle input guards and three root comparisons. I also ran the complete functions containing those blocks in the sBPF interpreter and evaluated the corresponding [PIN-6](V2-PIN-6.md) definitions in Lean. The results agreed on 2,110 field calls and 90 Merkle calls, including 80 rejections. In both executions the verifier made the same 20,332 parent hash requests in the same order.

## Choosing a method

I checked the [four executable hashes](pin18/pin18-elf.tsv) and counted 118,133 eight-byte text slots in the verifier, 37,629 in the Pool, 21,161 in the registry and 2,241 in upload. The release verifier has no symbol table. I rebuilt variant N and obtained the pinned ELF byte for byte. I recovered the function boundaries from the unstripped build after comparing the addresses and contents of both load segments with the release file.

| Method | Application to these binaries |
|---|---|
| Translation validation | The compiler inlined the scalar arithmetic. I could compare a six-instruction reduction with the translated `red1` for every register input. For the Merkle checks I could identify the exact register pairs, load displacements and branch targets. |
| Interpreter in Lean | Seven register and branch opcodes suffice for the reduction and count guards. For the root comparisons I decoded pairs of loads followed by conditional jumps. A general interpreter would also need memory permissions, calls, stack frames, two-slot instructions and runtime services. |
| Differential execution | Four complete functions retained separate entry points. I could invoke each in the sBPF interpreter without changing the ELF and evaluate the same inputs with the compiled Aeneas definitions. This covers the loops and SHA calls on specific inputs. |

I used translation validation for the six blocks and differential execution for the enclosing functions. In particular, an error in the order of hash requests can be observable even when the verifier returns the expected result.

## What I proved

Offsets in this section count bytes from the start of `.text`, at virtual address `0x100000000`. I compared all 48 literal instruction words in the Lean files with the ELF using [pin.py](elfcorr/pin.py). Lean proves the statements about those words. I rely on the external byte comparison and the instruction semantics below.

In [Blocks.lean](elfcorr/Blocks.lean), `reduction_red1` covers the six instructions at `0x1f760`. For any 64-bit value in register 4, with register 6 equal to `0x80000001`, the low 32 bits of register 4 at the end agree with the Aeneas result. Write the input as x = h·2³¹ + l, where 0 ≤ l < 2³¹. Since 2³¹ leaves remainder 1 modulo p = 2³¹ − 1, the verifier adds h and l. When the sum is at least p, adding 2³² − p has the effect of subtracting p in the low word. Equality with the translated operation holds for every x. Canonical reduction by a single subtraction requires a bound on x.

At `0x8710` and `0xa570` the verifier tests the number n of distinct positions before indexing the array. The compiler subtracts 22 modulo 2⁶⁴ and branches if the result is below 2⁶⁴ − 21. In `count_branches` and `count_guard` I proved that the branch reaches the exit exactly when n is zero or exceeds 21, given the count in register 4 or 9 respectively. In `invalid_count` I proved that both translated functions then return the parse error with the original arrays.

In [Roots.lean](elfcorr/Roots.lean), `root_blocks` decodes the 12 instructions at each of `0x9460`, `0xb9e8` and `0xba50`. Each block compares four pairs of eight-byte words. Every mismatch branches to the corresponding exit at `0x8758` or `0xa5b8`. I model a successful word load by its eight bytes, since equality of little-endian words is equality of those bytes. In `root_comparison` I proved that the decision to branch agrees with the Aeneas slice comparison for arbitrary digest contents, provided the loads read the expected and computed digests in order. This premise concerns where the caller and the preceding code placed the bytes in memory.

## What I measured

I loaded the stripped verifier in [solana-sbpf 0.21.1](elfcorr/vm.rs), ran its instruction verifier and started the interpreter at each internal entry with a fresh stack and synthetic argument memory. I used the calling convention observed in the matching build. For example, the paired function receives the two root pointers, index pointer and two work buffers in registers 1 to 5, then the count and sibling pointers at the bottom of the frame. I counted distinct instruction starts within each symbol, counting a two-slot load once.

| Function | Entry | Reached / total starts | Inputs |
|---|---:|---:|---:|
| `inv_f` | `0x1b920` | 1,132 / 1,172 | 1,055 |
| `circle_point_from_param_f` | `0x1df08` | 765 / 795 | 1,055 |
| `verify_parents_prefixed_f5` | `0x86f8` | 453 / 477 | 34 |
| `verify_parents_pair_prefixed_f5` | `0xa540` | 713 / 741 | 56 |

For the quintic field I used 31 boundary vectors and 1,024 pseudorandom canonical vectors. I compared the option tag and every returned limb. Inversion returned no value for zero and circle construction returned no value for the six base-field inputs. The interpreter reached the reduction block 1,049 times with the required constant in register 6.

I generated [21-level Merkle paths](elfcorr/cases.py) from already hashed leaves. The folded tree has room for 307 siblings and each paired tree has room for 347. For each function I included four randomly spaced sets of 21 positions and a set filling the entire sibling allocation. I varied roots, leaves, siblings and padding, tested zero and excessive counts, repeated, unsorted and out-of-range indices, and a folded path requiring too many siblings. I compared the return code, all 21 resulting indices and every byte of the mutable node buffers.

| Path | Accepted | Merkle error | Parse error |
|---|---:|---:|---:|
| Folded | 5 | 18 | 11 |
| Paired | 5 | 36 | 15 |

The SHA callback checked the 34-byte and 32-byte slices and the two-byte prefix, then computed SHA-256. [Compare.lean](elfcorr/Compare.lean) evaluates the imported functions with a table indexed by the full request bytes from the interpreter. A missing request fails evaluation. The harness rejects duplicate requests within a case so each lookup has a unique position. I compared the sequence of positions and recomputed every response with Python. On separate copies I changed an instruction word, a field output, a tree output, a digest and a trace entry individually. The checks rejected all five changes.

## Remaining work and estimated job-hours

For [N1](PARITY4.md#n-additional-v2-obligation) I would first prove that the caller supplies the required registers, lengths and memory regions. Then I would relate each iteration of the parent loops to Aeneas, including the consumed siblings, the active buffer, the ordered SHA calls and the first failing condition. The tests start inside the verifier, after leaf hashing and duplicate handling. The estimates below are engineering estimates for binary correspondence only.

| Work | Estimated job-hours |
|---|---:|
| Validate the instruction model against v3, including the loader, memory, stack and syscall interface | 40–80 |
| Prove the four complete functions, including loop invariants and field input bounds | 50–100 |
| Cover the remaining verifier, including leaf construction, transcript, parser, arithmetic and adapter | 160–320 |
| Cover Pool, registry and upload, including source boundaries, account effects and cross-program calls | 100–220 |
| Compose the entry points and replay the pinned checks | 20–40 |

I estimate 370–760 job-hours in total if the validation procedure can reuse proofs across inlined arithmetic. The four functions occupy 3,230 of the verifier's 118,133 text slots, so the largest uncertainty is how often a new instruction sequence will require a separate argument. The analytical compute ceiling for verification and Pool settlement in one transaction after staging is a separate part of N1. Internal function runs omit Solana charging and settlement.

## Reproduction and provenance

I used the [PIN-6 source overlay and build profile](V2-PIN-6.md), with the verifier at `e164995b` and the [verifier translation](pin18/pin18-lean.sha256) at `6449e344`. The Rust functions are in `crates/aspis-core/src/field/quintic.rs` at lines 557 and 594 and `crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs` at lines 578 and 697 of the prepared tree. For the symbol file I retained the release library in the v3 target directory before stripping. Its SHA-256 is `0ffb5ca7600072eb9c0d1b206c2f1facce73f46693460f10c29c8cf197e0b28b`.

On the Linux build host, start in an empty directory with Python 3.12, Rust 1.94.1, Lean 4.36.0-rc2 and the locked Cargo dependencies available offline. Set `V2` to the absolute path of `docs/v2-128`, `ELFS` to the four named release files' directory, `CACHE` to the matching emission with `src/AspisV2` and `lib/AspisV2`, and `AENEAS` to the Aeneas Lake project. Set `SYMBOLS` to the unstripped verifier or omit the final argument to skip the comparison with the symbol file.

```sh
bash "$V2/elfcorr/run.sh" "$ELFS" "$CACHE" "$AENEAS" "$SYMBOLS"
sha256sum -c "$V2/elfcorr/outputs.sha256"
```

[Run records](elfcorr/runs.tsv) give the source revisions, exit codes, wall times, maximum process RSS and swaps. I used separate scopes with 6 GiB high, 8 GiB maximum and swap disabled. [Axiom reports](elfcorr/axioms.tsv) list the Lean dependencies of each theorem. I reused the matching translation objects through `LEAN_PATH`. The coverage run reproduced the [output hashes](elfcorr/outputs.sha256), so I reused the Lean observations for the comparison.
