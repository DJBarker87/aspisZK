# Per-execution instantiation: the join between Layer 1 and Layer 2 (v3)

18 November 2026. Drafted by the soundness lead; reviewed by the landing lead.
Basis: OWNER-DECISIONS-20261118.md items 8 (the layered form of the sequence-level claims, "option 1"), 9
(RuntimeErrorAborts) and 10 (the corrected failed-transaction row). This text adopts no new behaviour row. It
states, in one place, a use of the already adopted compiler, translation and runtime class that until now was
implicit. Appendix: JOIN-STATEMENT-CENSUS-20261118.md, in this directory.
Status: target not yet established.

## 0. Findings from the census (read first)

The appendix lists all 112 opaque constants of the emission installed for pin 25693841f3e (verifier AspisX1: 34
functions, 5 types; Pool AspisX2: 60 functions, 7 types; shared: 4 functions, 2 types; file hashes in the
appendix), each with its kind and the quoted row of record. Findings:

1. NO ROW AT ALL: AspisX2 core.mem.maybe_uninit.MaybeUninit, an opaque type the translator declares and no emitted
   definition references. Harmless while that stays true. It is kept true by repeating the census's check (no
   emitted definition references the type) at every pin move; a reference appearing is a STOP until the type has
   a row.
2. NOT ARGUMENT-DETERMINED AS A WHOLE: the seven System instruction builders (create_account,
   create_account_with_seed, assign, assign_with_seed, transfer, allocate, allocate_with_seed). Their row of record
   says "produce the stated instruction bytes and metas, or abort on allocation failure". The bytes on success are
   a function of the arguments; whether the call succeeds is not. See the third kind in section 3.
3. NINETEEN constants at the pin are absent from the 14 November maps: six Pool copy and return-data boundaries
   (among them invoke_for_return_data_v1); set_return_data_v1; try_reserve_exact and TryReserveError; black_box and
   nine iterator, option, result, slice and str items on the verifier side. Each has a row of record in the later
   maps (appendix). The copy boundaries' contract was labelled "proposed; the owner classifies" by its lane and is
   carried as an INSTANCE of the adopted RuntimeCpi + S2TrustedSdkBorrow class, not as an individual adoption.
4. Many rows are INSTANCES of an adopted class (the 4 and 10 November runtime and std/SDK decisions), not rows the
   owner adopted one by one. The appendix marks which. This statement relies on the class decisions for them.
5. Before 18 November no adopted row said that a failing callee fails its transaction (the census searched and
   found none). It is adopted now: OWNER-DECISIONS-20261118.md item 9.

## 1. Why a written statement is needed

The pinned emission is a pure Lean model. Each opaque external in it is one constant. In one Lean theorem each
external therefore has one interpretation. A real deployment runs the program many times, and several externals
return different results in different runs (and one of them, the stack height, in different runs within one
transaction). No single Lean theorem can speak about the emitted code in two runs. The connection between "what the
emitted code does in a run" and "what a sequence of runs does" is made by the statement below, once per run. It is
trusted, in the adopted class; it is not and cannot be a Lean term.

## 2. The unit: one execution

An EXECUTION is one invocation of one deployed Aspis program (the Pool, or the verifier) by the runtime: one entry
into the program's entrypoint with a program id, an ordered account list and instruction data, at one invocation
depth, ending in success or in an error.

- A transaction with two Pool instructions contains two executions.
- A Pool call made by another program (a nested attempt) is its own execution, with its own depth, whether it
  succeeds or is rejected. "Per execution" never means "per transaction".
- A CPI that the Pool makes to the System or Token program is NOT an execution of Aspis code. It is an event inside
  the Pool's execution, described by the runtime rows.
- The Pool's CPI to the Aspis VERIFIER is both: an event inside the Pool's execution, and an execution of Aspis code
  (the verifier) with its own interpretation. The two descriptions are identified by RuntimeCpi and
  RuntimeReturnData applied to the pair: the outcome and the return data that the Pool's interpretation gives that
  call are the outcome and the return data the verifier's execution produced. Layer 2 states this identification
  as a premise for each payment; without it the payment path has two Layer 1 theorems and nothing joining them.
- RuntimeErrorAborts (OWNER-DECISIONS-20261118.md item 9, adopted 18 November 2026, runtime class): when a program
  that was called fails, the whole transaction fails and nothing it did is kept; the calling program never gets
  the chance to carry on. Source: the Solana SDK cpi crate, documentation of invoke ("If the callee completes and
  returns a ProgramError, then the transaction will immediately fail. Control will not return to the caller"), and
  the CPI execution page ("Stack height 1 is the initial transaction instruction. Each CPI increments the height
  by 1"). So when control returns to a caller from invoke, the callee succeeded, and the only error invoke returns
  to its caller is from its own pre-call checks (a RefCell borrow conflict). Consequence for an existing row: the
  copy boundaries' "the call's error is returned unchanged" describes only that pre-call check. What a failed
  transaction leaves behind is the corrected failed-transaction row, item 10, stated in section 7.

## 3. The three kinds of external

Every opaque external of the pinned emission is of exactly one kind. An external is ARGUMENT-DETERMINED only if its
adopted row says its result is a function of its arguments alone. It is ARGUMENT-DETERMINED ON SUCCESS if its row
says it returns a stated function of its arguments or aborts. Everything else is ENVIRONMENT-DEPENDENT: it reads or
changes this execution's environment (several of them write). An external that merely has a pure type in the
emission is not thereby argument-determined: that inference is the defect found on 17-18 November.

ENVIRONMENT-DEPENDENT (interpreted separately for each execution):

| Externals | Row |
|---|---|
| AccountInfo try_borrow_data, try_lamports, lamports, data_len, data_is_empty, clone; Ref deref; the Rc / RefCell / Ref carriers | S2TrustedSdkBorrow, with EntryOwner, EntryData, EntryLamports for the entry state |
| program::invoke, program::invoke_signed | RuntimeCpi |
| the Pool's copy boundaries (invoke_copy_v1, invoke_copy_two_v1, invoke_signed_copy_v1, invoke_signed_copy_two_v1, invoke_signed_copy_owner_and_account_v1) | RuntimeCpi + S2TrustedSdkBorrow read-back |
| invoke_for_return_data_v1 (Pool); set_return_data (Pool); set_return_data_v1 (verifier) | RuntimeCpi, RuntimeReturnData |
| write_account_data_v1 (Pool); write_lamports, write_zero_data (verifier) | AccountWriteBoundary |
| Clock::get | RuntimeClockSlotBinding |
| Rent::get | RuntimeRent |
| runtime_stack_height_v1 | RuntimeStackHeight |
| sol_log | RuntimeLog |

ARGUMENT-DETERMINED (one interpretation, the same in every execution):

| Externals | Row |
|---|---|
| sha256 hashv | RuntimeSha256Value |
| Pubkey create_with_seed, create_program_address, find_program_address | SdkAddressDerivation |
| TRANSACTION_LEVEL_STACK_HEIGHT, the program ids, from_str_const | SdkConstant |
| Pubkey and Hash eq, to_bytes, as_ref, new_from_array; ProgramError clone and from | SdkTypeModels |
| AccountMeta constructors | SdkInstructionBuilders |
| Rent is_exempt and minimum_balance, as functions of a given Rent value | RuntimeRent (SDK methods) |
| array, slice, option, result, iterator and str items that do not allocate | CoreArraySliceOps, CoreOptionResultCombinators, CoreSliceIteratorModel, TrustedStd |

ARGUMENT-DETERMINED ON SUCCESS: whether the call succeeds in an execution is environment-dependent (it can abort
or fail on allocation) and is taken once, per execution; IF it succeeds, its result is a function of its arguments,
the same in every execution, and a Layer 1 theorem may name that result as an explicit term shared across
executions.

| Externals | Row |
|---|---|
| the seven System instruction builders | SdkInstructionBuilders ("produce the stated instruction bytes and metas, or abort on allocation failure") |
| allocation outcomes: Vec into_boxed_slice, Box TryFrom, Vec try_reserve_exact, as far as their rows give the successful value | AllocatorABICompilerSourceToELF + TrustedStd |

Not externals at all: Poseidon2, field arithmetic and every other function the emission DEFINES. They are the same
Lean term everywhere by definition and need no row here.

The tables above are a summary by row. The table of record is the per-constant census in the appendix, one line
per constant, with its kind and the row that justifies the kind. A constant with no matching adopted row is a
FINDING (section 0) and is environment-dependent until resolved. The census was taken against origin/future-version
1613af97f5b, before items 8 to 10 were recorded; this text carries those items.

## 4. The statement

For every execution e of the deployed program at the pinned ELF:

(a) the interpretation I_e of the ENVIRONMENT-DEPENDENT externals, and of the success of the ARGUMENT-DETERMINED ON
    SUCCESS externals, GIVEN BY e's actual environment (what each of them actually returned or did in e; not an
    interpretation chosen for convenience) satisfies each adopted contract for them as stated for THIS execution:
    its own entry accounts and entry state, its own calls in the order made, its own results;
(b) the ARGUMENT-DETERMINED externals, and the successful results of the ARGUMENT-DETERMINED ON SUCCESS externals,
    have their one fixed interpretation, common to all executions, satisfying their adopted contracts;
(c) under I_e, the emitted entry function applied to e's program id, accounts and instruction data returns what
    e returned (success, or its error), and the calls and writes it makes are e's, in e's order;
(d) the physical pre-state and post-state that the contracts under I_e speak about are e's actual pre-state and
    post-state.

Class: (c) is the compiler and translation class (the emitted Lean computes what the source computes; the ELF
computes what the source computes). (a), (b) and (d) are the runtime, SDK and std rows, each applied to e.

## 5. How it may be used, and how it may not

- ONCE PER EXECUTION. A Layer 1 theorem is proved in Lean from contract hypotheses about the emitted externals, each
  taken once. For an execution e, sections 4(a)-(d) discharge those hypotheses under I_e, and the theorem's
  conclusion, a physical statement about e's own pre and post, becomes a fact about e.
- That fact, and nothing else, is what a Layer 2 theorem may take as a premise for the occurrence e.
- NEVER two executions under one interpretation. No hypothesis about an environment-dependent external may be
  instantiated at two occurrences in one Lean theorem. In particular no Emitted...At link of BORROW-FIX rounds 2
  and 3 at two occurrences.
- NOTHING about an environment-dependent external's result in e says anything about its result in another
  execution. Whatever relates two executions is a Layer 2 premise about physical states (the next pre is the
  previous effective post; a failed transaction changes nothing but the fee and a durable nonce's advance, item
  10; markers persist) or an argument-determined value.
- ARGUMENT-DETERMINED values that two executions must share are written in Layer 1 conclusions as explicit terms
  (for example: the marker address is the derivation of this pool and this nullifier), so that two Layer 1 facts
  give comparable Layer 2 premises.

## 6. An obligation this statement creates inside one execution

Within one execution the emission still gives each external one value per argument tuple. So a Layer 1 theorem
describes e correctly only if, in e, no environment-dependent external is called twice with equal arguments where
the real results could differ. Cases that must be checked from the emitted code for every handler path, and
recorded per handler:

1. a data or lamports read through a handle after a write through the same handle (BORROW-FIX round 2 read four
   handlers and found none; that was a source reading, not a theorem);
2. read, CPI, read: a borrow through a handle, then a CPI that changes that account, then a borrow through the
   same handle. The Pool did not write through the handle, so case 1 does not cover it. It is the reason the copy
   boundaries exist; each handler must be shown to take post-CPI values only from a copy boundary's result;
3. two CPIs, or two copy-boundary calls, with identical instruction, accounts and seeds. By item 9, whenever such
   a call returns to the Pool the callee succeeded, so the two results can differ only in the copied post-state,
   not in success;
4. return data set and then read, or read twice around a CPI;
5. two clock or rent reads (equal within one transaction, so harmless, but to be stated, not assumed);
6. any external whose outcome depends on the heap or on earlier calls (allocation outcomes).

Where a handler does make such a pair of calls, its Layer 1 theorem needs a snapshot per call point and cannot use
the plain emitted external there.

## 7. Stack height, rejected attempts and failed transactions

An earlier draft asked whether the RuntimeStackHeight row's recorded restriction (the emission must not be used
for rejection facts at the transaction-level check) blocks concluding, in Layer 1, that a nested Pool attempt is
rejected. Resolved in review: Layer 2 is arranged so that no rejection fact from the emission is needed, and the
adopted row's wording stays as it is.

- Every execution either succeeds or ends in an error.
- If a Pool execution SUCCEEDS, Layer 1 gives, in the accepted direction the row allows, that it passed the
  transaction-level check, so the height it observed equals TRANSACTION_LEVEL_STACK_HEIGHT; the row's SBF clause
  (the syscall returns the invocation depth) then gives that the execution was at depth 1. So no successful Pool
  execution is nested.
- If an execution ENDS IN AN ERROR, for whatever reason, its transaction fails (item 9).
- The corrected failed-transaction row (OWNER-DECISIONS-20261118.md item 10): a failed transaction changes nothing,
  except that the fee is still taken from the account that pays it, and, if the transaction used a durable nonce,
  that nonce account is advanced. No other account changes, and no account changes owner. (The fee payer and a
  nonce account are always System-owned accounts.) The earlier wording, "a failed transaction changes no account",
  encoded as whole-account equality (RuntimeAtomic6 in AspisStateRuntime6.lean), is false of every real failed
  transaction, is superseded where it stands, and must not be used. Layer 2 uses the corrected row as a relation
  between a failed transaction's before and after: every account other than the fee payer and the nonce account
  is equal; the fee payer differs only by a lamport decrease; the nonce account differs only in its data; owners
  are equal everywhere. (This four-clause relation is the leads' encoding of the owner's sentence.)

So "a nested Pool attempt leaves no trace on Pool-owned or Token-owned accounts" is not derived from the emission's
rejection branch. It follows from "successful implies depth 1", item 9 and item 10.

Consequences: BORROW-FIX round 3's top_nested_satisfier3 (a successful outer call holding a rejected nested child)
is a model object, harmless as such, but it is NOT the shape of a real execution and must not be cited as a
real-shaped satisfier. A real-shaped satisfier has no failed call inside a committed transaction, and contains a
failed transaction whose fee payer's lamports decrease.

## 8. What this statement does not say

- It does not say the contracts are jointly satisfiable. That is evidence each Layer 1 theorem must carry: one
  real-shaped satisfier of its whole premise conjunction, for one execution.
- It does not connect the ELF on chain to the pin, or the pin to the emission; those are the artifact rows.
- It is not a cryptographic assumption and does not touch the 100-bit soundness contract.
- It lifts no suspension. A sequence result is re-established only as: a Layer 2 theorem with a real-shaped joint
  satisfier whose hypotheses, if any, are adopted rows about argument-determined externals; the Layer 1 theorems
  for each kind of execution it covers, each with its satisfier and its section-6 check; and this statement.
