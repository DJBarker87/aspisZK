# LaneBytesShared: text, meaning, runtime backing, and whether adopted rows imply it

Job e2ef16f (sixth pass). Pin: current 9 Dec pin only. Nothing is adopted here; the proposed row is for the owner.

## 1. Exact text

`proofs/end-to-end/E2ELaneCodecBridge.lean`:

```lean
def LaneBytesShared (ai2 : AspisX2.solana_account_info.AccountInfo)
    (la : AspisX1.r1_pool_adapter.owned.OwnedAccount) : Prop :=
  ∀ (p : _) (g : _) (data : Slice U8),
    AspisX2.solana_account_info.AccountInfo.try_borrow_data ai2 = .ok p → p.1 = .Ok g →
    AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok data →
    AspisX1.r1_pool_adapter.owned.OwnedAccount.data la = .ok (.Ok data)
```

It enters `terminalAppendVerified_of_forward_run_acceptance` as `hshared`, and Headline 2 as the second half of
`TerminalRootAcceptanceSupport` (`SharedAt`, quantified over every verifier context `c` of the root's run, with
`ai2 = run.accounts[2]` and `la = c.accounts[3]`).

## 2. Plain meaning

The Pool reads the lane account (its `accounts[2]`) through `try_borrow_data` and decodes the lane tree from those
bytes. The verifier, called by CPI, takes its own snapshot (`owned.snapshot`) of the account it receives at entry
position 3 and decodes the lane tree from the snapshot. `LaneBytesShared` says: the bytes the Pool saw are the bytes
the verifier snapshotted. Together with the codec theorem `pool_verifier_lane_tree_eq` this makes the Pool's
`inputs.lane` tree and the verifier's authenticated live snapshot the same tree.

One detail of the text: the conclusion is a successful read (`.ok (.Ok data)`), so the statement also says that the
verifier's deferred snapshot error (a length mismatch, borrow failure) did not occur. For the real call this is
supplied separately by `authenticate_asq8_accounts` success (`auth_lane_bytes` gives `OwnedAccount.data la = .ok (.Ok bytes)`).

## 3. Runtime behaviour that backs it

A Solana CPI (`invoke`/`invoke_signed`) passes the caller's accounts to the callee by the runtime's account
serialization. The callee's `AccountInfo`s are deserialized from the instruction input region. For an account passed
read-only (the lane account is a read-only meta in the verifier call) the callee sees the account data as it is at
the moment of the call: the data of the caller's account, unmodified (a read-only account cannot be changed by the
callee, and the caller holds no mutable borrow at the call, else the SDK's `invoke` would fail with a borrow error
when it takes `try_borrow_mut` on writable accounts; for read-only accounts it takes shared borrows).
So: same account key, same data bytes at the CPI instant. The model has two separate Rust-to-Lean translations
(`AspisX2` Pool, `AspisX1` verifier) with opaque `Rc<RefCell<&mut [u8]>>` cells. The runtime fact is therefore:
the verifier's cell for the lane account holds the contents of the Pool's cell for the same account. In the Lean model
`dc : DataCells` is the carrier map from Pool cells to verifier cells (`AspisPaymentConcrete`), left free.

## 4. Do adopted rows already imply it?

Components found, all in `proofs/soundness/verifier-and-pool/refine/contracts/`:

| Row | Statement (short) | Contribution |
| --- | --- | --- |
| `S2TrustedSdkBorrow.PoolBorrowCarried cellBytes2` (X2) | `try_borrow_data a = ok (Ok guard, _)` and `deref guard = ok bytes` give `bytes = cellBytes2 a.data` | Pool side: guard bytes are the interpretation of the Pool cell |
| `S2TrustedSdkBorrow.tryBorrowData entryDomain cellBytes1 refBytes` (X1) | for `a` in the S2-ENTRY domain, borrow succeeds and `refBytes r = cellBytes1 a.data` | verifier side |
| `S2TrustedSdkBorrow.refDeref refBytes` (X1) | `deref r = ok (refBytes r)` | verifier side |
| `S2TrustedSdkBorrow.poolAccountInfoClone` (X2) | `clone a = ok (b, _)` gives `b = a` (Rc cells shared) | the Pool passes the same cells into the CPI infos |
| `RuntimeCpi.poolFrame`, `RuntimeCpi_S2TrustedSdkBorrow_*` frame rows | CPI changes no read-only/unpassed account | no change to the lane account across the CPI |

None of these relates `cellBytes1` (interpretation of X1 cells) to `cellBytes2` (interpretation of X2 cells) through
the carrier map `dc`. `PoolBorrowCarried` and `tryBorrowData` each speak about one package's own cells; the two
packages' `Rc`/`RefCell`/`Ref` are distinct opaque constants, and `dc` is a bare function with no property. The
comment in `AspisPaymentConcrete.lean` says so: "Opaque Rc/RefCell carriers are program-local ... carrier maps only;
RuntimeCpi/S2TrustedSdkBorrow must identify the actual shared cells."

**Answer: not implied. A new row is needed, but a small one.** What the adopted rows do give is shown by the new
compiled theorem `AspisE2E.LaneBytesCarried.laneBytesShared_of_carried_rows`
(`proofs/end-to-end/E2ELaneBytesCarried.lean`, exit 0, axioms: propext, Classical.choice, Quot.sound and the frozen
opaque SDK constants only; no sorryAx): `LaneBytesShared ai2 la` follows from `PoolBorrowCarried`, `tryBorrowData`,
`refDeref` (adopted) plus these premises, none of them adopted:

1. `hcompat : cellBytes1 (dc ai2.data) = cellBytes2 ai2.data`, the carrier-compatibility premise (NEW);
2. `a3.data = dc ai2.data` for the verifier-side account `a3` that was snapshotted into `la`
   (`hsnap_acct`; expected to follow from unfolding `verify_terminal_v1` and `paymentCpiEntry` together with
   `poolAccountInfoClone`, NOT checked in this pass: it is the account-identification half of the CPI frame, entry position 3 equals Pool `accounts[2]`);
3. `entryDomain a3` (S2-ENTRY: no outstanding mutable borrow at the verifier's entry), which is already a premise of the
   existing `tryBorrowData` row's use in `stage2_e1d_s2entry`;
4. `htotal : ∃ b, OwnedAccount.data la = ok (Ok b)`, available from `authenticate_asq8_accounts` success.

So the only genuinely new runtime content is (1), and (2) is a source-level fact still to be proved.

## 5. Proposed row text (for the owner; NOT adopted)

Name: `RuntimeCpi_S2TrustedSdkBorrow.carrierFaithful`.

> For the carrier map `dc` used to transport the Pool's `AccountInfo` cells to the verifier's, and the cell
> interpretations `cellBytes2` (Pool, as in `PoolBorrowCarried`) and `cellBytes1` (verifier, as in
> `tryBorrowData`): for every Pool data cell `rc` of an account passed to the verifier by the Pool's CPI,
> `cellBytes1 (dc rc) = cellBytes2 rc`. I.e. at the instant of the `invoke`, the verifier's cell for a passed account
> holds the bytes of the Pool's cell for that account.

Lean shape: `∀ rc, cellBytes1 (dc rc) = cellBytes2 rc` (restrict to rc occurring in the CPI infos if the owner
wants it narrower; the theorem only uses it at the lane account). Backing: Solana CPI account serialization
(callee `AccountInfo`s are deserialized from the caller's serialized account region; read-only accounts are not
modified by the callee). Its status as a runtime assumption is the same as `poolFrame` and the borrow rows: it is
about the SDK/runtime, not about Aspis code. Risk to flag: because `dc` is chosen per run (`dc` is a binder of
`TerminalRootAcceptanceSupport`), the row must be stated for the SAME `dc` that makes `ConcreteVerifierAccepts dc lc`
true; stating it for a fixed `dc` keeps it from being a trivially satisfiable "exists dc".

Classification for the owner: runtime/SDK row, not a cryptographic assumption, not a source-refinement gap.
