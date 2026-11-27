# Exact round-1 sources and statements

Every theorem below is a local source-helper or interface/fixture theorem, not a complete source-to-model or composed security theorem. File line numbers are one-based. Proofs are retained to disambiguate local definitions and every binder.

## AspisBorrowCarriedRead1.lean

Path: `docs/research/future-version/lean/refine/AspisBorrowCarriedRead1.lean`; SHA256 `aaf5337f751ac41aa40ee700bff5e2a24796fcae1ea4fc23199c8d674a586015`; clean receipt `BFIX-read-01`.

- `docs/research/future-version/lean/refine/AspisBorrowCarriedRead1.lean:7`: `theorem physical_borrow (cellBytes : PoolCellBytes)`
- `docs/research/future-version/lean/refine/AspisBorrowCarriedRead1.lean:20`: `theorem physical_clone_borrow (cellBytes : PoolCellBytes)`

```lean
import contracts.EntryData

namespace AspisRefine.BorrowFix1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment

/-- Physical read only for this passed account at this entry occurrence. -/
theorem physical_borrow (cellBytes : PoolCellBytes)
    (accounts : Slice solana_account_info.AccountInfo) (root : Execution21)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (entry : AspisContracts.EntryData cellBytes accounts root)
    (i : Usize) (a : solana_account_info.AccountInfo) (guard release bytes)
    (member : Slice.index_usize accounts i = .ok a)
    (borrow : solana_account_info.AccountInfo.try_borrow_data a = .ok (.Ok guard, release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes) :
    bytes = (root.pre a.key).copied_data.deref :=
  (carried a guard release bytes borrow read).trans (entry i a member)

/-- Clone reads require explicit carried-cell provenance to an entry account.
This does not assert that the opaque clone preserves cells. -/
theorem physical_clone_borrow (cellBytes : PoolCellBytes)
    (accounts : Slice solana_account_info.AccountInfo) (root : Execution21)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (entry : AspisContracts.EntryData cellBytes accounts root)
    (i : Usize) (a clone : solana_account_info.AccountInfo) (guard release bytes)
    (member : Slice.index_usize accounts i = .ok a)
    (sharing : clone.data = a.data)
    (borrow : solana_account_info.AccountInfo.try_borrow_data clone = .ok (.Ok guard, release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes) :
    bytes = (root.pre a.key).copied_data.deref := by
  have h := carried clone guard release bytes borrow read
  rw [sharing] at h
  exact h.trans (entry i a member)

#print axioms physical_borrow
#print axioms physical_clone_borrow
end AspisRefine.BorrowFix1
```

## EntryData.lean

Path: `docs/research/future-version/lean/refine/contracts/EntryData.lean`; SHA256 `005a0918cb92162b32841ccc4e1ad4fef455c52aac38dc617859185145cd18de`; clean receipt `BFIX-entrydata-02`.

- `docs/research/future-version/lean/refine/contracts/EntryData.lean:11`: `def _root_.AspisContracts.EntryData (cellBytes : PoolCellBytes)`

```lean
import contracts.S2TrustedSdkBorrow_PoolBorrowCarried
import AspisTransactionRealisation21

/-! ADOPTED runtime input-deserialization row, OWNER-DECISIONS-20261118 item 7.
This occurrence's actual complete entry slice carries root.pre data, including
duplicates. EntryOwner is owner-only and does not cover this statement.
Runtime-class twin of EntryOwner; not a source theorem or whole-handler premise. -/
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment

def _root_.AspisContracts.EntryData (cellBytes : PoolCellBytes)
    (accounts : Slice solana_account_info.AccountInfo) (root : Execution21) : Prop :=
  ∀ i a, Slice.index_usize accounts i = .ok a →
    cellBytes a.data = (root.pre a.key).copied_data.deref

#print axioms AspisContracts.EntryData
end AspisX2
```

## EntryLamports.lean

Path: `docs/research/future-version/lean/refine/contracts/EntryLamports.lean`; SHA256 `3784843d8eba6676e0b4361a57a9f302e4a107d5b71bdf07b2409e463d2ae2ba`; clean receipt `BFIX-entrylamports-01`.

- `docs/research/future-version/lean/refine/contracts/EntryLamports.lean:11`: `def _root_.AspisContracts.EntryLamports (cellLamports : PoolCellLamports)`

```lean
import AspisTransactionRealisation21

/-! ADOPTED runtime input-deserialization row, OWNER-DECISIONS-20261118 item 7.
Included because full-copy consumers observe balances. No lamports accessor
semantics or borrow success is inferred. EntryOwner covers owner only. -/
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment

abbrev PoolCellLamports := alloc.rc.Rc (core.cell.RefCell U64) → U64

def _root_.AspisContracts.EntryLamports (cellLamports : PoolCellLamports)
    (accounts : Slice solana_account_info.AccountInfo) (root : Execution21) : Prop :=
  ∀ i a, Slice.index_usize accounts i = .ok a →
    cellLamports a.lamports = (root.pre a.key).copied_lamports

#print axioms AspisContracts.EntryLamports
end AspisX2
```

## RuntimeCpi_S2TrustedSdkBorrow_copyOneStateAt.lean

Path: `docs/research/future-version/lean/refine/contracts/RuntimeCpi_S2TrustedSdkBorrow_copyOneStateAt.lean`; SHA256 `e22d4984c6012561380b08e9c3ee7b265809b69f0bdf22d23878c79204233cb0`; clean receipt `BFIX-copyone-01`.

- `docs/research/future-version/lean/refine/contracts/RuntimeCpi_S2TrustedSdkBorrow_copyOneStateAt.lean:11`: `def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneStateAt`

```lean
import contracts.RuntimeCpi_copyOccurrence1

/-! Corrected occurrence-indexed realization of the adopted RuntimeCpi +
S2TrustedSdkBorrow copy row. No unguarded all-before physical linkage.
execute n is this reached occurrence's read-back semantics. Connecting it
to the emitted boundary at that occurrence remains a source/runtime obligation.
Frames and error propagation are separate contracts, not asserted here. -/
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.BorrowFix1

def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneStateAt
    (execute : Nat → SignedCopyOneSemantics) (calls : List Execution21) (n : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (index : Usize) (root : Execution21) : Prop :=
  ReachedCall calls n ix infos root → ∀ copy account,
    execute n ix infos seeds index = .ok (.Ok copy) →
    Slice.index_usize infos index = .ok account →
    root.post account.key = copy

#print axioms AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneStateAt
end AspisX2
```

## RuntimeCpi_S2TrustedSdkBorrow_copyTwoDataAt.lean

Path: `docs/research/future-version/lean/refine/contracts/RuntimeCpi_S2TrustedSdkBorrow_copyTwoDataAt.lean`; SHA256 `2d79d00c98fed60310ea3410cd1f04aeac146be09d08cedcfa2abd119da07c85`; clean receipt `BFIX-copytwo-01`.

- `docs/research/future-version/lean/refine/contracts/RuntimeCpi_S2TrustedSdkBorrow_copyTwoDataAt.lean:11`: `def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt`

```lean
import contracts.RuntimeCpi_copyOccurrence1

/-! Corrected occurrence-indexed realization of the adopted RuntimeCpi +
S2TrustedSdkBorrow copy row. No unguarded all-before physical linkage.
execute n is this reached occurrence's read-back semantics. Connecting it
to the emitted boundary at that occurrence remains a source/runtime obligation.
Frames and error propagation are separate contracts, not asserted here. -/
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.BorrowFix1

def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt
    (execute : Nat → SignedCopyTwoSemantics) (calls : List Execution21) (n : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (first second : Usize) (root : Execution21) : Prop :=
  ReachedCall calls n ix infos root → ∀ v d a b,
    execute n ix infos seeds first second = .ok (.Ok (v,d)) →
    Slice.index_usize infos first = .ok a →
    Slice.index_usize infos second = .ok b →
    v.copied_data.deref = (root.post a.key).copied_data.deref ∧
    d.copied_data.deref = (root.post b.key).copied_data.deref

#print axioms AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt
end AspisX2
```

## RuntimeCpi_S2TrustedSdkBorrow_ownerCopyStateAt.lean

Path: `docs/research/future-version/lean/refine/contracts/RuntimeCpi_S2TrustedSdkBorrow_ownerCopyStateAt.lean`; SHA256 `bca61e5b1aad6ee45901869d7d486cf00ceb3df45e2b73f8a0b5a6ef1cbd872a`; clean receipt `BFIX-ownercopy-01`.

- `docs/research/future-version/lean/refine/contracts/RuntimeCpi_S2TrustedSdkBorrow_ownerCopyStateAt.lean:16`: `def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt`

```lean
import contracts.RuntimeCpi_copyOccurrence1

/-! Corrected occurrence-indexed realization of the adopted RuntimeCpi +
S2TrustedSdkBorrow copy row. No unguarded all-before physical linkage.
execute n is this reached occurrence's read-back semantics. Connecting it
to the emitted boundary at that occurrence remains a source/runtime obligation.
Frames and error propagation are separate contracts, not asserted here. -/
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.BorrowFix1

abbrev OwnerCopySemantics1 := solana_instruction.Instruction →
  Slice solana_account_info.AccountInfo → Slice (Slice (Slice U8)) → Usize → Usize →
  Result (core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1)
    solana_program_error.ProgramError)

def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
    (execute : Nat → OwnerCopySemantics1) (calls : List Execution21) (n : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (ownerIndex copyIndex : Usize) (root : Execution21) : Prop :=
  ReachedCall calls n ix infos root → ∀ owner copy account,
    execute n ix infos seeds ownerIndex copyIndex = .ok (.Ok (owner,copy)) →
    Slice.index_usize infos copyIndex = .ok account →
    root.post account.key = copy

#print axioms AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
end AspisX2
```

## RuntimeCpi_copyOccurrence1.lean

Path: `docs/research/future-version/lean/refine/contracts/RuntimeCpi_copyOccurrence1.lean`; SHA256 `e8d6e3967a272986d498eadce69b45760958d2ed99f3aeb46e134ab6fa78defa`; clean receipt `BFIX-occurrence-01`.

- `docs/research/future-version/lean/refine/contracts/RuntimeCpi_copyOccurrence1.lean:12`: `def ReachedCall (calls : List Execution21) (n : Nat)`
- `docs/research/future-version/lean/refine/contracts/RuntimeCpi_copyOccurrence1.lean:19`: `def SuccessiveCalls (calls : List Execution21) : Prop :=`

```lean
import AspisTransactionRealisation21
import contracts.RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyOne
import contracts.RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyTwo

/-! Occurrence domain for corrected RuntimeCpi/S2 copy contracts.
calls is the ordered reached-call list, not all possible physical states.
Its connection to the source log and actual seeds is a caller obligation.
No copied field, writable frame, or whole-handler result is stored here. -/
namespace AspisRefine.BorrowFix1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment

def ReachedCall (calls : List Execution21) (n : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (root : Execution21) : Prop :=
  calls[n]? = some root ∧ ∃ signers before after body,
    root = .call ix infos signers before after true body

/-- The next call's pre is exactly its predecessor's post, over all keys. -/
def SuccessiveCalls (calls : List Execution21) : Prop :=
  ∀ n a b, calls[n]? = some a → calls[n+1]? = some b → b.pre = a.post

end AspisRefine.BorrowFix1
```

## S2TrustedSdkBorrow_PoolBorrowCarried.lean

Path: `docs/research/future-version/lean/refine/contracts/S2TrustedSdkBorrow_PoolBorrowCarried.lean`; SHA256 `1394f65c5910a2baad0c882e8d78fe8bebd56986d07722e788e7bbea99bec66b`; clean receipt `BFIX-carried-01`.

- `docs/research/future-version/lean/refine/contracts/S2TrustedSdkBorrow_PoolBorrowCarried.lean:14`: `def _root_.AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried`

```lean
import AspisX2.Funs

/-! Corrected encoding of the ADOPTED S2TrustedSdkBorrow read-side row.
Pool trust map: try_borrow_data and Ref::deref. SDK solana-account-info 2.3.0
lib.rs:121-125: data.try_borrow(), mapped to AccountBorrowFailed on failure.
The returned shared reference reads the AccountInfo's OWN carried cell.
No physical state parameter; no success assertion; no entry reconstruction.
A cell interpretation is a snapshot, never an implicit clock. -/
namespace AspisX2
open Aeneas Aeneas.Std

abbrev PoolCellBytes := alloc.rc.Rc (core.cell.RefCell (Slice U8)) → Slice U8

def _root_.AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried
    (cellBytes : PoolCellBytes) : Prop :=
  ∀ a guard release bytes,
    solana_account_info.AccountInfo.try_borrow_data a = .ok (.Ok guard, release) →
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes →
    bytes = cellBytes a.data

#print axioms AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried
end AspisX2
```

## AspisBorrowChangingFixture1.lean

Path: `docs/research/future-version/lean/refine/AspisBorrowChangingFixture1.lean`; SHA256 `edbebcaa2924b8d02d60a7f4911d2fb4ba297d8b9e71fdc494d73c7798e480f8`; clean receipt `BFIX-changing-03`.

- `docs/research/future-version/lean/refine/AspisBorrowChangingFixture1.lean:14`: `def laneImage (header : Array U8 88#usize) (counter : U8)`
- `docs/research/future-version/lean/refine/AspisBorrowChangingFixture1.lean:21`: `theorem lane_image_changes (header : Array U8 88#usize)`
- `docs/research/future-version/lean/refine/AspisBorrowChangingFixture1.lean:32`: `theorem lane_image_width (header : Array U8 88#usize) (counter : U8)`
- `docs/research/future-version/lean/refine/AspisBorrowChangingFixture1.lean:38`: `def singletonInfo (a : solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=`
- `docs/research/future-version/lean/refine/AspisBorrowChangingFixture1.lean:41`: `theorem singleton_member (a : solana_account_info.AccountInfo) :`
- `docs/research/future-version/lean/refine/AspisBorrowChangingFixture1.lean:45`: `private theorem singleton_selected (a b : solana_account_info.AccountInfo) (i : Usize)`
- `docs/research/future-version/lean/refine/AspisBorrowChangingFixture1.lean:57`: `def dataCopy (base : account_write.AccountCopyV1) (bytes : Slice U8) : account_write.AccountCopyV1 :=`
- `docs/research/future-version/lean/refine/AspisBorrowChangingFixture1.lean:65`: `theorem changing_interface_satisfier`

```lean
import AspisBorrowCopyFixtures1
import AspisBorrowCarriedRead1
import contracts.S2TrustedSdkBorrow_poolTryBorrowDataBytes

/-! Relative interface satisfier: actual opaque SDK successes are explicit source
preconditions, never fabricated. The adopted carried row reconstructs two entry
snapshots. Copy semantics are supplied models, not emitted CPI realizations.
This is not a deposit/transfer/withdrawal source execution. -/
noncomputable section
namespace AspisRefine.BorrowFix1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisContracts.RuntimeCpi_S2TrustedSdkBorrow

def laneImage (header : Array U8 88#usize) (counter : U8)
    (tail : Array U8 679#usize) : Slice U8 :=
  Slice.from (header.val ++ counter :: tail.val) (by
    have h := header.length_eq; have t := tail.length_eq
    simp only [List.length_append,List.length_cons] at *
    scalar_tac)

theorem lane_image_changes (header : Array U8 88#usize)
    (oldTail newTail : Array U8 679#usize) :
    laneImage header 0#u8 oldTail ≠ laneImage header 1#u8 newTail := by
  intro eq
  have lists := congrArg (fun s : Slice U8 => s.val) eq
  simp only [laneImage,Slice.from_val] at lists
  have head := (List.cons.inj (List.append_cancel_left lists)).1
  have values := congrArg (fun b : U8 => b.val) head
  simp only [UScalar.ofNatCore_val_eq] at values
  omega

theorem lane_image_width (header : Array U8 88#usize) (counter : U8)
    (tail : Array U8 679#usize) : (laneImage header counter tail).val.length = 768 := by
  simp only [laneImage,Slice.from_val]
  simp only [List.length_append,List.length_cons,header.length_eq,tail.length_eq]
  rfl

def singletonInfo (a : solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Array.to_slice (Array.make 1#usize [a])

theorem singleton_member (a : solana_account_info.AccountInfo) :
    Slice.index_usize (singletonInfo a) 0#usize = .ok a := by
  simp [singletonInfo,Slice.index_usize,Array.to_slice,Array.make]

private theorem singleton_selected (a b : solana_account_info.AccountInfo) (i : Usize)
    (h : Slice.index_usize (singletonInfo a) i = .ok b) : b = a := by
  have hb := Slice.index_usize_spec (singletonInfo a) i
  have inBounds : i.val < (singletonInfo a).val.length := by
    by_contra hn
    simp [Slice.index_usize,not_lt.mp hn] at h
  have values : (singletonInfo a).val = [a] := by
    simp [singletonInfo,Array.to_slice,Array.make]
  have hi : i.val = 0 := by simpa [values] using inBounds
  simp [singletonInfo,Slice.index_usize,Array.to_slice,Array.make,hi] at h
  exact h.symm

def dataCopy (base : account_write.AccountCopyV1) (bytes : Slice U8) : account_write.AccountCopyV1 :=
  {base with copied_data := ⟨bytes⟩}

/-- Given two successful source reads and the adopted carried-cell row, build
physical entry states, a threaded two-call list, and successful C1/C2/CO models.
The 0-to-1 lane images make the OLD pair of global snapshot rows impossible.
No EntryData, physical read equation, copied-state conclusion, or sequence
security theorem is assumed. Fresh occurrence handles/provenance remain explicit. -/
theorem changing_interface_satisfier
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (a0 a1 : solana_account_info.AccountInfo)
    (guard0 release0 guard1 release1)
    (header : Array U8 88#usize) (oldTail newTail : Array U8 679#usize)
    (borrow0 : solana_account_info.AccountInfo.try_borrow_data a0 = .ok (.Ok guard0,release0))
    (read0 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard0 = .ok (laneImage header 0#u8 oldTail))
    (borrow1 : solana_account_info.AccountInfo.try_borrow_data a1 = .ok (.Ok guard1,release1))
    (read1 : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard1 = .ok (laneImage header 1#u8 newTail))
    (base : account_write.AccountCopyV1) (ix : solana_instruction.Instruction)
    (seeds : Slice (Slice (Slice U8))) :
    ∃ (s0 s1 : PhysicalAccountState) (r0 r1 : Execution21)
      (one : Nat → SignedCopyOneSemantics) (two : Nat → SignedCopyTwoSemantics)
      (owner : Nat → OwnerCopySemantics1),
      r0.pre = s0 ∧ r0.post = s1 ∧ r1.pre = s1 ∧
      ReachedCall [r0,r1] 0 ix (singletonInfo a0) r0 ∧
      ReachedCall [r0,r1] 1 ix (singletonInfo a1) r1 ∧
      SuccessiveCalls [r0,r1] ∧
      AspisContracts.EntryData cellBytes (singletonInfo a0) r0 ∧
      AspisContracts.EntryData cellBytes (singletonInfo a1) r1 ∧
      AspisContracts.EntryLamports (fun _ => base.copied_lamports) (singletonInfo a0) r0 ∧
      AspisContracts.EntryLamports (fun _ => base.copied_lamports) (singletonInfo a1) r1 ∧
      (∀ n root infos, (n = 0 ∧ root = r0 ∧ infos = singletonInfo a0) ∨
        (n = 1 ∧ root = r1 ∧ infos = singletonInfo a1) →
        copyOneStateAt one [r0,r1] n ix infos seeds 0#usize root ∧
        copyTwoDataAt two [r0,r1] n ix infos seeds 0#usize 0#usize root ∧
        ownerCopyStateAt owner [r0,r1] n ix infos seeds 0#usize 0#usize root) ∧
      (s0 a0.key).copied_data.deref ≠ (s1 a0.key).copied_data.deref ∧
      ¬ (AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
          (fun k => (s0 k).copied_data.deref) ∧
        AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
          (fun k => (s1 k).copied_data.deref)) := by
  let c0 := dataCopy base (laneImage header 0#u8 oldTail)
  let c1 := dataCopy base (laneImage header 1#u8 newTail)
  let v : Nat → account_write.AccountCopyV1 := fun n => if n = 0 then c0 else c1
  let r0 := fixtureCall ix (singletonInfo a0) (v 0) (v 1)
  let r1 := fixtureCall ix (singletonInfo a1) (v 1) (v 2)
  have changed : c0.copied_data.deref ≠ c1.copied_data.deref := by
    simpa [c0,c1,dataCopy,alloc.vec.Vec.deref,alloc.vec.Vec.val] using lane_image_changes header oldTail newTail
  refine ⟨fixtureState c0,fixtureState c1,r0,r1,fixtureOne v,fixtureTwo v,fixtureOwner v,
    rfl,rfl,rfl,?_,?_,?_,?_,?_,(fun _ _ _ => rfl),(fun _ _ _ => rfl),?_,changed,?_⟩
  · exact ⟨rfl,[],fixtureState (v 0),fixtureState (v 1),
      .atom (fixtureState (v 0)) (fixtureState (v 1)),rfl⟩
  · exact ⟨rfl,[],fixtureState (v 1),fixtureState (v 2),
      .atom (fixtureState (v 1)) (fixtureState (v 2)),rfl⟩
  · intro n a b ha hb
    cases n with
    | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at ha
              simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at hb
              subst a; subst b; rfl
    | succ n => cases n <;> simp at hb
  · intro i a member
    have eq := singleton_selected a0 a i member
    subst a
    simpa [r0,fixtureCall,Execution21.pre,fixtureState,v,c0,dataCopy,
      alloc.vec.Vec.deref,alloc.vec.Vec.val] using (carried a0 guard0 release0 _ borrow0 read0).symm
  · intro i a member
    have eq := singleton_selected a1 a i member
    subst a
    simpa [r1,fixtureCall,Execution21.pre,fixtureState,v,c1,dataCopy,
      alloc.vec.Vec.deref,alloc.vec.Vec.val] using (carried a1 guard1 release1 _ borrow1 read1).symm
  · intro n root infos cases
    rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact copy_satisfiers v ix (singletonInfo a0) seeds 0#usize 0#usize [r0,r1] 0
    · exact copy_satisfiers v ix (singletonInfo a1) seeds 0#usize 0#usize [r0,r1] 1
  · rintro ⟨old0,old1⟩
    exact changed ((old0 a0 guard0 release0 _ borrow0 read0).symm.trans
      (old1 a0 guard0 release0 _ borrow0 read0))

#print axioms lane_image_changes
#print axioms lane_image_width
#print axioms singleton_member
#print axioms singleton_selected
#print axioms changing_interface_satisfier
end AspisRefine.BorrowFix1
```

## AspisBorrowCopyFixtures1.lean

Path: `docs/research/future-version/lean/refine/AspisBorrowCopyFixtures1.lean`; SHA256 `3d6c5977c9809c6311373df1ef30ce35a203ad9d265424b907e5942c4ebd7c01`; clean receipt `BFIX-fixtures-02`.

- `docs/research/future-version/lean/refine/AspisBorrowCopyFixtures1.lean:16`: `def fixtureState (v : account_write.AccountCopyV1) : PhysicalAccountState := fun _ => v`
- `docs/research/future-version/lean/refine/AspisBorrowCopyFixtures1.lean:18`: `def fixtureCall (ix : solana_instruction.Instruction)`
- `docs/research/future-version/lean/refine/AspisBorrowCopyFixtures1.lean:24`: `def fixtureOne (v : Nat → account_write.AccountCopyV1) : Nat → SignedCopyOneSemantics :=`
- `docs/research/future-version/lean/refine/AspisBorrowCopyFixtures1.lean:26`: `def fixtureTwo (v : Nat → account_write.AccountCopyV1) : Nat → SignedCopyTwoSemantics :=`
- `docs/research/future-version/lean/refine/AspisBorrowCopyFixtures1.lean:28`: `def fixtureOwner (v : Nat → account_write.AccountCopyV1) : Nat → OwnerCopySemantics1 :=`
- `docs/research/future-version/lean/refine/AspisBorrowCopyFixtures1.lean:32`: `theorem copy_satisfiers (v : Nat → account_write.AccountCopyV1)`
- `docs/research/future-version/lean/refine/AspisBorrowCopyFixtures1.lean:61`: `theorem copy_one_violator`
- `docs/research/future-version/lean/refine/AspisBorrowCopyFixtures1.lean:75`: `theorem copy_two_violator`
- `docs/research/future-version/lean/refine/AspisBorrowCopyFixtures1.lean:89`: `theorem owner_copy_violator`
- `docs/research/future-version/lean/refine/AspisBorrowCopyFixtures1.lean:102`: `def fixtureCalls (v : Nat → account_write.AccountCopyV1)`
- `docs/research/future-version/lean/refine/AspisBorrowCopyFixtures1.lean:109`: `theorem two_occurrence_satisfier (v : Nat → account_write.AccountCopyV1)`

```lean
import contracts.RuntimeCpi_S2TrustedSdkBorrow_copyOneStateAt
import contracts.RuntimeCpi_S2TrustedSdkBorrow_copyTwoDataAt
import contracts.RuntimeCpi_S2TrustedSdkBorrow_ownerCopyStateAt
import contracts.EntryData
import contracts.EntryLamports

/-! Nonempty occurrence-interface fixtures. These construct read-back semantics,
not an implementation of the opaque emitted SDK, runtime, or Pool handlers.
The real changing-data joint source satisfier remains a separate obligation. -/
noncomputable section
namespace AspisRefine.BorrowFix1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisContracts.RuntimeCpi_S2TrustedSdkBorrow

/-- Uniform states allow any passed slice, including duplicate keys. -/
def fixtureState (v : account_write.AccountCopyV1) : PhysicalAccountState := fun _ => v

def fixtureCall (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (b a : account_write.AccountCopyV1) : Execution21 :=
  .call ix infos [] (fixtureState b) (fixtureState a) true
    (.atom (fixtureState b) (fixtureState a))

def fixtureOne (v : Nat → account_write.AccountCopyV1) : Nat → SignedCopyOneSemantics :=
  fun n _ _ _ _ => .ok (.Ok (v (n+1)))
def fixtureTwo (v : Nat → account_write.AccountCopyV1) : Nat → SignedCopyTwoSemantics :=
  fun n _ _ _ _ _ => .ok (.Ok (v (n+1),v (n+1)))
def fixtureOwner (v : Nat → account_write.AccountCopyV1) : Nat → OwnerCopySemantics1 :=
  fun n _ _ _ _ _ => .ok (.Ok ((v (n+1)).copied_owner,v (n+1)))

/-- All three successful copy contracts hold at an actual selected occurrence. -/
theorem copy_satisfiers (v : Nat → account_write.AccountCopyV1)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (first second : Usize)
    (calls : List Execution21) (n : Nat) :
    copyOneStateAt (fixtureOne v) calls n ix infos seeds first
      (fixtureCall ix infos (v n) (v (n+1))) ∧
    copyTwoDataAt (fixtureTwo v) calls n ix infos seeds first second
      (fixtureCall ix infos (v n) (v (n+1))) ∧
    ownerCopyStateAt (fixtureOwner v) calls n ix infos seeds first second
      (fixtureCall ix infos (v n) (v (n+1))) := by
  constructor
  · intro _ copy account result _
    have equal := core.result.Result.Ok.inj (Result.ok_injective result)
    cases equal
    rfl
  constructor
  · intro _ a b c d result _ _
    have equal := core.result.Result.Ok.inj (Result.ok_injective result)
    have ea := congrArg Prod.fst equal
    have eb := congrArg Prod.snd equal
    cases ea
    cases eb
    exact ⟨rfl,rfl⟩
  · intro _ owner copy account result _
    have equal := congrArg Prod.snd (core.result.Result.Ok.inj (Result.ok_injective result))
    cases equal
    rfl

/-- A wrong returned full copy violates C1 at a reached successful call. -/
theorem copy_one_violator
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (i : Usize)
    (a : solana_account_info.AccountInfo) (member : Slice.index_usize infos i = .ok a)
    (before good bad : account_write.AccountCopyV1) (different : good ≠ bad) :
    ¬ copyOneStateAt (fun _ _ _ _ _ => .ok (.Ok bad))
      [fixtureCall ix infos before good] 0 ix infos seeds i
      (fixtureCall ix infos before good) := by
  intro h
  have eq := h ⟨rfl,[],fixtureState before,fixtureState good,
    .atom (fixtureState before) (fixtureState good),rfl⟩ bad a rfl member
  exact different eq

/-- Wrong data violates C2, even though owner and lamports are unobserved. -/
theorem copy_two_violator
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (i : Usize)
    (a : solana_account_info.AccountInfo) (member : Slice.index_usize infos i = .ok a)
    (before good bad : account_write.AccountCopyV1)
    (different : bad.copied_data.deref ≠ good.copied_data.deref) :
    ¬ copyTwoDataAt (fun _ _ _ _ _ _ => .ok (.Ok (bad,bad)))
      [fixtureCall ix infos before good] 0 ix infos seeds i i
      (fixtureCall ix infos before good) := by
  intro h
  exact different (h ⟨rfl,[],fixtureState before,fixtureState good,
    .atom (fixtureState before) (fixtureState good),rfl⟩ bad bad a a rfl member member).1

/-- CO observes the full copy; the separately returned owner is not linked. -/
theorem owner_copy_violator
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (i : Usize)
    (a : solana_account_info.AccountInfo) (member : Slice.index_usize infos i = .ok a)
    (before good bad : account_write.AccountCopyV1) (different : good ≠ bad) :
    ¬ ownerCopyStateAt (fun _ _ _ _ _ _ => .ok (.Ok (bad.copied_owner,bad)))
      [fixtureCall ix infos before good] 0 ix infos seeds i i
      (fixtureCall ix infos before good) := by
  intro h
  have eq := h ⟨rfl,[],fixtureState before,fixtureState good,
    .atom (fixtureState before) (fixtureState good),rfl⟩ bad.copied_owner bad a rfl member
  exact different eq

def fixtureCalls (v : Nat → account_write.AccountCopyV1)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo) :=
  [fixtureCall ix infos (v 0) (v 1),fixtureCall ix infos (v 1) (v 2)]

/-- Two reached calls, threaded at the middle state, with entry reconstruction
and all three corrected copy contracts. Snapshot interpretations are explicitly
indexed by occurrence; no globally fixed cell is silently treated as a clock. -/
theorem two_occurrence_satisfier (v : Nat → account_write.AccountCopyV1)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (first second : Usize) :
    SuccessiveCalls (fixtureCalls v ix infos) ∧
    ∀ n, n < 2 →
      let root := fixtureCall ix infos (v n) (v (n+1))
      ReachedCall (fixtureCalls v ix infos) n ix infos root ∧
      AspisContracts.EntryData (fun _ => (v n).copied_data.deref) infos root ∧
      AspisContracts.EntryLamports (fun _ => (v n).copied_lamports) infos root ∧
      copyOneStateAt (fixtureOne v) (fixtureCalls v ix infos) n ix infos seeds first root ∧
      copyTwoDataAt (fixtureTwo v) (fixtureCalls v ix infos) n ix infos seeds first second root ∧
      ownerCopyStateAt (fixtureOwner v) (fixtureCalls v ix infos) n ix infos seeds first second root := by
  constructor
  · intro n a b ha hb
    cases n with
    | zero => simp [fixtureCalls] at ha hb; subst a; subst b; rfl
    | succ n => cases n <;> simp [fixtureCalls] at hb
  · intro n hn
    have reached : ReachedCall (fixtureCalls v ix infos) n ix infos
        (fixtureCall ix infos (v n) (v (n+1))) := by
      constructor
      · have : n = 0 ∨ n = 1 := by omega
        rcases this with rfl | rfl <;> rfl
      · exact ⟨[],fixtureState (v n),fixtureState (v (n+1)),
          .atom (fixtureState (v n)) (fixtureState (v (n+1))),rfl⟩
    exact ⟨reached,(fun _ _ _ => rfl),(fun _ _ _ => rfl),
      copy_satisfiers v ix infos seeds first second _ n⟩

#print axioms copy_satisfiers
#print axioms copy_one_violator
#print axioms copy_two_violator
#print axioms owner_copy_violator
#print axioms two_occurrence_satisfier
end AspisRefine.BorrowFix1
```
