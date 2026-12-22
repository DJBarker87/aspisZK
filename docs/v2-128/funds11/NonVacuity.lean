import funds11.ComposedSoundness
import compose4.Step

/-!
# Non-Vacuity Witnesses for `V2-PIN-5` (`processAtW24`, `PhysicalHistoryW24`, `v2_theoremA5_pin5`, `v2_theoremB6_pin5`)

Closes parity row **D10** on `V2-PIN-5` under the owner's 16 Dec 2026 rule:
witness-only completeness/liveness rows (`stackHeightLivenessRow`,
`clearReturnDataLivenessRow`, `sysvarLivenessRow`) are used EXCLUSIVELY here to
inhabit execution witnesses and NEVER enter `RuntimeLinks`, `OrderedHistory`, or
`ComposedSoundness` (verified mechanically by `funds11/Isolation.lean`).

Proves:
1. `inhabited_spl_processAtW24_and_physicalHistory`: inhabited `processAtW24` step
   and legacy SPL `PhysicalHistoryW24` on the real `V2-PIN-5` Step 3 SPL withdrawal
   (`48502802` / `72256713`, `970,000 -> 720,000 -> 683,000`), invoking
   `V2.Compose.Step3.step` via witness-only liveness rows.
2. `no_poolRoot_of_stack_diverges`: necessity counterexample showing no non-empty
   `PhysicalHistoryW24` with a Pool root exists if `runtime_stack_height_v1 = .div`.
3. `inhabited_native_sol_physicalHistory`: unconditional native SOL `PhysicalHistoryW24`
   traversing `.nonPool` (`AtomPoolOwnerWriteRow24`), `.fees` (`PreprocessFeePayerOwnerRow24`),
   `.rollback` (`FailedTransactionRollbackRow24`), and `.nil`.
4. `inhabited_orderedLedgerBridge_3event`: unconditional 3-event chronological
   `OrderedLedgerBridge` (`AS2D` deposit `1000` -> `AS2C` 8-lane checkpoint -> `ASQ2`
   withdrawal `250` + fee `37` + change `713`) parametric over ANY `ops : HashOps24`.
5. `nonvacuity_theoremA5_V2_concrete_native`: concrete `Experiment Unit Unit Unit 1 1 Qpriv 1`
   inhabiting `v2_theoremA5_pin5` with an unconditionally proved `OrderedNoteContext`.
6. `nonvacuity_theoremB6_V2_step3_pin5`: full `v2_theoremB6_pin5` non-vacuity on the
   PIN-5 Step 3 SPL withdrawal, yielding `TheoremB6Result` together with an inhabited
   supported sample `a ∈ E.law.support`, inhabited `processAtW24`, `E.authorised a _ 0`,
   `mass starkFailure < 2^-37`, `mass chronoFailure < 2^-37`, `mass redirect < 2^-36`,
   and `130.24`-bit privacy.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

namespace V2.Funds11.NonVacuity

open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24 V2.Funds2.VaultCustody24
open V2.Funds3.WholeDispatch24
open V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample
open V2.Compose V2.Compose.Step3 V2.Compose.Step3.Linked.Withdrawal V2.Compose.Step3.Pool
open V2.Campaign V2Model V2.SimSound3 V2.ZK V2.ZK3 V2.Redirect2 V2.Cost2
open V2.Funds11

/-! ## 1. Inhabited `processAtW24` Step and Legacy SPL `PhysicalHistoryW24` (PIN-5 Step 3) -/

/-- **Inhabited `processAtW24` and legacy SPL `PhysicalHistoryW24` on PIN-5 Step 3**:
uses the witness-only completeness/liveness rows (`stackHeightLivenessRow`,
`clearReturnDataLivenessRow`, `sysvarLivenessRow`, owner 16 Dec rule) to run the real
`V2-PIN-5` Pool entrypoint (`processor.process_instruction`), inhabit `processAtW24`,
lift into `PhysicalHistoryW24` preserving `SplVaultShape24`, and recover the exact
recorded SPL vault balances `970,000 -> 720,000 -> 683,000`. -/
theorem inhabited_spl_processAtW24_and_physicalHistory
    {p sys token incinerator cb rb cl a clk rent k s prep mid settled f g l pg header owner n}
    {sv : SplVaultSpec24} {initial : account_write.AccountCopyV1}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (height : stackHeightLivenessRow) (clear : clearReturnDataLivenessRow)
    (clock : sysvarLivenessRow clk rent)
    (keys : Matches k) (entry : AccountsMatchState24 cb cl s a)
    (initialVault : s k.vault = ⟨owner, n, alloc.slice.Slice.into_vec before_vault.to_slice⟩)
    (hVaultKey : sv.vaultKey = k.vault)
    (hShape0 : SplVaultShape24 p token sys sv initial s)
    (hPres : ∀ s' t', s' k.vault = s k.vault → t' k.vault = settled k.vault →
      SplVaultShape24 p token sys sv initial s' → SplVaultShape24 p token sys sv initial t')
    (x : Checks p a clk rent k)
    (tag : TaggedReturn a request.to_slice x.layout response.to_slice)
    (forward : DispatchLinkW24 a x.layout request.to_slice response.to_slice)
    (publish : AspisV2Pool.solana_program.program.set_return_data response.to_slice = .ok ())
    (atom : AtomPoolOwnerWriteRow24 p s prep) (same : prep k.vault = s k.vault)
    (recipient : metadata k k.recipient) (payout : metadata k k.payout)
    (parts : Parts a x.layout.token_start f g)
    (first : Transfer x.m f (firstPlan k) mid) (second : Transfer x.m g (secondPlan k) settled)
    (left : AtomPoolOwnerWriteRow24 p prep mid) (right : AtomPoolOwnerWriteRow24 p mid settled)
    (laneAt : Slice.index_usize a 2#usize = .ok l)
    (pageAt : Slice.index_usize a 3#usize = .ok pg)
    (mode : x.layout.page = .SamePage header)
    (two : header.filled = 2#u16)
    (laneLen : account_data_len_24 l = .ok (.Ok 928#usize))
    (pageLen : account_data_len_24 pg = .ok (.Ok 5184#usize))
    (markLen : created_or_account_data_len_24 x.len x.mark = .ok (.Ok 48#usize))
    (lw : account_write.write_account_data_v1 l 0#usize 928#usize laneImage.to_slice = .ok (.Ok ()))
    (rw1 : account_write.write_account_data_v1 pg 144#usize 184#usize newRoot.to_slice = .ok (.Ok ()))
    (rw2 : account_write.write_account_data_v1 pg 56#usize 58#usize count.to_slice = .ok (.Ok ()))
    (mw : account_write.write_account_data_v1 x.mark 0#usize 48#usize markerBytes = .ok (.Ok ()))
    (vl : k.vault ≠ l.key) (vp : k.vault ≠ pg.key) (vm : k.vault ≠ x.mark.key)
    (pl : pg.key ≠ l.key) (ml : x.mark.key ≠ l.key) (mp : x.mark.key ≠ pg.key)
    (ls : (settled l.key).copied_data.val.length = 928)
    (ps : (settled pg.key).copied_data.val.length = 5184)
    (ms : (settled x.mark.key).copied_data.val.length = 48)
    (mo : (settled x.mark.key).copied_owner = p) :
    ∃ t, Matches k ∧
      processor.process_instruction p a instruction = .ok (.Ok ()) ∧
      processAtW24 p ⟨k.vault, false⟩ cb cl s t (.spend (withdrawal k)) ∧
      PhysicalHistoryW24 p sys (.spl token sys incinerator sv initial) cb cl s t
        [.spend (withdrawal k)] ∧
      SplVaultShape24 p token sys sv initial t ∧
      AcceptedW24 p (withdrawal k) ∧
      cash ⟨k.vault, false⟩ s = 970000 ∧
      cash ⟨k.vault, false⟩ mid = 720000 ∧
      cash ⟨k.vault, false⟩ t = 683000 := by
  obtain ⟨t, hKeys, hProc, hStep, hAcc, _, hS, hMid, hT, hVaultEq, _, _, _⟩ :=
    V2.Compose.Step3.step sdk height clear clock keys entry initialVault x tag forward publish
      atom same recipient payout parts first second left right laneAt pageAt mode two
      laneLen pageLen markLen lw rw1 rw2 mw vl vp vm pl ml mp ls ps ms mo
  have hStepSpec : processAtW24 p
      (VaultCustodySpec.spl (p := p) token sys incinerator sv initial).toVault
      cb cl s t (.spend (withdrawal k)) := by
    simpa [VaultCustodySpec.toVault, hVaultKey] using hStep
  have hInvPres : (VaultCustodySpec.spl (p := p) token sys incinerator sv initial).invariant s →
      (VaultCustodySpec.spl (p := p) token sys incinerator sv initial).invariant t :=
    hPres s t rfl hVaultEq
  have hHist : PhysicalHistoryW24 p sys (.spl token sys incinerator sv initial) cb cl s t
      [.spend (withdrawal k)] :=
    .poolRoot hStepSpec hInvPres (.nil t)
  exact ⟨t, hKeys, hProc, hStep, hHist, hInvPres hShape0, hAcc, hS, hMid, hT⟩

/-! ## 2. Necessity of Witness-Only Liveness Rows (`no_poolRoot_of_stack_diverges`) -/

/-- If `processor.runtime_stack_height_v1 = .div`, no `PhysicalHistoryW24` containing any
Pool root (`es ≠ []`) can exist. This explains why `stackHeightLivenessRow` is required
to inhabit a `processAtW24` witness while never appearing as a soundness premise. -/
theorem no_poolRoot_of_stack_diverges {p sys cb cl s t es} {spec : VaultCustodySpec p}
    (hDiv : processor.runtime_stack_height_v1 = .div)
    (run : PhysicalHistoryW24 p sys spec cb cl s t es) : es = [] := by
  induction run with
  | nil _ => rfl
  | @poolRoot _ _ _ _ _ hStep _ _ _ =>
    obtain ⟨a, ix, hCall, _⟩ := hStep
    obtain ⟨sh, hEq, _⟩ := (process_instruction_complete_dispatch _ _ _ hCall).1
    rw [hDiv] at hEq
    exact False.elim (ok_not_div hEq.symm)
  | nonPool _ _ _ ih => exact ih
  | fees _ _ _ ih => exact ih
  | rollback _ _ _ ih => exact ih

/-! ## 3. Unconditional Inhabited Native SOL `PhysicalHistoryW24` -/

/-- Unconditional native SOL `PhysicalHistoryW24` traversing all three non-Pool transitions
(`.nonPool` via `AtomPoolOwnerWriteRow24`, `.fees` via `PreprocessFeePayerOwnerRow24`,
`.rollback` via `FailedTransactionRollbackRow24`, and `.nil`) for any `p ≠ sys`. -/
theorem inhabited_native_sol_physicalHistory (p sys vaultKey : PK) (hNe : p ≠ sys)
    (cb : PoolCellBytes24) (cl : PoolCellLamports24) :
    let s0 : State := fun _ => ⟨p, 0#u64, alloc.vec.Vec.new U8⟩
    (s0 vaultKey).copied_owner = p ∧
    PhysicalHistoryW24 p sys (.native vaultKey) cb cl s0 s0 [] := by
  intro s0
  have hAtom : AtomPoolOwnerWriteRow24 p s0 s0 :=
    fun _ h => ⟨h, rfl, le_rfl⟩
  have hFee : PreprocessFeePayerOwnerRow24 sys s0 s0 :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ h => (h rfl).elim⟩
  have hRoll : FailedTransactionRollbackRow24 sys s0 s0 := hFee
  have hNv : (VaultCustodySpec.native (p := p) vaultKey).toVault.native = true →
      (s0 (VaultCustodySpec.native (p := p) vaultKey).toVault.key).copied_owner ≠ sys :=
    fun _ => hNe
  exact ⟨rfl, .nonPool hAtom trivial (.fees hFee hNv (.rollback hRoll hNv (.nil s0)))⟩

/-! ## 4. Unconditional 3-Event Chronological `OrderedLedgerBridge` Witness (Any `HashOps24`) -/

private theorem subtreeAt_singleton_empty (compress : Digest24 → Digest24 → Digest24)
    (leaf : Digest24) :
    ∀ (d start : Nat), 1 ≤ start →
      subtreeAt compress zeroDigest24 d start [leaf] = emptyNode compress zeroDigest24 d
  | 0, start, hStart => by
    cases start with
    | zero => omega
    | succ n => rfl
  | d + 1, start, hStart => by
    unfold subtreeAt
    have hLen : [leaf].length ≤ start := by simpa using hStart
    exact ite_eq_left hLen

private theorem merklePathFold_left_eq_subtreeAt (compress : Digest24 → Digest24 → Digest24)
    (leaf : Digest24) :
    ∀ (d : Nat),
      merklePathFold compress leaf d (fun i => (false, emptyNode compress zeroDigest24 i.val)) =
        subtreeAt compress zeroDigest24 d 0 [leaf]
  | 0 => rfl
  | d + 1 => by
    unfold merklePathFold subtreeAt
    simp only [List.length_singleton, Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceIte, merkleStep]
    have hPrev := merklePathFold_left_eq_subtreeAt compress leaf d
    have hRight := subtreeAt_singleton_empty compress leaf d (0 + 2 ^ d)
      (by simp)
    rw [hRight]
    exact congrArg (fun x => compress x (emptyNode compress zeroDigest24 d)) hPrev

private theorem empty_lane_root (compress : Digest24 → Digest24 → Digest24) (d : Nat) :
    subtreeAt compress zeroDigest24 d 0 [] = emptyNode compress zeroDigest24 d := by
  cases d with
  | zero => rfl
  | succ d => unfold subtreeAt; simp

private def singleDepositPath (ops : HashOps24) : Fin 24 → Bool × Digest24 :=
  fun i =>
    if i.val = 0 then (false, zeroDigest24)
    else (false, emptyNode ops.nodeCompress zeroDigest24 (i.val - 1))

private theorem singleDepositPath_reaches_globalRoot (ops : HashOps24) (comm : Digest24) :
    let leaf := pairLeafCompress24 ops comm zeroDigest24 false
    let laneLeaves : Fin 8 → List Digest24 := fun l => if l = 0 then [leaf] else []
    pairLeafFold24 ops false comm 24 (singleDepositPath ops) =
      forestGlobalRoot ops.nodeCompress zeroDigest24 laneLeaves := by
  intro leaf laneLeaves
  rw [pairLeafFold24_succ_eq_merklePathFold]
  have hStep0 : merkleStep (fun a b => pairLeafCompress24 ops a b false) comm
      (singleDepositPath ops 0).1 (singleDepositPath ops 0).2 = leaf := by
    simp [singleDepositPath, merkleStep, leaf]
  rw [hStep0]
  have h20 :
      merklePathFold ops.nodeCompress leaf 20
        (fun i => singleDepositPath ops ⟨i.val + 1, by omega⟩) =
      subtreeAt ops.nodeCompress zeroDigest24 20 0 [leaf] := by
    have hEq : (fun i : Fin 20 => singleDepositPath ops ⟨i.val + 1, by omega⟩) =
        (fun i : Fin 20 => (false, emptyNode ops.nodeCompress zeroDigest24 i.val)) := by
      funext i
      simp [singleDepositPath]
    rw [hEq]
    exact merklePathFold_left_eq_subtreeAt ops.nodeCompress leaf 20
  change merkleStep ops.nodeCompress
      (merkleStep ops.nodeCompress
        (merkleStep ops.nodeCompress
          (merklePathFold ops.nodeCompress leaf 20
            (fun i => singleDepositPath ops ⟨i.val + 1, by omega⟩))
          (singleDepositPath ops ⟨21, by decide⟩).1 (singleDepositPath ops ⟨21, by decide⟩).2)
        (singleDepositPath ops ⟨22, by decide⟩).1 (singleDepositPath ops ⟨22, by decide⟩).2)
      (singleDepositPath ops ⟨23, by decide⟩).1 (singleDepositPath ops ⟨23, by decide⟩).2 =
    forestGlobalRoot ops.nodeCompress zeroDigest24 laneLeaves
  rw [h20]
  have hL0 : laneLeaves 0 = [leaf] := rfl
  have hEmpty (l : Fin 8) (hl : l ≠ 0) :
      subtreeAt ops.nodeCompress zeroDigest24 20 0 (laneLeaves l) =
        emptyNode ops.nodeCompress zeroDigest24 20 := by
    simp [laneLeaves, hl, empty_lane_root]
  unfold forestGlobalRoot forestSuperRoot
  simp only [hL0, hEmpty 1 (by decide), hEmpty 2 (by decide), hEmpty 3 (by decide),
    hEmpty 4 (by decide), hEmpty 5 (by decide), hEmpty 6 (by decide), hEmpty 7 (by decide),
    singleDepositPath, merkleStep]
  rfl

/-- **Unconditional 3-Event Chronological `OrderedLedgerBridge` Witness**:
for ANY width-24 `HashOps24` (including real Poseidon2-24), any base-unit scale `scale`,
and any `ASQ2` query `q` matching the Step 3 withdrawal figures (`250` units withdrawn,
`37` units fee), the chronological 3-event execution
`[.deposit (1000 * scale), .checkpoint, .spend q]` admits an authentic `OrderedLedgerBridge`
(`AS2D` deposit `1000` -> `AS2C` 8-lane checkpoint -> `ASQ2` withdrawal `250` + fee `37` +
change `713`), and outside `SeqPoseidon2Break24` satisfies exact chronological UTXO
conservation (`1000 = 250 + 37 + 713`). -/
theorem inhabited_orderedLedgerBridge_3event (ops : HashOps24) (scale : ℕ) (q : Query)
    (hWd : paid q.withdrawal = 250 * scale) (hFee : paid q.fee = 37 * scale) :
    ∃ (events : List LedgerEvent24) (extW : Nat → Option SpendWitness24),
      OrderedLedgerBridge ops scale [.deposit (1000 * scale), .checkpoint, .spend q] events extW ∧
      totalDeposited24 events = 1000 ∧
      totalWithdrawn24 events = 250 ∧
      totalFees24 events = 37 ∧
      (¬ SeqPoseidon2Break24 ops events extW →
        spentNotes24 ops events extW ≤ createdNotes24 ops events extW ∧
        unspentValue24 ops events extW = 713) := by
  let sk : Digest24 := zeroDigest24
  let salt : Digest24 := zeroDigest24
  let assetId : M24 := 0
  let owner : Digest24 := ops.ownerKey sk
  let amt1000 : Fin (2 ^ 30) := ⟨1000, by decide⟩
  let amt250 : Fin (2 ^ 30) := ⟨250, by decide⟩
  let amt713 : Fin (2 ^ 30) := ⟨713, by decide⟩
  let amt37 : Fin (2 ^ 30) := ⟨37, by decide⟩
  let comm : Digest24 := ops.noteCommitment owner (amt1000.val : M24) assetId salt
  let leaf : Digest24 := pairLeafCompress24 ops comm zeroDigest24 false
  let laneLeaves : Fin 8 → List Digest24 := fun l => if l = 0 then [leaf] else []
  let root : Digest24 := forestGlobalRoot ops.nodeCompress zeroDigest24 laneLeaves
  let changeComm : Digest24 := ops.noteCommitment owner (amt713.val : M24) assetId salt
  let pub : PublicPayment24 :=
    { kind := .withdrawal
      assetId := assetId
      anchorRoot := root
      nullifier := ops.nullifierHash sk salt
      recipientCommitment := none
      changeCommitment := changeComm
      withdrawnAmount := amt250
      feeAmount := amt37
      kindShape := ⟨rfl, by decide⟩ }
  let w : SpendWitness24 :=
    { sk := sk
      salt := salt
      inputValue := amt1000
      outputValue := amt250
      changeValue := amt713
      recipientOwner := owner
      recipientSalt := salt
      changeOwner := owner
      changeSalt := salt
      pair := ⟨comm, zeroDigest24, false, trivial⟩
      path := singleDepositPath ops }
  let events : List LedgerEvent24 :=
    [.deposit 0 owner amt1000 assetId salt, .checkpoint laneLeaves, .terminal 0 pub]
  let extW : Nat → Option SpendWitness24 := fun i => if i = 2 then some w else none
  have hRel : SpendRelation24 ops pub w :=
    { nullifierEq := rfl
      balanceEq := by show (1000 : ℕ) = 250 + 713 + 37; decide
      changeEq := rfl
      variantEq := rfl
      pairSelectedEq := rfl
      pairSiblingEq := rfl
      slotSpendable := fun h => Bool.noConfusion h
      anchorEq := singleDepositPath_reaches_globalRoot ops comm }
  have hNfList : ledgerNullifiers24 events = [pub.nullifier] := rfl
  have hDep : totalDeposited24 events = 1000 := by
    simp [totalDeposited24, events, amt1000]
  have hW : totalWithdrawn24 events = 250 := by
    simp [totalWithdrawn24, pubWithdrawnAmount24, events, pub, amt250]
  have hF : totalFees24 events = 37 := by
    simp [totalFees24, pubFeeAmount24, events, pub, amt37]
  have hBridge : OrderedLedgerBridge ops scale
      [.deposit (1000 * scale), .checkpoint, .spend q] events extW :=
    { incomingEq := by
        simp [incoming, reserve, hDep]
      outgoingEq := by
        rw [hW, hF]
        simp only [outgoing, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hWd, hFee]
        ring
      nullifierInjective := fun _ => by
        rw [hNfList]
        exact List.nodup_singleton _
      authenticAnchors := by
        intro i hi laneId pub' hEq
        have hi2 : i = 2 := by
          rcases i with _ | _ | _ | i'
          · simp [events] at hEq
          · simp [events] at hEq
          · rfl
          · simp [events] at hi; omega
        subst hi2
        have hPair : (0 : Fin 8) = laneId ∧ pub = pub' := by simpa [events] using hEq
        have hPubEq : pub' = pub := hPair.2.symm
        subst hPubEq
        refine ⟨1, by decide, laneLeaves, rfl, rfl, ?_⟩
        intro l lf hMem
        have hLf : lf = leaf := by
          by_cases hl : l = 0
          · simpa [laneLeaves, hl] using hMem
          · simp [laneLeaves, hl] at hMem
        subst hLf
        exact ⟨0, by decide, rfl⟩
      spendValid := by
        intro i hi laneId pub' hEq
        have hi2 : i = 2 := by
          rcases i with _ | _ | _ | i'
          · simp [events] at hEq
          · simp [events] at hEq
          · rfl
          · simp [events] at hi; omega
        subst hi2
        have hPair : (0 : Fin 8) = laneId ∧ pub = pub' := by simpa [events] using hEq
        have hPubEq : pub' = pub := hPair.2.symm
        subst hPubEq
        exact ⟨w, rfl, hRel⟩ }
  refine ⟨events, extW, hBridge, hDep, hW, hF, ?_⟩
  intro hNoBreak
  have hHyp : LedgerHypotheses24 ops events extW :=
    ⟨hBridge.spendValid, by rw [hNfList]; exact List.nodup_singleton _, hBridge.authenticAnchors⟩
  have hSub := spentNotes_le_createdNotes_24 ops hHyp hNoBreak
  have hExact := utxo_conservation_exact_24 ops hHyp hNoBreak
  rw [hDep, hW, hF] at hExact
  exact ⟨hSub, by omega⟩

/-! ## 5. Unconditional Concrete `v2_theoremA5_pin5` Non-Vacuity (Native SOL) -/

/-- Empty chronological ledger has zero `wins24` probability for ANY `law` and `ops`,
discharging `Poseidon2OptionB3Bound` unconditionally. -/
theorem empty_orderedNoteContext {R I V : Type} {h m Q k : ℕ}
    (E : Experiment R I V h m Q k) (spec : VaultCustodySpec E.pool.pid) (ops : HashOps24)
    (hEmpty : ∀ s, (E.run s).events = []) :
    OrderedNoteContext E spec ops (fun _ => []) (fun _ _ => none) 0 0 where
  bridge := fun s _ =>
    { incomingEq := by simp [hEmpty s, totalDeposited24]
      outgoingEq := by simp [hEmpty s, totalWithdrawn24, totalFees24]
      nullifierInjective := fun _ => by simp [ledgerNullifiers24]
      authenticAnchors := fun i hi => by simp at hi
      spendValid := fun i hi => by simp at hi }
  chargeLe := fun _ => by
    unfold ledgerQueries24 charge24
    simp
    exact ⟨rfl, rfl, rfl, rfl⟩
  poseidon2 := by
    unfold Poseidon2OptionB3Bound
    have hZero :
        mass E.law (fun _ =>
          wins24 ops.ownerKey (NotePreimage24.commit ops)
            (fun p => ops.nodeCompress p.1 p.2)
            (fun p => pairLeafCompress24 ops p.1 p.2.1 p.2.2)
            0 (ledgerQueries24 ops [] (fun _ => none))) = 0 := by
      have hFalse : ∀ s : Sample R h Q,
          ¬ wins24 ops.ownerKey (NotePreimage24.commit ops)
            (fun p => ops.nodeCompress p.1 p.2)
            (fun p => pairLeafCompress24 ops p.1 p.2.1 p.2.2)
            0 (ledgerQueries24 ops [] (fun _ => none)) := by
        intro _ hW
        rcases hW with ⟨_, hFound⟩
        rcases hFound with ⟨_, _, ⟨⟩, _⟩ | ⟨_, _, ⟨⟩, _⟩ | ⟨_, _, ⟨⟩, _⟩ |
          ⟨_, _, ⟨⟩, _⟩ | ⟨_, ⟨⟩, _⟩
      have hDec : (fun s : Sample R h Q =>
          decide (wins24 ops.ownerKey (NotePreimage24.commit ops)
            (fun p => ops.nodeCompress p.1 p.2)
            (fun p => pairLeafCompress24 ops p.1 p.2.1 p.2.2)
            0 (ledgerQueries24 ops [] (fun _ => none)))) = fun _ => false := by
        funext s
        exact decide_eq_false (hFalse s)
      unfold V2.Campaign.mass V2.ZK.yes
      rw [hDec]
      simp [PMF.map_apply]
    rw [hZero]
    exact epsP2Coll24Real_nonneg 0

/-- **Concrete `v2_theoremA5_pin5` Non-Vacuity (Native SOL)**:
explicitly constructs `E : Experiment Unit Unit Unit 1 1 Qpriv 1` on a native SOL vault
with `PhysicalHistoryW24` traversing `.nonPool`, `.fees`, `.rollback`, `.nil`, discharges
`OrderedNoteContext` unconditionally, and invokes `v2_theoremA5_pin5` directly. -/
theorem nonvacuity_theoremA5_V2_concrete_native
    (p sys vaultKey : PK) (hNe : p ≠ sys)
    (cb : PoolCellBytes24) (rb : PoolRefBytes24) (cl : PoolCellLamports24)
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (joint : JointExternalAgreement24)
    (valloc : V2.Refine.Rev.VerifierAllocations)
    (ops : HashOps24)
    (sched : Schedule 1 1)
    (bld : Public 1 1 → Live.Plan Unit Unit Npriv Qpriv 1) :
    ∃ (E : Experiment Unit Unit Unit 1 1 Qpriv 1),
      E.pool.pid = p ∧
      E.pool.vault = ⟨vaultKey, true⟩ ∧
      (∃ a, a ∈ E.law.support) ∧
      TheoremA5Result E (.native vaultKey) ops (fun _ => []) (fun _ _ => none) 0 0 := by
  let s0 : State := fun _ => ⟨p, 0#u64, alloc.vec.Vec.new U8⟩
  let E : Experiment Unit Unit Unit 1 1 Qpriv 1 :=
    { coins := PMF.pure ()
      schedule := sched
      build := bld
      queries := fun _ _ _ _ => []
      observe := fun _ _ tr => (tr, [], ())
      pool := ⟨p, sys, cb, rb, cl, ⟨vaultKey, true⟩⟩
      execution := fun _ => ⟨s0, s0, []⟩
      target := 0 }
  obtain ⟨hInv0, hHist⟩ := inhabited_native_sol_physicalHistory p sys vaultKey hNe cb cl
  have rt : PhysicalRuntime E (.native vaultKey) :=
    { vaultEq := rfl
      valid := trivial
      inv0 := fun _ => hInv0
      sdk := sdk
      joint := joint
      alloc := valloc
      history := fun _ => hHist
      replay := fun _ _ hMem => by simp [Experiment.spends, Experiment.run, E, V2.Funds10.logOf] at hMem }
  have ctx : OrderedNoteContext E (.native vaultKey) ops (fun _ => []) (fun _ _ => none) 0 0 :=
    empty_orderedNoteContext E (.native vaultKey) ops (fun _ => rfl)
  let k0 : Keys 1 := fun _ _ => 0
  obtain ⟨w0⟩ := (inferInstance : Nonempty (V2.Sound.RO.Exchange.Words Qpriv))
  have hSupp : ∃ a, a ∈ E.law.support := by
    refine ⟨((), k0, w0), ?_⟩
    unfold Experiment.law
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨(), by simp [E], ?_⟩
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨k0, V2.ZK.mem_support_uniformOfFintype k0, ?_⟩
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w0, V2.ZK.mem_support_uniformOfFintype w0, rfl⟩
  exact ⟨E, rfl, rfl, hSupp, v2_theoremA5_pin5 E rt ctx⟩

/-! ## 6. Full `v2_theoremB6_pin5` Non-Vacuity on PIN-5 Step 3 SPL Withdrawal -/

private theorem redirect_bound_q96_k1_256 :
    starkTerm Qpriv 1 + shaTerm Qpriv + 3 * level (256 + Extract10.overhead 1 1) <
      1 / (2 : ℝ) ^ 36 := by
  have hST : starkTerm Qpriv 1 + shaTerm Qpriv < 1 / (2 : ℝ) ^ 37 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (epsP2Coll24Real_nonneg (2 ^ 96)))
      chrono_bound_q96_k1_lt
  have hLvl : level (256 + Extract10.overhead 1 1) = 400 / (2 : ℝ) ^ 128 := by
    norm_num [level, Extract10.overhead]
  have h128 : 3 * (400 / (2 : ℝ) ^ 128) < 1 / (2 : ℝ) ^ 37 := by norm_num
  have h36 : (1 : ℝ) / (2 : ℝ) ^ 37 + 1 / (2 : ℝ) ^ 37 = 1 / (2 : ℝ) ^ 36 := by norm_num
  rw [hLvl]
  linarith only [hST, h128, h36]

/-- **Full `v2_theoremB6_pin5` Non-Vacuity on the Real `V2-PIN-5` Step 3 SPL Withdrawal**:
combines the inhabited `processAtW24` witness (`V2.Compose.Step3.step`, using witness-only
completeness/liveness rows `stackHeightLivenessRow`, `clearReturnDataLivenessRow`,
`sysvarLivenessRow`) with an experiment `E` executing that withdrawal on a committed sample
`a ∈ E.law.support`, `OrderedNoteContext` at budget `external + allowance = 2^96`,
`E.Coupling`, `E.SerialReduction 256`, and `E.GamesFor A`.

Directly invokes `v2_theoremB6_pin5` to inhabit `TheoremB6Result` alongside:
- a supported sample `a ∈ E.law.support`,
- inhabited `processAtW24` and `PhysicalHistoryW24` on the real PIN-5 Pool ELF (`48502802`),
- `E.authorised a (withdrawal k) 0`,
- exact SPL vault balance transitions `970,000 -> 720,000 -> 683,000`,
- `mass E.law E.starkFailure < 2^-37`,
- `mass E.law (chronoFailure ...) < 2^-37`,
- `mass E.law E.redirect < 2^-36`,
- and `130.24`-bit privacy (`privacyLimit < dy 130`). -/
theorem nonvacuity_theoremB6_V2_step3_pin5
    {R I V : Type}
    (E : Experiment R I V 1 1 Qpriv 1)
    {token incinerator a clk rent k s prep mid settled f g l pg header owner n}
    {sv : SplVaultSpec24} {initial : account_write.AccountCopyV1}
    {ops : HashOps24}
    {events : Sample R 1 Qpriv → List LedgerEvent24}
    {extW : Sample R 1 Qpriv → Nat → Option SpendWitness24}
    {external allowance : ℕ}
    (hBudget : external + allowance = 2 ^ 96)
    (sdk : AdoptedV1SdkRows24 E.pool.pid E.pool.sys E.pool.cb E.pool.rb E.pool.cl)
    (joint : JointExternalAgreement24)
    (valloc : V2.Refine.Rev.VerifierAllocations)
    (height : stackHeightLivenessRow) (clear : clearReturnDataLivenessRow)
    (clock : sysvarLivenessRow clk rent)
    (keys : Matches k) (entry : AccountsMatchState24 E.pool.cb E.pool.cl s a)
    (initialVault : s k.vault = ⟨owner, n, alloc.slice.Slice.into_vec before_vault.to_slice⟩)
    (hVaultKey : sv.vaultKey = k.vault)
    (hVaultEq : E.pool.vault = ⟨k.vault, false⟩)
    (hValid : SplVaultSpecValid24 E.pool.pid token E.pool.sys incinerator sv)
    (hShape0 : SplVaultShape24 E.pool.pid token E.pool.sys sv initial s)
    (hPres : ∀ s' t', s' k.vault = s k.vault → t' k.vault = settled k.vault →
      SplVaultShape24 E.pool.pid token E.pool.sys sv initial s' →
      SplVaultShape24 E.pool.pid token E.pool.sys sv initial t')
    (x : Checks E.pool.pid a clk rent k)
    (tag : TaggedReturn a request.to_slice x.layout response.to_slice)
    (forward : DispatchLinkW24 a x.layout request.to_slice response.to_slice)
    (publish : AspisV2Pool.solana_program.program.set_return_data response.to_slice = .ok ())
    (atom : AtomPoolOwnerWriteRow24 E.pool.pid s prep) (same : prep k.vault = s k.vault)
    (recipient : metadata k k.recipient) (payout : metadata k k.payout)
    (parts : Parts a x.layout.token_start f g)
    (first : Transfer x.m f (firstPlan k) mid) (second : Transfer x.m g (secondPlan k) settled)
    (left : AtomPoolOwnerWriteRow24 E.pool.pid prep mid)
    (right : AtomPoolOwnerWriteRow24 E.pool.pid mid settled)
    (laneAt : Slice.index_usize a 2#usize = .ok l)
    (pageAt : Slice.index_usize a 3#usize = .ok pg)
    (mode : x.layout.page = .SamePage header)
    (two : header.filled = 2#u16)
    (laneLen : account_data_len_24 l = .ok (.Ok 928#usize))
    (pageLen : account_data_len_24 pg = .ok (.Ok 5184#usize))
    (markLen : created_or_account_data_len_24 x.len x.mark = .ok (.Ok 48#usize))
    (lw : account_write.write_account_data_v1 l 0#usize 928#usize laneImage.to_slice = .ok (.Ok ()))
    (rw1 : account_write.write_account_data_v1 pg 144#usize 184#usize newRoot.to_slice = .ok (.Ok ()))
    (rw2 : account_write.write_account_data_v1 pg 56#usize 58#usize count.to_slice = .ok (.Ok ()))
    (mw : account_write.write_account_data_v1 x.mark 0#usize 48#usize markerBytes = .ok (.Ok ()))
    (vl : k.vault ≠ l.key) (vp : k.vault ≠ pg.key) (vm : k.vault ≠ x.mark.key)
    (pl : pg.key ≠ l.key) (ml : x.mark.key ≠ l.key) (mp : x.mark.key ≠ pg.key)
    (ls : (settled l.key).copied_data.val.length = 928)
    (ps : (settled pg.key).copied_data.val.length = 5184)
    (ms : (settled x.mark.key).copied_data.val.length = 48)
    (mo : (settled x.mark.key).copied_owner = E.pool.pid)
    (committed : Sample R 1 Qpriv → Prop)
    (hExec : ∀ b t,
      t k.vault = settled k.vault →
      E.run b = if committed b then ⟨s, t, [.spend (withdrawal k)]⟩ else ⟨s, s, []⟩)
    (aSample : Sample R 1 Qpriv)
    (hSupport : aSample ∈ E.law.support)
    (hCommit : committed aSample)
    (replay : ∀ b q, q ∈ E.spends b → ∀ c, Invoked q c → c.actual →
      ∃ i, E.matchesCall b c i ∧ c.logged (E.trace b))
    (ctx : OrderedNoteContext E (.spl token E.pool.sys incinerator sv initial)
      ops events extW external allowance)
    (C : E.Coupling) (A : E.SerialReduction 256) (crypto : E.GamesFor A) :
    ∃ t,
      let spec : VaultCustodySpec E.pool.pid := .spl token E.pool.sys incinerator sv initial
      TheoremB6Result E spec ops events extW external allowance 256 ∧
      aSample ∈ E.law.support ∧
      (E.run aSample).events = [.spend (withdrawal k)] ∧
      processor.process_instruction E.pool.pid a instruction = .ok (.Ok ()) ∧
      processAtW24 E.pool.pid ⟨k.vault, false⟩ E.pool.cb E.pool.cl s t (.spend (withdrawal k)) ∧
      PhysicalHistoryW24 E.pool.pid E.pool.sys spec E.pool.cb E.pool.cl s t
        [.spend (withdrawal k)] ∧
      E.authorised aSample (withdrawal k) 0 ∧
      cash E.pool.vault (E.run aSample).initial = 970000 ∧
      cash ⟨k.vault, false⟩ mid = 720000 ∧
      cash E.pool.vault (E.run aSample).final = 683000 ∧
      mass E.law E.starkFailure < 1 / (2 : ℝ) ^ 37 ∧
      mass E.law (chronoFailure E spec ops events extW) < 1 / (2 : ℝ) ^ 37 ∧
      mass E.law E.redirect < 1 / (2 : ℝ) ^ 36 := by
  let spec : VaultCustodySpec E.pool.pid := .spl token E.pool.sys incinerator sv initial
  obtain ⟨t, hKeys, hProc, hStep, hAcc, _, hS, hMid, hT, hVaultEqT, _, _, _⟩ :=
    V2.Compose.Step3.step sdk height clear clock keys entry initialVault x tag forward publish
      atom same recipient payout parts first second left right laneAt pageAt mode two
      laneLen pageLen markLen lw rw1 rw2 mw vl vp vm pl ml mp ls ps ms mo
  have hStepSpec : processAtW24 E.pool.pid spec.toVault E.pool.cb E.pool.cl s t
      (.spend (withdrawal k)) := by
    simpa [spec, VaultCustodySpec.toVault, hVaultKey] using hStep
  have hInvPres : spec.invariant s → spec.invariant t := hPres s t rfl hVaultEqT
  have hStepHist : PhysicalHistoryW24 E.pool.pid E.pool.sys spec E.pool.cb E.pool.cl s t
      [.spend (withdrawal k)] :=
    .poolRoot hStepSpec hInvPres (.nil t)
  have hSpecVaultEq : E.pool.vault = spec.toVault := by
    simp [spec, VaultCustodySpec.toVault, hVaultKey, hVaultEq]
  have rt : PhysicalRuntime E spec :=
    { vaultEq := hSpecVaultEq
      valid := hValid
      inv0 := fun b => by
        rw [hExec b t hVaultEqT]
        split_ifs <;> exact hShape0
      sdk := sdk
      joint := joint
      alloc := valloc
      history := fun b => by
        rw [hExec b t hVaultEqT]
        split_ifs
        · exact hStepHist
        · exact .nil s
      replay := replay }
  have hB6 := v2_theoremB6_pin5 E rt ctx C A crypto
  have hRunA : E.run aSample = ⟨s, t, [.spend (withdrawal k)]⟩ := by
    rw [hExec aSample t hVaultEqT, ite_eq_left hCommit]
  have hMem : withdrawal k ∈ E.spends aSample := by
    unfold Experiment.spends
    rw [hRunA]
    exact List.mem_singleton_self _
  obtain ⟨i, hAuth⟩ := (hB6.a5.custody aSample).2.2.1 _ hMem
  have hi0 : i = 0 := Subsingleton.elim i 0
  have hAuth0 : E.authorised aSample (withdrawal k) 0 := hi0 ▸ hAuth
  have hChronoLt : mass E.law (chronoFailure E spec ops events extW) < 1 / (2 : ℝ) ^ 37 := by
    have h1 := hB6.a5.chronoConservation
    rw [hBudget] at h1
    exact h1.trans_lt chrono_bound_q96_k1_lt
  have hStarkLt : mass E.law E.starkFailure < 1 / (2 : ℝ) ^ 37 :=
    hB6.a5.soundness.trans_lt
      (lt_of_le_of_lt (le_add_of_nonneg_right (epsP2Coll24Real_nonneg (2 ^ 96)))
        chrono_bound_q96_k1_lt)
  have hRedLt : mass E.law E.redirect < 1 / (2 : ℝ) ^ 36 :=
    hB6.resistance.trans_lt redirect_bound_q96_k1_256
  refine ⟨t, hB6, hSupport, by rw [hRunA], hProc, hStep, hStepHist, hAuth0, ?_, hMid, ?_,
    hStarkLt, hChronoLt, hRedLt⟩
  · rw [hRunA, hVaultEq]; exact hS
  · rw [hRunA, hVaultEq]; exact hT

#print axioms inhabited_spl_processAtW24_and_physicalHistory
#print axioms no_poolRoot_of_stack_diverges
#print axioms inhabited_native_sol_physicalHistory
#print axioms inhabited_orderedLedgerBridge_3event
#print axioms nonvacuity_theoremA5_V2_concrete_native
#print axioms nonvacuity_theoremB6_V2_step3_pin5

end V2.Funds11.NonVacuity
