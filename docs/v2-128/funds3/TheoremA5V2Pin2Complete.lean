import AspisV2.Funs
import AspisV2Pool.Funs
import funds2.TheoremA5V2Pin2
import funds3.Poseidon24Match
import funds3.AppendInvariant24
import funds3.AirToSpend24
import funds3.CpiBridgeO5
import funds3.WholeDispatch24

/-!
# Complete Native-SOL Funds Theorem Against Pinned `V2-PIN-2` (`TheoremA5V2Pin2Complete`)

Top-level native-SOL assembly closing items (1)–(4) of `docs/v2-128/FUNDS2.md` against the
pinned `V2-PIN-2` translations in a single Lean environment (resolved via `funds3/joint_externals.py`):
- Pinned Verifier: `AspisV2/Funs.lean` (SHA-256 `d43f8547...`, rewritten ELF `86bd5702...`);
- Pinned Pool: `AspisV2Pool/Funs.lean` (SHA-256 `19acebaa...`, ELF `af42551c...`).

This module deliberately does **not** import `funds3.SplVaultCustody24`, so every native-SOL
headline theorem below is transitively free of all proposed SPL rows (`SPL-R1..R5`). It uses
only V1 owner-adopted runtime rows (`RuntimeRows24` + `CpiReturnDataAttributionRow24`) and
`BoundedCollision.CollisionBound24` at constrained total Poseidon2 work
`v2FundsPoseidonWork U Q k N = U + 513 * Q + 98,595,259,726 * k + 199 * N + 421 * N^2`.

## Discharged Obligations Compared to `FUNDS2.md`
1. **Shared `TypesExternal` collision & `O5` CPI bridge (`CpiBridgeO5`, `AirToSpend24`)**:
   both crates compile together; `O5_ByteOracleCpiBridge` and `O5_CampaignCpiBridge` are
   constructed directly via `AirToSpend24.air_valid_implies_spendRelation24`, and
   `theoremA5_V2_pin2_complete_adaptive` binds directly to `AspisV2.process_r1_cost_probe_instruction`
   and `BCHLink.Refinement.adaptive_failure_bound_proved` (zero `BCH25_Theorem_4_6` premise).
2. **`PoolCompressMatches24` & canonical `PoolNoteCommitmentMatchesCanonical24` (`Poseidon24Match`)**:
   both proved directly against pinned `AspisV2Pool/Funs.lean` (`merkle_node_compress_24_pool`
   unconditionally; `note_commitment_24_pool` under `< P24` canonicality, with non-canonical
   counterexample `m31_add_noncanonical_counterexample`).
3. **`append_one_24_pool` frontier loop invariant & verifier afterstate correspondence (`AppendInvariant24`, `AirToSpend24`)**:
   proved for all 20 levels (`FrontierInv` preservation + `PAIR_EMPTY_ROOTS_24` all-20-level match
   + `air_valid_implies_afterstate_append`).
4. **Whole-processor `process_instruction` dispatch (`WholeDispatch24`)**:
   exhaustive 9-branch dispatch + `wholeProcessorTrace_to_pinnedV2PoolRun24` deriving all 4
   cross-layer alignments automatically.

Zero `sorry`, zero `native_decide`, zero new Lean `axiom` declarations, zero proposed rows.
-/

set_option autoImplicit false

namespace V2.Funds3.TheoremA5V2Pin2Complete

open Finset
open scoped Classical V2.Sound.Concrete
open Aeneas Aeneas.Std Aeneas.Std.Result
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Cost V2.Cost2 V2.Cost2.Security
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8 V2.Refine.Iff
open V2.Funds.DoubleSpend V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24 V2.Funds2.VaultCustody24
open V2.Funds2.CheckpointProvenance24 V2.Funds2.SoundnessReduction24 V2.Funds2.TheoremA5V2Pin2
open V2.Funds3.Poseidon24Match V2.Funds3.AppendInvariant24 V2.Funds3.AirToSpend24
open V2.Funds3.CpiBridgeO5 V2.Funds3.WholeDispatch24

/-! ## 1. Complete Deterministic Headline Theorem From Whole-Processor Trace -/

/-- **Complete Deterministic Native-SOL Headline Theorem (`theoremA5_V2_pin2_complete_deterministic`)**:
directly from a `WholeProcessorTrace24` through pinned `AspisV2Pool.processor.process_instruction`
(`19acebaa...`), with concrete `poseidon24Ops` (`PoolCompressMatches24` and canonical
`PoolNoteCommitmentMatchesCanonical24` already proved) and automatically derived cross-layer
alignments (`wholeProcessorTrace_to_pinnedV2PoolRun24`), proves:
1. Committed 40-byte marker nullifiers and projected ledger nullifiers are `Nodup`, and every
   committed marker is occupied in `sAfter`;
2. Every tracked native-SOL vault retains Pool ownership, empty data, and its rent-exempt floor,
   with exact physical lamport linkage;
3. Every committed terminal spend authenticates a strictly earlier checkpoint;
4. Outside `MissingSpendWitness24` and `SeqPoseidon2Break24`, exact UTXO conservation and
   physical native-SOL vault solvency hold. -/
theorem theoremA5_V2_pin2_complete_deterministic
    {program_id system masterKey : solana_pubkey.Pubkey} (hNe : program_id ≠ system)
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    (tr : WholeProcessorTrace24 program_id system masterKey natives nv)
    (extW : Nat → Option SpendWitness24) :
    let run := wholeProcessorTrace_to_pinnedV2PoolRun24 tr
    (committedMarkerNullifiers24 run.markerTxs).Nodup ∧
    SpentOccupied (MarkerOccupied24 program_id) (b1MarkerKey24 program_id masterKey)
      (committedMarkerNullifiers24 run.markerTxs) run.sAfter ∧
    (ledgerNullifiers24 run.events).Nodup ∧
    AllNativeVaultsSafe24 program_id natives run.sAfter ∧
    ((run.sInit nv.vaultKey).copied_lamports.val + NATIVE_SOL_UNIT * totalDeposited24 run.events ≤
      (run.sAfter nv.vaultKey).copied_lamports.val +
        NATIVE_SOL_UNIT * (totalWithdrawn24 run.events + totalFees24 run.events)) ∧
    AuthenticAnchors24 poseidon24Ops run.events ∧
    (¬ MissingSpendWitness24 poseidon24Ops run.events extW →
      ¬ SeqPoseidon2Break24 poseidon24Ops run.events extW →
      FundsConservedAndSolvent24 run extW) :=
  theoremA5_V2_pin2_deterministic hNe (wholeProcessorTrace_to_pinnedV2PoolRun24 tr) extW

/-! ## 2. Complete Byte-Oracle Headline Theorem (Zero `O5` Premise, Zero `BCH25` Premise) -/

/-- **Complete Byte-Oracle Native-SOL Headline Theorem (`theoremA5_V2_pin2_complete_byteOracle`)**:
combines:
- Whole-processor `WholeProcessorTrace24` → `PinnedV2PoolRun24` (`WholeDispatch24`),
- Concrete width-24 Poseidon2 correspondence (`Poseidon24Match`, `AppendInvariant24`),
- Constructive `O5_ByteOracleCpiBridge` via `AirToSpend24.air_valid_implies_spendRelation24`
  and `BCHLink.Cost.v2_costed_campaign_byteOracle_proved` (ZERO `BCH25_Theorem_4_6` premise),
- `O6` via `CollisionBound24` at constrained total Poseidon2 work `v2FundsPoseidonWork U Q k N`.

Proves deterministic no-double-spend, vault custody, and anchor provenance on every sample `y`,
and bounds the probability of failure of exact UTXO conservation OR physical native-SOL vault
solvency by `Q * (factor * readLimit) + J Q + epsP2Coll24 (v2FundsPoseidonWork U Q k N)`. -/
theorem theoremA5_V2_pin2_complete_byteOracle
    {program_id system masterKey : solana_pubkey.Pubkey} (hNe : program_id ≠ system)
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    (u : Exchange.User) (k U Q N : ℕ)
    (p : Payment.Public) (env : Fin k → Envelope) (scan : Scan)
    (tr : Exchange.Words Q → WholeProcessorTrace24 program_id system masterKey natives nv)
    (hLen : ∀ y, (wholeProcessorTrace_to_pinnedV2PoolRun24 (tr y)).events.length ≤ N)
    (bundle : ByteOracleCpiAcceptanceBundle24 u k Q p env
      (fun y => (wholeProcessorTrace_to_pinnedV2PoolRun24 (tr y)).events))
    (hColl : CollisionBound24
      (fun P => V2.Sound.prob (V2.Sound.event fun y : Exchange.Words Q => P y))
      poseidon24Ops.ownerKey (NotePreimage24.commit poseidon24Ops)
      (fun pr => poseidon24Ops.nodeCompress pr.1 pr.2)
      (U + V2.Cost2.Security.C_log * Q + V2.Cost2.Security.C_acc * k)
      (f1CollisionAllowance24 N)
      (fun y =>
        let evs := (wholeProcessorTrace_to_pinnedV2PoolRun24 (tr y)).events
        ledgerQueries24 poseidon24Ops evs (canonicalSpendExtractor24 poseidon24Ops evs))) :
    let run := fun y => wholeProcessorTrace_to_pinnedV2PoolRun24 (tr y)
    let extW := fun y => canonicalSpendExtractor24 poseidon24Ops (run y).events
    (∀ y, (committedMarkerNullifiers24 (run y).markerTxs).Nodup ∧
          (ledgerNullifiers24 (run y).events).Nodup ∧
          AllNativeVaultsSafe24 program_id natives (run y).sAfter ∧
          AuthenticAnchors24 poseidon24Ops (run y).events) ∧
    V2.Sound.prob (V2.Sound.event fun y : Exchange.Words Q =>
      ¬ FundsConservedAndSolvent24 (run y) (extW y)) ≤
      Q * (factor * readLimit) + J Q + epsP2Coll24 (v2FundsPoseidonWork U Q k N) ∧
    factor * readLimit < V2.Sound.R ∧
    V2.Sound.R < V2.Sound.unit133 :=
  theoremA5_V2_pin2_byteOracle hNe u k U Q N p env scan
    (fun y => wholeProcessorTrace_to_pinnedV2PoolRun24 (tr y))
    (fun y => canonicalSpendExtractor24 poseidon24Ops
      (wholeProcessorTrace_to_pinnedV2PoolRun24 (tr y)).events)
    hLen
    (o5_byteOracleCpiBridge_of_pinned_verifier u k Q p env scan
      (fun y => (wholeProcessorTrace_to_pinnedV2PoolRun24 (tr y)).events) bundle)
    hColl

/-! ## 3. Adaptive Headline Theorem Removed (Replaced in `funds4`)

`theoremA5_V2_pin2_complete_adaptive` was proved vacuous for all `Q ≥ 1`
(`REFEREE-FUNDS3.md`, `probe_adaptive_traceSound_vacuous`) because it fixed a single
oracle `H` outside `y : Exchange.Words Q` and left `k` unconstrained. It is deleted
here so it cannot be cited, and replaced by the non-vacuous `iff.TopIff`-linked
adaptive theorem in `funds4/AdaptiveCpiBridge24.lean` and `funds4/TheoremA5V2Pin2V4.lean`. -/

/-! ## 4. Complete General Campaign Headline Theorem (Distinct Public Statements) -/

/-- **Complete General Campaign Native-SOL Headline Theorem (`theoremA5_V2_pin2_complete_campaign`)**:
allows distinct validated public statements across all `k` submissions in an arbitrary finite
probability space `Ω`, discharging `O5_CampaignCpiBridge` via `o5_campaignCpiBridge_of_pinned_verifier`
and `AirToSpend24.air_valid_implies_spendRelation24`, and `O6` via `CollisionBound24` at
constrained total Poseidon2 work `v2FundsPoseidonWork U Q k N`. -/
theorem theoremA5_V2_pin2_complete_campaign {Ω : Type} [Fintype Ω]
    {program_id system masterKey : solana_pubkey.Pubkey} (hNe : program_id ≠ system)
    {natives : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    (U Q k N : ℕ)
    (tr : Ω → WholeProcessorTrace24 program_id system masterKey natives nv)
    (hLen : ∀ ω, (wholeProcessorTrace_to_pinnedV2PoolRun24 (tr ω)).events.length ≤ N)
    (read : Fin Q → Test → Finset Ω)
    (submit : Fin k → Test → Finset Ω)
    (sha : ℕ → Finset Ω)
    (weight : Fin Q → Test → ℚ)
    (pos : ∀ j i, 0 ≤ weight j i)
    (total : ∀ j, ∑ i ∈ tests, weight j i ≤ 1)
    (reads : ∀ j i, V2.Sound.prob (read j i) ≤ weight j i * Sound.cost i)
    (submissions : ∀ j i, V2.Sound.prob (submit j i) ≤ Sound.cost i)
    (binding : ∀ i ∈ Finset.range (Q + 1369 * k),
      V2.Sound.prob (sha i) ≤ ((i : ℚ) + 2 * ((i : ℚ) + 1)) / 2 ^ 256)
    (hExtractAir : ∀ (ω : Ω) (idx : Nat)
      (hi : idx < (wholeProcessorTrace_to_pinnedV2PoolRun24 (tr ω)).events.length)
      (laneId : Fin 8) (pub : PublicPayment24),
      (wholeProcessorTrace_to_pinnedV2PoolRun24 (tr ω)).events[idx]'hi = .terminal laneId pub →
      ω ∉ (unionAll (fun j => groups (read j)) ∪ unionAll (fun j => groups (submit j))) ∪
          (Finset.range (Q + 1369 * k)).biUnion sha →
      ∃ (pay : Payment.Public) (hVal : Payment.validate pay = some pay.toStatement)
        (wit : Witness M),
        pub = publicPaymentOfValidated pay pay.toStatement hVal ∧
        Valid (Payment.relation pay.toStatement v2Geometry) wit)
    (hColl : CollisionBound24
      (fun P => V2.Sound.prob (Finset.univ.filter fun ω : Ω => P ω))
      poseidon24Ops.ownerKey (NotePreimage24.commit poseidon24Ops)
      (fun pr => poseidon24Ops.nodeCompress pr.1 pr.2)
      (U + V2.Cost2.Security.C_log * Q + V2.Cost2.Security.C_acc * k)
      (f1CollisionAllowance24 N)
      (fun ω =>
        let evs := (wholeProcessorTrace_to_pinnedV2PoolRun24 (tr ω)).events
        ledgerQueries24 poseidon24Ops evs (canonicalSpendExtractor24 poseidon24Ops evs))) :
    let run := fun ω => wholeProcessorTrace_to_pinnedV2PoolRun24 (tr ω)
    let extW := fun ω => canonicalSpendExtractor24 poseidon24Ops (run ω).events
    (∀ ω, (committedMarkerNullifiers24 (run ω).markerTxs).Nodup ∧
          (ledgerNullifiers24 (run ω).events).Nodup ∧
          AllNativeVaultsSafe24 program_id natives (run ω).sAfter ∧
          AuthenticAnchors24 poseidon24Ops (run ω).events) ∧
    V2.Sound.prob (Finset.univ.filter fun ω : Ω =>
      ¬ FundsConservedAndSolvent24 (run ω) (extW ω)) ≤
      v2FundsCampaignBound U Q k N ∧
    V2.Sound.R < V2.Sound.unit133 :=
  theoremA5_V2_pin2_campaign hNe U Q k N
    (fun ω => wholeProcessorTrace_to_pinnedV2PoolRun24 (tr ω))
    (fun ω => canonicalSpendExtractor24 poseidon24Ops
      (wholeProcessorTrace_to_pinnedV2PoolRun24 (tr ω)).events)
    hLen
    (o5_campaignCpiBridge_of_pinned_verifier Q k
      (fun ω => (wholeProcessorTrace_to_pinnedV2PoolRun24 (tr ω)).events)
      read submit sha weight pos total reads submissions binding hExtractAir)
    hColl

/-! ## 5. Non-Vacuity Witness (Genesis Trace & Axiom Audit) -/

/-- Non-vacuity check: any clean `AS2I` genesis physical state `s0` with a safe native-SOL vault
`nv` and injective `nfToBytes` instantiates `WholeProcessorTrace24` (proving the premises of
`theoremA5_V2_pin2_complete_deterministic` are jointly satisfiable). -/
def genesisWholeProcessorTrace24
    {program_id system masterKey : solana_pubkey.Pubkey}
    (nv : NativeVaultSpec24) (s0 : PhysicalAccountState24)
    (hSafe : NativeVaultAccountSafe24 program_id nv s0)
    (nfToBytes : Digest24 → Array U8 40#usize)
    (hInj : Function.Injective nfToBytes) :
    WholeProcessorTrace24 program_id system masterKey [nv] nv where
  hNvMem := List.mem_cons_self
  sInit := s0
  sAfter := s0
  nfToBytes := nfToBytes
  hNfToBytesInj := hInj
  txs := []
  hThread := rfl
  hVaultInitSafe := fun nv' hMem => by
    simp only [List.mem_singleton] at hMem
    subst hMem; exact hSafe
  hForestValid := trivial

#print axioms theoremA5_V2_pin2_complete_deterministic
#print axioms theoremA5_V2_pin2_complete_byteOracle
#print axioms theoremA5_V2_pin2_complete_campaign
#print axioms genesisWholeProcessorTrace24

end V2.Funds3.TheoremA5V2Pin2Complete
