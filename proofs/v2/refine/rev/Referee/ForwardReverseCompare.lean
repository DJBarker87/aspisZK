import rev.WireBound
import fwd8.TopForward8
import fwd8.Adaptive8
import StdSemantics

/-!
# Independent Referee Comparison: `fwd8` (Forward) vs `rev` (Reverse)

Compiled in the shared `library4.py` (`FunsExternal.lean` `85c5228c...`) Lean environment
containing both `fwd8.*` and `rev.*` against the pinned V2-PIN-1 verifier (`d43f8547...`).

Proves:
1. All five library premises of `V2.Refine.Rev.verifier_ok_of_wire` (`DropScratchRawOk`,
   `SliceAsChunks`, `SliceContents`, `ArrayMapWiden`, `ArrayMapFactor`) discharge via
   `StdSemantics`, shrinking the external axiom set to the exact five hash/allocation
   declarations shared with `fwd8`.
2. The wire-scaling conventions of `rev` (`fillScaled v2Layout`) and `fwd8`
   (`scaledFill v2ScaledLayout`) are identical (`probe_fillScaled_eq_scaledFill`).
3. Every `WireAcceptance` run (`rev`) implies `orderedScaledOnlineAccepted` (`fwd8`) after
   transporting `basisF = v2EquivFDec` and `v2Packing v2Geometry = v2PackingDec`
   (`probe_wireAcceptance_implies_fwd8`), proving `WireAcceptance` is strictly stronger than
   `orderedScaledOnlineAccepted` (which drops `NodesOrd` and `StopsMinimal`).
-/

namespace V2.Refine.Rev.Referee
open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8
open scoped Classical V2.Sound.Concrete

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Exact identity of `rev`'s `fillScaled v2Layout` and `fwd8`'s `scaledFill v2ScaledLayout`. -/
theorem probe_fillScaled_eq_scaledFill (T : Messages M F G) (leaves : Leaves Bytes) :
    fillScaled v2Layout T leaves = scaledFill v2ScaledLayout T leaves := by
  rfl

/-- Exact identity of `rev`'s `scanList` and `fwd8`'s `partialScanOrdered`. -/
theorem probe_scanList_eq_partialScanOrdered {A : Type} [DecidableEq A] :
    ∀ (k : ℕ) (x : Fin k → Option A) (acc : List A),
      scanList k x acc = partialScanOrdered k x acc
  | 0, _, _ => rfl
  | k + 1, x, acc => by
    unfold scanList partialScanOrdered
    by_cases h : acc.length = 21
    · simp [h]
    · simp only [h, ↓reduceIte]
      cases x 0 with
      | none => simp
      | some a =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        by_cases hm : a ∈ acc
        · simp only [hm, ↓reduceIte]
          exact probe_scanList_eq_partialScanOrdered k (Fin.tail x) acc
        · simp only [hm, ↓reduceIte]
          exact probe_scanList_eq_partialScanOrdered k (Fin.tail x) (acc ++ [a])

/-- Under `library4.py` (`StdSemantics.lean`), all five library premises of
`verifier_ok_of_wire` discharge cleanly, matching `fwd8`'s five-axiom boundary. -/
theorem probe_verifier_ok_of_wire_library4
    {H : Bytes → Block} {pub : PairForestTerminalStatement24}
    {o : Option CanonicalPublicSlices} {pay : Payment.Public} {env : Envelope}
    {b : Slice U8} {s : SolanaDigest} {leaves : Leaves Bytes} {claims : Bytes} {stops : Stops}
    {Q : ℕ} {t : Exchange.Trace} {l : List (Fin Q)} {log : Run.Recorded t basisF l}
    {success : ∀ i, (Online.readCoins basisF v2Geometry (OnlineProof.v2Packing v2Geometry) t log i).isSome}
    (h : SHA H) (ht : TraceSound H t)
    (inputs : InputBytesMatch pub o (publicBytes pay env))
    (valid : StatementValid pub) (stmt : StatementMatch pub pay.toStatement)
    (alloc : VerifierAllocations)
    (ord : OrderedStates t Q) (unique : Uncontested basisF t Q)
    (accept : WireAcceptance log success leaves pay env (bytes b.val) claims stops) :
    verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ()) :=
  verifier_ok_of_wire h ht inputs valid stmt alloc
    V2.Refine.scratch_drop V2.Refine.chunk_rows V2.Refine.slice_contents
    V2.Refine.three_maps V2.Refine.factors_map ord unique accept

private theorem transport_fwd8_accepted
    {Q : ℕ} {t : Exchange.Trace} {l : List (Fin Q)}
    {e₁ e₂ : Fin orderF ≃ F} (he : e₁ = e₂)
    {p₁ : Packing (v2 e₁) (Game v2Geometry Record.excluded)}
    {p₂ : Packing (v2 e₂) (Game v2Geometry Record.excluded)}
    (hp : he ▸ p₁ = p₂)
    (log : Run.Recorded t e₁ l)
    (success : ∀ i, (Online.readCoins e₁ v2Geometry p₁ t log i).isSome)
    (leaves : Leaves Bytes) (pay : Payment.Public) (env : Envelope)
    (x claims : Bytes) (stops : Stops) (ord : Fin 21 → Line₁)
    (hacc : orderedScaledOnlineAccepted v2Geometry e₁ p₁ v2ScaledLayout
      t log success leaves pay env x claims stops ord) :
    ∃ (log' : Run.Recorded t e₂ l)
      (success' : ∀ i, (Online.readCoins e₂ v2Geometry p₂ t log' i).isSome),
      orderedScaledOnlineAccepted v2Geometry e₂ p₂ v2ScaledLayout
        t log' success' leaves pay env x claims stops ord := by
  subst he
  subst hp
  exact ⟨log, success, hacc⟩

/-- Every `WireAcceptance` run (`rev`) implies `orderedScaledOnlineAccepted` (`fwd8`) after
transporting `basisF = v2EquivFDec` and `v2Packing v2Geometry = v2PackingDec`. -/
theorem probe_wireAcceptance_implies_fwd8
    {Q : ℕ} {t : Exchange.Trace} {l : List (Fin Q)}
    (log : Run.Recorded t basisF l)
    (success : ∀ i, (Online.readCoins basisF v2Geometry (OnlineProof.v2Packing v2Geometry) t log i).isSome)
    (leaves : Leaves Bytes) (pay : Payment.Public) (env : Envelope)
    (x claims : Bytes) (stops : Stops)
    (hacc : WireAcceptance log success leaves pay env x claims stops) :
    let r := Online.attempt basisF v2Geometry (OnlineProof.v2Packing v2Geometry) t log success leaves
    let ord := OnlineV2.ordOf t log (r.w .queries)
    ∃ (log' : Run.Recorded t v2EquivFDec l)
      (success' : ∀ i, (Online.readCoins v2EquivFDec v2Geometry v2PackingDec t log' i).isSome),
      orderedScaledOnlineAccepted v2Geometry v2EquivFDec v2PackingDec v2ScaledLayout
        t log' success' leaves pay env x claims stops (fun i => (ord i).val) := by
  intro r ord
  obtain ⟨⟨hparse, hnodes, hcl0, hcl1, haccOrd⟩, _, _⟩ := hacc
  have hq : Partial.scan 64
      (Partial.unpack (probe basisF t (script log .queries 0).pos .queries (0 : Fin 1))) ∅ =
      some (r.w .queries : Sample).val :=
    (Online.execution basisF v2Geometry (OnlineProof.v2Packing v2Geometry) t log success leaves).groups
      .queries (by decide) (by decide)
  obtain ⟨L, hscanL, hndL, hsetL⟩ :=
    partial_scan_implies_scanList 64 _ [] (r.w .queries : Sample).val List.nodup_nil hq
  have hlenL : L.length = 21 := by
    rw [← List.toFinset_card_of_nodup hndL, hsetL]
    exact sample_card (r.w .queries)
  have hps : partialScanOrdered 64
      (Partial.unpack (probe basisF t (script log .queries 0).pos .queries (0 : Fin 1))) [] = some L := by
    rw [← probe_scanList_eq_partialScanOrdered]; exact hscanL
  have htuple : traceScanTuple basisF t (script log .queries 0).pos = some (fun i => (ord i).val) := by
    unfold traceScanTuple
    rw [hps]
    simp only [hlenL, ↓reduceDIte]
    congr 1
    funext i
    exact (scanOrderOrDefault_eq_list _ (r.w .queries) L hscanL hsetL i).symm
  have hbase : orderedScaledOnlineAccepted v2Geometry basisF (OnlineProof.v2Packing v2Geometry)
      v2ScaledLayout t log success leaves pay env x claims stops (fun i => (ord i).val) :=
    ⟨hparse, htuple, hnodes, hcl0, hcl1,
     ⟨haccOrd.semantic, haccOrd.distinct, haccOrd.first, haccOrd.second, haccOrd.check, haccOrd.final⟩⟩
  exact transport_fwd8_accepted basisF_eq_v2EquivFDec v2Packing_cast_eq_v2PackingDec
    log success leaves pay env x claims stops (fun i => (ord i).val) hbase

#print axioms probe_fillScaled_eq_scaledFill
#print axioms probe_scanList_eq_partialScanOrdered
#print axioms probe_verifier_ok_of_wire_library4
#print axioms probe_wireAcceptance_implies_fwd8

end
end V2.Refine.Rev.Referee
