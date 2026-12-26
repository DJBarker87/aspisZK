import rev.FixtureScan
import rev.SoundTransport

namespace V2.Refine.Rev
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange

/-- The public interface returns low 21-bit indices in order. -/
def scanNumbers (input : Fin 8 → Option Digest) : Option (List ℕ) :=
  (scanOrderProbe input).map (List.map (fun j => (line j).val))

theorem scanNumbers_withdrawal :
    scanNumbers Withdrawal.blocks = some (Withdrawal.residues.map Fin.val) := by
  rw [scanNumbers,Withdrawal.withdrawal_scan,Option.map_some,Withdrawal.indices,List.map_map]
  simp only [Function.comp_def,Equiv.apply_symm_apply]

open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open scoped Classical V2.Sound.Concrete
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry

/-- Every successful coin read selects the executable branch of the order. -/
theorem scanNumbers_order {Q : ℕ} (t : Exchange.Trace) {l : List (Fin Q)}
    (log : Run.Recorded t bF l)
    (success : ∀ i, (Online.readCoins bF v2Geometry pack₀ t log i).isSome)
    (leaves : Leaves Bytes) :
    let r := Online.attempt bF v2Geometry pack₀ t log success leaves
    let ord := OnlineV2.ordOf t log (r.w .queries)
    scanNumbers (probe bF t (script log .queries 0).pos .queries (0 : Fin 1)) =
      some (List.ofFn fun j : Fin 21 => (line (ord j).val).val) := by
  intro r ord
  let v : Fin 8 → Option Digest := probe bF t (script log .queries 0).pos .queries (0 : Fin 1)
  have h : Partial.scan 64 (Partial.unpack v) ∅ = some (r.w .queries : Sample).val :=
    (Online.execution bF v2Geometry pack₀ t log success leaves).groups
      .queries (by decide) (by decide)
  obtain ⟨L,scan,nd,eq⟩ := partial_scan_implies_scanList 64 (Partial.unpack v) [] _
    List.nodup_nil h
  have size : L.length = 21 := by
    rw [← List.toFinset_card_of_nodup nd,eq]
    exact sample_card (r.w .queries)
  change scanOrderProbe v = some L at scan
  change scanNumbers v = _
  unfold scanNumbers
  rw [scan,Option.map_some]
  apply congrArg some
  apply List.ext_getElem
  · rw [List.length_map,List.length_ofFn,size]
  intro i hi hj
  rw [List.getElem_map,List.getElem_ofFn]
  have at_i := scanOrderOrDefault_eq_list v (r.w .queries) L scan eq
    ⟨i,by simpa using hj⟩
  unfold ord OnlineV2.ordOf
  rw [at_i]

#print axioms scanNumbers_order
#eval scanNumbers Withdrawal.blocks
#print axioms scanNumbers_withdrawal
end V2.Refine.Rev
