import RoundPositions
import ClaimsBytes
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict


theorem final_positions {H : Bytes → Block} {p : PreparedF5W24} {msg : Slice U8}
    {claim rhs : Decic} {geo : QueryGeometryF5} {cert : Slice U8} {s : SolanaDigest}
    {w : Weights} {mid : List Bytes}
    (final : FinalEvidence H p msg claim rhs geo cert s w mid)
    (cc : CanonG claim) (cr : CanonG rhs) (x : Bytes) (ce : bytes cert.val = slice x 64472 480)
    (keys pre post : List Bytes) (order : keys = pre ++ mid ++ post) :
    ∃ claims z, claims = encPair claim ++ encPair rhs ∧ wordsOK claims 80 ∧
      readG claims 0 = absG claim ∧ readG claims 1 = absG rhs ∧
      ∀ (stops : Stops) (script : Script keys.reverse.length),
        (script .finalBatch 0).pos.val = pre.length →
        (∀ j < 6, (script .finalRounds j).pos.val = pre.length + 3 + 3*j) →
        (List.range' 49 7).foldlM (step (history H keys) script x claims stops)
          (value p.state) = some z := by
  obtain ⟨data,coin,_,_,_,_,_,ed,_,_,calls,_,good,_⟩ := final
  obtain ⟨d,e,enc⟩ := claims_encoding claim rhs
  rw [ed,Result.ok.injEq] at e
  subst d
  obtain ⟨ok,first,second⟩ := claims_read _ _ cc cr data ed
  let st : State := {state := p.state,hash := s}
  let k := absorbKey st ROW_CLAIMS (Array.to_slice data)
  let head := [k,suffix (H k) 1,suffix (H k) 2]
  let next := {st with state := H (suffix (H k) 2)}
  let v := absG claim + absG rhs * algebraMap F G (absF coin)
  let m := readFinal H (slice x 64472 480) 6 0 next v
  rw [ce] at calls good
  have eq : keys = pre ++ head ++ m.calls ++ post := by
    rw [List.append_assoc pre head,order,calls]
    rfl
  refine ⟨bytes data.val,value m.state.state,enc,ok,first,second,?_⟩
  intro stops script pos rest
  have fr : frameBytes x (bytes data.val) 49 = some (frame ROW_CLAIMS (Array.to_slice data)) := by
    rw [ROW_CLAIMS]
    exact ordinary_frame x (bytes data.val) 49#u8 (Array.to_slice data) 80 (by decide) rfl
      (by rw [Array.val_to_slice]; rfl) (by rw [Array.val_to_slice]; exact ok) (by decide)
  have start := ordinary_position H x _ stops keys pre (m.calls ++ post) script 49 le_rfl st _ fr pos
    (by rw [List.append_assoc (pre ++ head) m.calls post] at eq; exact eq)
  have rounds := round_positions H x (bytes data.val) stops keys post script 6 0 rfl next v
    (pre ++ head) good eq (by
      intro j hj
      rw [Nat.zero_add,rest j hj,List.length_append,show head.length = 3 by rfl])
  change step (history H keys) script x (bytes data.val) stops (value p.state) 49 =
    some (value next.state) at start
  rw [List.range'_succ,List.foldlM_cons,start]
  exact rounds

#print axioms final_positions
end
end V2.Refine
