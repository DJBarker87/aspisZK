import Words14
import Inactive14

namespace V2.Prover14.Opening
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange hiding bytes
open V2.Sound.RO.Exchange.Strict.Sequential
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.Prover8.Witness V2.Prover9 V2.Prover12
open V2.Prover11 (Pinned11)
open aspis_core.field.quintic aspis_core.field.decic f5w24_verify alloc.vec
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
theorem answer_ok : wordsOK answers27 2400 := by
  have good : ∀ i : Fin 600, Payload.word answers27 (4*i.val) < p :=
    valid_words 600 answers27 (by decide +kernel)
  exact ⟨by rw [answers27,List.length_drop,sumcheckPart27_len],fun j h => good ⟨j,h⟩⟩

theorem decode_last (lib : Pinned11) :
    ∃ values, decode_f_slice last 120#usize = Result.ok (.Ok values) ∧
      Decoded last 120 values := by
  have h : reserveF 120#usize = Result.ok (.Ok (), Vec.new Quintic) :=
    lib.reserve_eq (Vec.new Quintic) 120#usize .quintic (by decide)
  have good : wordsOK (bytes last.val) (20*(120#usize).val) := by rw [answer_bytes]; exact answer_ok
  obtain ⟨v,ev,d⟩ := decode_reserved last 120#usize (show 2400 < UScalar.size .Usize from UScalar.hSize 2400#usize)
    (by rw [← bytes_length]; exact good.1) _ h
  rw [if_pos good] at ev
  exact ⟨v,ev,d good⟩

#print axioms decode_last
end
end V2.Prover14.Opening
