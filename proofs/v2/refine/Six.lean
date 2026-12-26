import FinalRounds
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic
 AspisV2.aspis_core.field.decic

theorem final_count (H : Bytes → Block) (cert : Bytes) (n i : ℕ) (t : State) (v : G) :
    let m := readFinal H cert n i t v
    m.calls.length = 3*m.coins.length ∧
    (m.result.isSome = true ↔ m.coins.length = n) ∧
    (m.result.isSome = true ↔ ∀ j < n, WellFormed (slice cert (80*(i+j)) 80)) := by
  induction n generalizing i t v with
  | zero => simp [readFinal]
  | succ n ih =>
    let x := slice cert (80*i) 80
    let d := H (roundKey t i x)
    by_cases h : WellFormed (slice cert (80*i) 80)
    · obtain ⟨count,full,ok⟩ := ih (i+1) {t with state := H (suffix d 2)} (evaluate x v (ordinaryCoin H d))
      simp only [readFinal,h,↓reduceIte,List.length_cons]
      refine ⟨?_,?_,?_⟩
      · rw [Nat.mul_add, Nat.mul_one]
        exact congrArg (· + 3) count
      · exact full.trans ⟨congrArg Nat.succ,Nat.succ.inj⟩
      · refine ok.trans ⟨?_,?_⟩
        · intro a j hj
          cases j with
          | zero => exact h
          | succ j => simpa [Nat.add_assoc,Nat.add_comm 1] using a j (by omega)
        · intro a j hj
          simpa [Nat.add_assoc,Nat.add_comm 1] using a (j+1) (by omega)
    · have bad : ¬ ∀ j < n+1, WellFormed (slice cert (80*(i+j)) 80) :=
        fun a => h (a 0 (by omega))
      simp [readFinal,h]
      exact ⟨0,by omega,h⟩

theorem final_rounds (H : Bytes → Block) (h : SHA H) (law : OptionLaws) (cert : Slice U8)
    (len : cert.val.length = 480) (t : State) (v : Decic) (hv : CanonG v) :
    let m := readFinal H (bytes cert.val) 6 0 t (absG v)
    ∃ out, final_rounds_g sha t cert v = Result.ok (out,m.state) ∧
      match out with
      | .Err e => e = aspis_r1_cost_probe.verifier.Error.Parse ∧ m.result = none
      | .Ok (w,qs) => CanonG w ∧ m.result = some (absG w) ∧
          qs.val.map absF = m.coins ∧ (∀ q ∈ qs.val, CanonF q) ∧ m.calls.length = 18 := by
  intro m
  obtain ⟨out,run,post⟩ := round_loop H h law cert len 6 0#usize rfl t v hv (Array.repeat 6#usize Quintic.ZERO)
  refine ⟨out,run,?_⟩
  cases out with
  | Err e => exact post
  | Ok p =>
    obtain ⟨w,qs⟩ := p
    obtain ⟨cw,res,xs,eq,coins,can⟩ := post
    have e : qs.val = xs := by simpa using eq
    obtain ⟨count,full,_⟩ := final_count H (bytes cert.val) 6 0 t (absG v)
    exact ⟨cw,res,by rw [e]; exact coins,by rw [e]; exact can,
      count.trans (by rw [full.mp (by change m.result.isSome = true; change m.result = some (absG w) at res; rw [res]; rfl)])⟩

#print axioms final_count
#print axioms final_rounds
end
end V2.Refine
