import PublicKey
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open alloc.vec aspis_statement.pool_v1.f5w24_types

def EncodedFirst (pub : PairForestTerminalStatement24) (x : Bytes) (ks : List Bytes) :=
  ∃ v, PairForestTerminalStatement24.encode_public_bytes pub = Result.ok (.Ok v) ∧
    (bytes v.val).length = 2037 ∧ ks.head? = some (Pin3Wire.pin3Header ++ bytes v.val ++ slice x 16 32)

set_option maxRecDepth 4096 in
theorem state_public {H : Bytes → Block} (h : SHA H) (pub : PairForestTerminalStatement24)
    (b : Slice U8) (s : SolanaDigest) (x : Bytes)
    (len : b.val.length = 8024) (wire : bytes b.val = slice x 16 8024)
    {a ks} (run : Returns H (Observed.read_state_f5_with_slices pub none b s) (.Ok a) ks) :
    EncodedFirst pub x ks := by
  unfold Observed.read_state_f5_with_slices at run
  obtain ⟨_,_,run⟩ := (returns_local h).mp run
  split at run
  · simp [returns_pure] at run
  obtain ⟨root,read,run⟩ := (returns_local h).mp run
  obtain ⟨res,er,run⟩ := (returns_local h).mp run
  obtain ⟨mapped,em,run⟩ := (returns_local h).mp run
  obtain ⟨v,eq,run⟩ := pass_value run (fun _ => rfl)
  rw [eq] at em
  have e : res = .Ok v := by
    cases res with
    | Err u =>
      simp [core.result.Result.map_err,
        read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once] at em
    | Ok u => simpa [core.result.Result.map_err] using em
  rw [e] at er
  have size := public_length er
  simp only [Aeneas.Std.lift,returns_ok] at run
  obtain ⟨post,start,_⟩ := returns_hash h run
  refine ⟨v,er,by rw [bytes_length,size],?_⟩
  rw [start,List.head?_cons]
  exact congrArg some ((public_key v root size).trans (by rw [root_prefix b root x wire len read]))

theorem first_append {pub x ks} (e : EncodedFirst pub x ks) (tail : List Bytes) :
    EncodedFirst pub x (ks ++ tail) := by
  obtain ⟨v,ev,len,head⟩ := e
  exact ⟨v,ev,len,by simp [List.head?_append,head]⟩

#print axioms state_public
#print axioms first_append
end
end V2.Refine
