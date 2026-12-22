import Canonical14
import Adaptive14

noncomputable section
namespace V2.Coupling.Canonical14
open Aeneas Aeneas.Std AspisV2Prover aspis_statement.pool_v1
open f5w24_types f5w24_terminal alloc.vec V2.Prover8.Term
open Sound.RO Sound.RO.Exchange ZK3.Campaign.Seeded.Online
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 480000

theorem encodedFields (p : PairForestTerminalStatement24) (v : Vec U8)
    (ok : p.encode_public_bytes = .ok (.Ok v)) : fields p.payment := by
  unfold PairForestTerminalStatement24.encode_public_bytes at ok
  obtain ⟨r,enc,next⟩ := bind_result ok
  cases r with
  | Err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at next
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at next
    obtain ⟨_,_,next⟩ := bind_result next
    cases Result.ok_injective next
  | Ok a =>
    unfold PaymentPublic24.encode at enc
    obtain ⟨r,val,next⟩ := bind_result enc
    cases r with
    | Err =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at next
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at next
      obtain ⟨_,_,next⟩ := bind_result next
      cases Result.ok_injective next
    | Ok u =>
      cases u
      exact validated p.payment val

theorem reservation {I : Type} (H : MultiRho3.Hash) (request : I → Request) (j : I)
    (p : PairForestTerminalStatement24) (v : Vec U8) (ok : p.encode_public_bytes = .ok (.Ok v))
    (eq : ProverRefine2.bytes v.val = List.ofFn (request j).publicInput.bytes) :
    fields p.payment ∧ H (ProverRefine2.bytes v.val) = Fourteen.Adaptive.digestAt H request j :=
  ⟨encodedFields p v ok,congrArg H eq⟩

theorem position (p d : Array U8 32#usize) (t : PairLatePublicStatement24)
    (ok : validate_transition_24 p d t = .ok (.Ok ())) :
    t.live_snapshot.sequence = t.live_snapshot.next_pair_index ∧
      t.live_snapshot.next_pair_index.val < 2^20 := by
  unfold validate_transition_24 at ok
  obtain ⟨b,_,ok⟩ := bind_result ok
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ok
  · obtain ⟨b,_,ok⟩ := bind_result ok
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ok
    · split at ok
      · cases Result.ok_injective ok
      rename_i same
      obtain ⟨n,hn,ok⟩ := bind_result ok
      have bound : n = 1048576#u64 :=
        Result.ok_injective (hn.symm.trans (by unfold PAIR_CAPACITY_24 TREE_DEPTH_24; rfl))
      subst n
      split at ok
      · cases Result.ok_injective ok
      rename_i lt
      exact ⟨by apply UScalar.val_eq_imp; simpa using same,lt_of_not_ge lt⟩
    · cases Result.ok_injective ok
  · cases Result.ok_injective ok

#print axioms encodedFields
#print axioms reservation
#print axioms position
end V2.Coupling.Canonical14
