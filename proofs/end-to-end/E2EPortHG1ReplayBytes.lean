import E2EF16HostParam

namespace AspisE2E.PortH.G1

open Aeneas Aeneas.Std AspisX1 Aeneas.Std.Result
open AspisRefine.Stage2

set_option autoImplicit false
noncomputable section

private abbrev Answer := Result (core.result.Result ResultBytes solana_program_error.ProgramError)

private def EqualOnSuccess (x y : Answer) : Prop :=
  ∀ u v, x = .ok (.Ok u) → y = .ok (.Ok v) → u = v

private theorem shared_step {α : Type} {m : Result α} {f g : α → Answer}
    (tail : ∀ x, EqualOnSuccess (f x) (g x)) : EqualOnSuccess (m >>= f) (m >>= g) := by
  intro u v hu hv
  obtain ⟨x, h, hx⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hu
  rw [h, bind_tc_eq, bind_ok] at hv
  exact tail x u v hx hv

private theorem identical {m : Answer} : EqualOnSuccess m m := by
  intro u v hu hv
  exact core.result.Result.Ok.inj (Result.ok_injective (hu.symm.trans hv))

private theorem finish_equal (i j : aspis_core.digest.Digest32 Unit)
    (s : Statement) (pub : AspisRefine.Join.Public) (proof : Slice U8) :
    EqualOnSuccess (finish i s pub proof) (finish j s pub proof) := by
  intro u v hu hv
  exact identical u v (AspisE2E.F16HostParam.finish_emit i s pub proof u hu)
    (AspisE2E.F16HostParam.finish_emit j s pub proof v hv)

/-- The digest can affect acceptance. For the same snapshot, when both
entries accept, both emit the deterministically reconstructed statement. -/
theorem stage2_equal_bytes (i j : aspis_core.digest.Digest32 Unit)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (slot : core.result.Result U64 solana_program_error.ProgramError)
    (u v : ResultBytes)
    (hu : entry (finish i) program accounts data slot = .ok (.Ok u))
    (hv : entry (finish j) program accounts data slot = .ok (.Ok v)) : u = v := by
  suffices EqualOnSuccess (entry (finish i) program accounts data slot)
      (entry (finish j) program accounts data slot) from this u v hu hv
  unfold entry
  dsimp only
  repeat' first
    | (with_reducible apply finish_equal)
    | (with_reducible apply identical)
    | (apply shared_step; intro x)
    | split

#print axioms stage2_equal_bytes
end
end AspisE2E.PortH.G1
