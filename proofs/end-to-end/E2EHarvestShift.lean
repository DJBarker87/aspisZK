import E2EHarvestLayout
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisE2E.PortH.RuntimeNP
open Aeneas Aeneas.Std AspisX2 AspisRefine AspisRefine.Pool
open AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined30.PortS AspisRefine.Pool.Logged28

variable {R A B : Type}

def Shift (t : Trace R A) : Prop :=
  ∀ initial a log, t initial = .ok (a,log) → ∀ pre, t (pre ++ initial) = .ok (a,pre ++ log)

theorem shift_bind (p : Trace R A) (k : A → Trace R B)
    (hp : Shift p) (hk : ∀ a, Shift (k a)) : Shift (p >>= k) := by
  intro initial b log h pre
  change Aeneas.Std.bind (p initial) _ = _ at h
  obtain ⟨⟨a,mid⟩, ha, hb⟩ := bind_ok_inv _ _ _ h
  change Aeneas.Std.bind (p (pre ++ initial)) _ = _
  rw [hp _ _ _ ha pre, bind_ok]
  exact hk a mid b log hb pre

theorem shift_plain (x : Result A) : Shift (plain (R := R) x) := by
  intro initial a log h pre
  unfold plain at *
  obtain ⟨b,hb,he⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective he
  rw [hb, bind_ok]

theorem shift_collect {S E : Type} (f : Result (A × (S × List E))) (g : E → Entry R) :
    Shift (collect f g) := by
  intro initial a log h pre
  unfold collect at *
  obtain ⟨⟨b,s,calls⟩,hb,he⟩ := bind_ok_inv _ _ _ h
  dsimp only [Aeneas.Std.uncurry] at he
  cases Result.ok_injective he
  rw [hb, bind_ok]
  simp only [Aeneas.Std.uncurry, List.append_assoc]

set_option maxHeartbeats 800000 in
theorem verify_shift (sp : TerminalSpec) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (layout : pair_forest.PairForestSpendLayoutV1) (slot : U64) :
    Shift (verifyTraceS (R := Unit) sp pool accounts inputs layout slot ()) := by
  unfold verifyTraceS hostVerifyS dispatchTraceS verifierStageS
  repeat' first
    | apply shift_plain
    | apply shift_collect
    | (apply shift_bind; case' hk => intro a)
    | (dsimp only [Aeneas.Std.uncurry])
    | split

#print axioms verify_shift
end AspisE2E.PortH.RuntimeNP
