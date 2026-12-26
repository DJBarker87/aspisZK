import RealWalletCoupling10
import funds12.ComposedSoundness

noncomputable section
namespace V2.Audit6
open Sound.RO Sound.RO.Exchange ZK3 ZK3.Campaign.Seeded.Online
open Coupling Coupling.Twelve Coupling.Fifteen ClientProof.ByteRun9
open ClientProof.RealWallet10 Compose Redirect2 SimSound3 Funds11 Funds12
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

variable {I V : Type} {h m Q k : ℕ}

/-- Both indices count actual steps, including repeated queries. -/
theorem recorded_lengths (H : MultiRho3.Hash) (a : Client.Hooks I)
    (other : Retry5.Output → Wire.Result) {n r : ℕ} (c : Wire.Client I V n r)
    (tr : Trace) (qs : List I) (s : Fin n → Digest) (d : Client.Disk)
    (y : Trace × List I × V)
    (hy : y ∈ (Client.drive H a other (SimSound3.record c tr qs) s d).support) :
    y.1.length = tr.length + r ∧ y.2.1.length = qs.length + n := by
  induction c generalizing tr qs d with
  | done v =>
    rw [SimSound3.record, Client.drive, PMF.mem_support_map_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy
    exact ⟨rfl, rfl⟩
  | ask b f ih =>
    rw [SimSound3.record, Client.drive] at hy
    obtain ⟨ht, hq⟩ := ih (H b) _ _ s d hy
    rw [List.length_cons] at ht
    exact ⟨ht.trans ((Nat.succ_add _ _).trans (Nat.add_succ _ _).symm), hq⟩
  | pay j f ih =>
    rw [SimSound3.record, Client.drive, PMF.mem_support_bind_iff] at hy
    obtain ⟨plan, _, hp⟩ := hy
    obtain ⟨ht, hq⟩ := ih _ tr (j :: qs) (Fin.tail s) _ hp
    rw [List.length_cons] at hq
    exact ⟨ht, hq.trans ((Nat.succ_add _ _).trans (Nat.add_succ _ _).symm)⟩

private theorem log_length (u : User) (H : MultiRho3.Hash) (n : ℕ) (tr : Trace) :
    (oracleRun u H n tr).length = tr.length + n := by
  induction n generalizing tr with
  | zero => rfl
  | succ n ih => rw [oracleRun, ih, List.length_cons, Nat.succ_add, Nat.add_succ]

variable {E : Experiment (Fin nMax → Digest) I V h m Q k}
    {U : Keys h → Finset Bytes}
    {hooks : ∀ x, MultiRho3.Randomness (U x) nMax → Client.Hooks I}
    {other : Retry5.Output → Wire.Result}

/-- The wallet premise excludes every total query budget below 2^96. -/
theorem wallet_budget (run : RealWalletExecution E U hooks other) : Qpriv ≤ Q := by
  let x : Keys h := fun _ _ => 0
  let z : MultiRho3.Randomness (U x) nMax := (fun _ => 0, fun _ => 0)
  let H := Fourteen.Adaptive.oracle U (n := nMax) x z
  let log := oracleRun (E.queries z.2 x) H Q []
  have hy : E.observe z.2 x log ∈
      (Client.drive H (hooks x z) other (SimSound3.record (E.plan x).client [] []) z.2 []).support := by
    rw [← run.observe_eq_drive x z, PMF.mem_support_pure_iff]
  have len := (recorded_lengths _ _ _ _ _ _ _ _ _ hy).1
  have le := (run.observe_sublist z.2 x log).length_le
  rw [len, show log.length = ([] : Trace).length + Q from log_length _ _ _ _] at le
  exact Nat.le_of_add_le_add_left le

theorem no_small_wallet (small : Q < Qpriv) : ¬ RealWalletExecution E U hooks other :=
  fun run => Nat.not_le_of_lt small (wallet_budget run)

/-- Without submission slots the runtime can describe no settled spend. -/
theorem no_slots {R : Type} {G : ExecutedExperiment R I V h m Q 0}
    {spec : VaultCustodySpec G.pool.pid} (rt : GenesisExecutedVisibleRuntime G spec)
    (s : Compose.Sample R h Q) : G.toExperiment.spends s = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨i, _⟩ := rt.submittedOfSpend s q hq
  exact Fin.elim0 i

/-- A fixed preparation result cannot disclose a varying table entry.
The projection premise identifies the disclosed field for the particular preparer. -/
theorem varying_digest {K B : Type} (S : K → Finset Bytes) (x : K)
    (b : Bytes) (hb : b ∈ S x)
    (prepare : MultiRho3.Hash → Option B) (read : B → Digest)
    (agrees : ∀ H v, prepare H = some v → read v = H b) :
    ¬ ∃ fixed, ∀ z : MultiRho3.Randomness (S x) nMax,
      prepare (Fourteen.Adaptive.oracle S x z) = some fixed := by
  rintro ⟨fixed, same⟩
  have forced (d : Digest) : read fixed = d := by
    rw [agrees _ _ (same (fun _ => d, fun _ => 0))]
    simp only [Fourteen.Adaptive.oracle, ZK3.Campaign.Deferred.oracle,
      start, Option.getD_none, dite_eq_left hb]
  exact (show (0 : Digest) ≠ 1 by decide) ((forced 0).symm.trans (forced 1))

/-- A permitted budget at which each level assumption allows probability one. -/
theorem saturated (k : ℕ) :
    level (V2.Campaign.work Npriv Qpriv k (2^128)) = 1 := by
  have h : (2 : ℕ)^128 ≤ V2.Campaign.work Npriv Qpriv k (2^128) :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  unfold level
  apply min_eq_left
  rw [le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast h

#print axioms varying_digest
#print axioms saturated
#print axioms recorded_lengths
#print axioms wallet_budget
#print axioms no_small_wallet
#print axioms no_slots
end V2.Audit6
