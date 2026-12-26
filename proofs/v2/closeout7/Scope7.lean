import Wallet7

noncomputable section
namespace V2.Closeout7
open Sound.RO Sound.RO.Exchange ZK3 ZK3.Campaign.Seeded.Online
open Coupling Coupling.Fifteen ClientProof.ByteRun9
open Compose Redirect2 SimSound3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

variable {I V : Type} {h m n r L k : ℕ}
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

variable {G : Game I V h m n r L k}
    {U : Keys h → Finset Bytes}
    {hooks : ∀ x, MultiRho3.Randomness (U x) n → Client.Hooks I}
    {other : Retry5.Output → Wire.Result}

/-- The visible requests form a sublist of the full log. -/
theorem wallet_budget (run : RealWalletExecution G U hooks other) : r ≤ L := by
  let x : Keys h := fun _ _ => 0
  let z : MultiRho3.Randomness (U x) n := (fun _ => 0, fun _ => 0)
  let H := Fourteen.Adaptive.oracle U (n := n) x z
  let log := oracleRun (G.queries z.2 x) H L []
  have hy : G.observe z.2 x log ∈
      (Client.drive H (hooks x z) other (SimSound3.record (G.plan x).client [] []) z.2 []).support := by
    rw [← run.observe_eq_drive x z, PMF.mem_support_pure_iff]
  have len := (recorded_lengths _ _ _ _ _ _ _ _ _ hy).1
  have le := (run.observe_sublist z.2 x log).length_le
  rw [len, show log.length = ([] : Trace).length + L from log_length _ _ _ _] at le
  exact Nat.le_of_add_le_add_left le

/-- Follow the adaptive requests in the log, then request a payment.
The client returns a fixed result regardless of the worker plan. -/
def script (u : User) (j : I) (v : V) : (a : ℕ) → Trace → Wire.Client I V 1 a
  | 0, _ => .pay j fun _ => .done (PMF.pure v)
  | a+1, t => .ask (u a t) fun d => script u j v a ((u a t,d) :: t)

theorem script_drive (u : User) (j : I) (v : V) (H : MultiRho3.Hash)
    (a : Client.Hooks I) (out : Retry5.Output → Wire.Result) (s : Seeds 1) (t : Trace) :
    Client.drive H a out (SimSound3.record (script u j v L t) t []) s [] =
      PMF.pure (oracleRun u H L t, [j], v) := by
  induction L generalizing t with
  | zero => simp [script, SimSound3.record, Client.drive, oracleRun, PMF.map]
  | succ L ih => rw [script, SimSound3.record, Client.drive, oracleRun, ih]

def withScript (B : Game I V h m 1 L L 1) (u : User) (j : I) (v : V) : Game I V h m 1 L L 1 :=
  { B with
    client := fun _ => script u j v L []
    queries := fun _ _ => u
    observe := fun _ _ t => (t,[j],v) }

theorem script_wallet (B : Game I V h m 1 L L 1) (u : User) (j : I) (v : V)
    (a : ∀ x, MultiRho3.Randomness (U x) 1 → Client.Hooks I)
    (covered : ∀ x, CoversUser (U x) u L []) :
    RealWalletExecution (withScript B u j v) U a other where
  queries_covered _ := covered
  observe_eq_drive x z := (script_drive u j v _ (a x z) other _ []).symm
  observe_sublist _ _ _ := List.Sublist.refl _

theorem zero_wallet (B : Game I V h m 1 0 0 1) (j : I) (v : V)
    (a : ∀ x, MultiRho3.Randomness (U x) 1 → Client.Hooks I) :
    RealWalletExecution (withScript B (fun _ _ => []) j v) U a other :=
  script_wallet B _ j v a (fun _ => trivial)

#print axioms wallet_budget
#print axioms script_wallet
#print axioms zero_wallet
end V2.Closeout7
