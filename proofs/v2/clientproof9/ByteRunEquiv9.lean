import compose.Experiment
import Compare15

noncomputable section
namespace V2.ClientProof.ByteRun9
open PMF Sound Sound.RO Sound.RO.Exchange
open ZK3 ZK3.Hybrid ZK3.Hybrid.Lazy ZK3.Campaign ZK3.Campaign.Deferred
open ZK3.Campaign.Seeded.Online.Wire
open Coupling Coupling.Twelve Coupling.Fourteen Coupling.Fifteen
open Compose Redirect2 V2Model
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

/-! ## Equating Lazy `byteRun` with `Fourteen.Adaptive.oracle`

In `compose/Experiment.lean`, `Experiment.trace` samples from `Words Q` (`Fin Q → Digest`)
using lazy `byteRun`, caching repeated queries via `List.lookup`.
In `coupling14`/`coupling15`/`clientEight`, the adaptive wallet queries `Fourteen.Adaptive.oracle`,
which reads from a pre-sampled finite table `Deferred.Table U` (`↥U → Digest`).

Below we prove unconditionally (zero external axioms):
1. `byteRun_eq_deferred_gen` and `byteRun_eq_deferred`: whenever every query made by `user`
   lies in `U : Finset Bytes`, the distribution of `byteRun user Q []` under uniform `Words Q`
   is identically equal to the distribution of `oracleRun user (Deferred.oracle U start t) Q []`
   under uniform `Deferred.Table U`.
2. `experiment_law_eq_adaptive_oracle`: for any `Experiment` whose coins supply uniform master
   seeds `Fin Npriv → Digest` (optionally paired with auxiliary worker randomness) and whose
   queries stay inside `U x`, the marginal `(E.law.map fun s => (s.2.1, E.out s))` equals the
   exact `Fourteen.Adaptive.oracle` law.
3. `live_simCampaign_eq_fourteen_simulation`: `V2Model.Live.simCampaign` (ported to balanced
   `Wire.interact12`) equals `Fourteen.Adaptive.simulation` verbatim. -/

/-- Execute a deterministic query strategy `user : User` for `n` steps against an eager
oracle `H : Bytes → Digest`, prepending each `(query, answer)` pair to the trace. -/
def oracleRun (user : User) (H : Bytes → Digest) : (n : ℕ) → Trace → Trace
  | 0, l => l
  | n + 1, l => oracleRun user H n ((user n l, H (user n l)) :: l)

/-- Every query made by `user` during `n` steps starting from trace `l` lies in `U`. -/
def CoversUser (U : Finset Bytes) (user : User) : (n : ℕ) → Trace → Prop
  | 0, _ => True
  | n + 1, l =>
      user n l ∈ U ∧
      ∀ d : Digest, CoversUser U user n ((user n l, (l.lookup (user n l)).getD d) :: l)

/-- Both `V2.ZK.uniformOfFintype` and `V2.ZK3.uniformOfFintype` denote the uniform PMF on a
nonempty finite type. -/
theorem uniformOfFintype_zk_eq_zk3 (α : Type*) [Fintype α] [Nonempty α] :
    V2.ZK.uniformOfFintype α = V2.ZK3.uniformOfFintype α := by
  ext a
  simp [V2.ZK.uniformOfFintype, V2.ZK3.uniformOfFintype]

/-- Splitting `Words (n + 1)` into `(w 0, Fin.tail w)` matches a product of independent uniform
draws on `Digest` and `Words n`. -/
theorem words_succ_split {n : ℕ} {V : Type} (f : Words (n + 1) → PMF V) :
    (V2.ZK3.uniformOfFintype (Words (n + 1))).bind f =
      (V2.ZK3.uniformOfFintype Digest).bind fun z =>
        (V2.ZK3.uniformOfFintype (Words n)).bind fun w =>
          f (Fin.cons z w) := by
  have h := V2.ZK3.Hybrid.Lazy.split (Fin.consEquiv (fun _ : Fin (n + 1) => Digest)).symm f
  simpa only [Equiv.symm_symm, Fin.consEquiv, Equiv.coe_fn_mk] using h

/-- Updating the deferred store `h` with `(k, response U h k z)` agrees pointwise with
prepending `(k, (l.lookup k).getD z)` onto `l` whenever `k ∈ U` and `h` agrees with `l.lookup`. -/
theorem save_eq_lookup_cons (U : Finset Bytes) (h : Deferred.Store) (l : Trace)
    (hagree : ∀ j, h j = l.lookup j) {k : Bytes} (hk : k ∈ U) (z : Digest) (j : Bytes) :
    Deferred.save U h k z j = ((k, (l.lookup k).getD z) :: l).lookup j := by
  have hresp : Deferred.response U h k z = (l.lookup k).getD z := by
    simp [Deferred.response, hagree k, hk]
  by_cases hj : j = k
  · subst hj
    simp [Deferred.save, hresp, List.lookup]
  · have hne : (j == k) = false := beq_eq_false_iff_ne.mpr hj
    simp [Deferred.save, Function.update_of_ne hj, List.lookup, hne, hagree j]

/-- Generalized lazy-to-deferred equivalence: starting from any trace `l` and matching store `h`,
`byteRun` under uniform `Words n` has the exact same distribution as `oracleRun` under
`Deferred.oracle U h t` with uniform `t : Deferred.Table U`. -/
theorem byteRun_eq_deferred_gen (U : Finset Bytes) (user : User) (n : ℕ) (l : Trace)
    (h : Deferred.Store) (hagree : ∀ j, h j = l.lookup j)
    (hcov : CoversUser U user n l) :
    (V2.ZK.uniformOfFintype (Words n)).map (byteRun user n l) =
      (V2.ZK3.uniformOfFintype (Deferred.Table U)).map
        (fun t => oracleRun user (Deferred.oracle U h t) n l) := by
  rw [uniformOfFintype_zk_eq_zk3]
  induction n generalizing l h with
  | zero =>
    change (V2.ZK3.uniformOfFintype (Words 0)).bind (fun _ => PMF.pure l) =
      (V2.ZK3.uniformOfFintype (Deferred.Table U)).bind (fun _ => PMF.pure l)
    simp only [PMF.bind_const]
  | succ n ih =>
    obtain ⟨hk, hnext⟩ := hcov
    let k := user n l
    have hk' : k ∈ U := hk
    change (V2.ZK3.uniformOfFintype (Words (n + 1))).bind
        (fun w => PMF.pure (byteRun user (n + 1) l w)) =
      (V2.ZK3.uniformOfFintype (Deferred.Table U)).bind
        (fun t => PMF.pure (oracleRun user (Deferred.oracle U h t) (n + 1) l))
    rw [words_succ_split]
    have hr := Deferred.read U h k (fun y H => PMF.pure (oracleRun user H n ((k, y) :: l)))
    change _ = (V2.ZK3.uniformOfFintype (Deferred.Table U)).bind
      (fun t => PMF.pure (oracleRun user (Deferred.oracle U h t) n ((k, Deferred.oracle U h t k) :: l)))
    rw [hr]
    apply congrArg (PMF.bind _)
    funext z
    have hresp : Deferred.response U h k z = (l.lookup k).getD z := by
      simp [Deferred.response, hagree k, hk']
    have hstep := ih ((k, (l.lookup k).getD z) :: l) (Deferred.save U h k z)
      (save_eq_lookup_cons U h l hagree hk' z) (hnext z)
    simp only [byteRun, Fin.cons_zero, Fin.tail_cons, hresp]
    exact hstep

/-- Empty-trace lazy-to-deferred equivalence: `byteRun user Q []` on uniform `Words Q` equals
`oracleRun user (Deferred.oracle U (fun _ => none) t) Q []` on uniform `Deferred.Table U`. -/
theorem byteRun_eq_deferred (U : Finset Bytes) (user : User) (Q : ℕ)
    (hcov : CoversUser U user Q []) :
    (V2.ZK.uniformOfFintype (Words Q)).map (byteRun user Q []) =
      (V2.ZK3.uniformOfFintype (Deferred.Table U)).map
        (fun t => oracleRun user (Deferred.oracle U (fun _ => none) t) Q []) :=
  byteRun_eq_deferred_gen U user Q [] (fun _ => none) (fun _ => rfl) hcov

/-- Experiment marginal law equivalence (master-seed randomness `R = Fin nMax → Digest`):
equates `E.law.map fun s => (s.2.1, E.out s)` (driven by lazy `byteRun`) directly with the
`Fourteen.Adaptive.oracle` law over `coins (U x) nMax`. -/
theorem experiment_law_eq_adaptive_oracle
    {I V : Type} {h m Q k : ℕ}
    (E : V2.Compose.Experiment (Fin nMax → Digest) I V h m Q k)
    (hcoins : E.coins = V2.ZK3.uniformOfFintype (Fin nMax → Digest))
    (U : Keys h → Finset Bytes)
    (hcov : ∀ s x, CoversUser (U x) (E.queries s x) Q []) :
    (E.law.map fun s => (s.2.1, E.out s)) =
      (V2.ZK.uniformOfFintype (Keys h)).bind fun x =>
        (Coupling.coins (U x) nMax).bind fun z =>
          PMF.pure (x, E.observe z.2 x
            (oracleRun (E.queries z.2 x) (Fourteen.Adaptive.oracle U x z) Q [])) := by
  unfold Experiment.law Experiment.out Experiment.trace
  rw [hcoins]
  simp only [PMF.map_bind, PMF.map_comp]
  rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext x
  unfold Coupling.coins
  simp only [PMF.bind_bind, PMF.pure_bind]
  conv_rhs => rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext s
  have hbr :
      (V2.ZK.uniformOfFintype (Words Q)).map (fun y => (x, E.observe s x (byteRun (E.queries s x) Q [] y))) =
      ((V2.ZK.uniformOfFintype (Words Q)).map (byteRun (E.queries s x) Q [])).map
        (fun tr => (x, E.observe s x tr)) := by
    rw [PMF.map_comp]; rfl
  change (V2.ZK.uniformOfFintype (Words Q)).map
      (fun y => (x, E.observe s x (byteRun (E.queries s x) Q [] y))) = _
  rw [hbr, byteRun_eq_deferred (U x) (E.queries s x) Q (hcov s x), PMF.map_comp]
  rfl

/-- Experiment marginal law equivalence with auxiliary independent coins `R = (Fin nMax → Digest) × Aux`
(for example, randomized worker-scheduling plans alongside master seeds). -/
theorem experiment_law_eq_adaptive_oracle_aux
    {Aux I V : Type} {h m Q k : ℕ}
    (E : V2.Compose.Experiment ((Fin nMax → Digest) × Aux) I V h m Q k)
    (auxCoins : PMF Aux)
    (hcoins : E.coins =
      (V2.ZK3.uniformOfFintype (Fin nMax → Digest)).bind fun s => auxCoins.map fun a => (s, a))
    (U : Keys h → Finset Bytes)
    (hcov : ∀ r x, CoversUser (U x) (E.queries r x) Q []) :
    (E.law.map fun s => (s.2.1, E.out s)) =
      (V2.ZK.uniformOfFintype (Keys h)).bind fun x =>
        (Coupling.coins (U x) nMax).bind fun z =>
          auxCoins.map fun a =>
            (x, E.observe (z.2, a) x
              (oracleRun (E.queries (z.2, a) x) (Fourteen.Adaptive.oracle U x z) Q [])) := by
  unfold Experiment.law Experiment.out Experiment.trace
  rw [hcoins]
  simp only [PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  have hswap1 : ∀ s : Fin nMax → Digest,
      (auxCoins.bind fun a =>
        (V2.ZK.uniformOfFintype (Keys h)).bind fun x =>
          (V2.ZK.uniformOfFintype (Words Q)).map fun y =>
            (x, E.observe (s, a) x (byteRun (E.queries (s, a) x) Q [] y))) =
      (V2.ZK.uniformOfFintype (Keys h)).bind fun x =>
        auxCoins.bind fun a =>
          (V2.ZK.uniformOfFintype (Words Q)).map fun y =>
            (x, E.observe (s, a) x (byteRun (E.queries (s, a) x) Q [] y)) :=
    fun _ => PMF.bind_comm _ _ _
  conv_lhs =>
    arg 2; ext s
    rw [hswap1 s]
  rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext x
  unfold Coupling.coins
  simp only [PMF.bind_bind, PMF.pure_bind]
  conv_rhs => rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext s
  have hswap :
      (auxCoins.bind fun a =>
        (V2.ZK.uniformOfFintype (Words Q)).map fun y =>
          (x, E.observe (s, a) x (byteRun (E.queries (s, a) x) Q [] y))) =
      (auxCoins.bind fun a =>
        (V2.ZK3.uniformOfFintype (Deferred.Table (U x))).map fun t =>
          (x, E.observe (s, a) x
            (oracleRun (E.queries (s, a) x) (Deferred.oracle (U x) (fun _ => none) t) Q []))) := by
    apply congrArg (PMF.bind _)
    funext a
    have hbr :
        (V2.ZK.uniformOfFintype (Words Q)).map
          (fun y => (x, E.observe (s, a) x (byteRun (E.queries (s, a) x) Q [] y))) =
        ((V2.ZK.uniformOfFintype (Words Q)).map (byteRun (E.queries (s, a) x) Q [])).map
          (fun tr => (x, E.observe (s, a) x tr)) := by
      rw [PMF.map_comp]; rfl
    rw [hbr, byteRun_eq_deferred (U x) (E.queries (s, a) x) Q (hcov (s, a) x), PMF.map_comp]
    rfl
  rw [hswap]
  unfold PMF.map
  rw [PMF.bind_comm]
  rfl

/-- Exact identification of `V2Model.Live.simCampaign` (ported to balanced `Wire.interact12`)
with `Fourteen.Adaptive.simulation` for the recorded client `record (E.plan x).client [] []`. -/
theorem live_simCampaign_eq_fourteen_simulation
    {R I V : Type} {h m Q k : ℕ}
    (E : V2.Compose.Experiment R I V h m Q k) :
    V2Model.Live.simCampaign (V2.ZK.uniformOfFintype (Keys h)) E.schedule E.build =
      Fourteen.Adaptive.simulation V2.Cost2.v2EquivF_comp (V2.ZK.uniformOfFintype (Keys h))
        (fun x => (E.plan x).family)
        (fun x => V2.SimSound3.record (E.plan x).client [] []) := by
  unfold V2Model.Live.simCampaign Fourteen.Adaptive.simulation Experiment.plan
  apply congrArg (PMF.bind _)
  funext x
  rw [V2.Coupling.Fifteen.simulation_eq]

#print axioms oracleRun
#print axioms CoversUser
#print axioms uniformOfFintype_zk_eq_zk3
#print axioms words_succ_split
#print axioms save_eq_lookup_cons
#print axioms byteRun_eq_deferred_gen
#print axioms byteRun_eq_deferred
#print axioms experiment_law_eq_adaptive_oracle
#print axioms experiment_law_eq_adaptive_oracle_aux
#print axioms live_simCampaign_eq_fourteen_simulation
end V2.ClientProof.ByteRun9
