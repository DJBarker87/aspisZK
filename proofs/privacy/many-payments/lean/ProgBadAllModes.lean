import ProgBadInstall

/-! Mode-schedule-free facts for the ProgrammingBad charge (soundness lane's use).
* `pb_iff`: ProgrammingBad is, by definition, DroppedPatch or ForeignPatchRead.
* `sim_read_never_patched`: for EVERY mode schedule, no read made by a simulator
  phase is answered from a patch, provided allowed simulated phases read only
  `shared` points and never patch them.
* `allsim_no_foreign`: in the all-simulated run no call phase reads a patch, so
  there ProgrammingBad is exactly DroppedPatch. -/
set_option autoImplicit false
namespace ManySpend.ProgBad
open HonestCall HonestCall.Rev2 HonestCall.RevPublic ManySpend.CampaignSplice ManySpend.ReadShape

variable {Public Request Publication Q A Ctx : Type}

theorem pb_iff (k : Nat) (aux : List (Aux Q A)) :
    ProgrammingBad k aux ↔ DroppedPatch k aux ∨ ForeignPatchRead k aux := Iff.rfl

/-- Reads by a simulator phase are at shared points. -/
def SimShared (shared : Q → Prop) (o : Origin) (q : Q) : Prop :=
  ∀ i ph, o = .simulator i ph → shared q

theorem lift_reads (origin : Origin) {T : Type} (p : Program Q A T) :
    ReadsOnly (fun o _ => o = origin)
      (embed (lift origin p) : PTrace Public Request Publication Q A Ctx T) := by
  induction p with
  | done t => trivial
  | ask q next ih => exact ⟨rfl, fun a => ih a⟩

variable {Secrets Witness Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)
variable (shared : Q → Prop)

theorem real_checked_reads (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request)
    (st : Store) (ss : SimStore) :
    ReadsOnly (SimShared shared) (pcheckedCall RP .real d i c r st ss) := by
  show ReadsOnly _ (embed (checkedCall RP.base .real d i c r st ss))
  unfold checkedCall
  dsimp only [embed, ReadsOnly]
  split
  · dsimp only [embed, ReadsOnly]
    rw [embed_bind]
    apply bind_reads
    · unfold phaseCall
      dsimp only [embed, ReadsOnly]
      rw [embed_bind]
      apply bind_reads
      · exact mono _ _ _ (lift_reads _ _) (fun o q h i' ph e => by subst h; cases e)
      · intro z
        dsimp only [embed, ReadsOnly]
        exact mono _ _ _ (lift_reads _ _) (fun o q h i' ph e => by subst h; cases e)
    · intro z; trivial
  · trivial

variable [DecidableEq Q] [DecidableEq A]
variable (simSafe : ∀ family i c r ss sc cc, RP.base.allowed c r →
  SafePatches shared (simPhaseCall RP i c r (RP.base.publicOf family c r) ss sc cc))
variable (simReads : ∀ family i c r ss sc cc, RP.base.allowed c r →
  ReadsOnly (fun _ q => shared q) (simPhaseCall RP i c r (RP.base.publicOf family c r) ss sc cc))

include simReads in
theorem any_checked_reads (world : World) (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request)
    (st : Store) (ss : SimStore) :
    ReadsOnly (SimShared shared) (pcheckedCall RP world d i c r st ss) := by
  cases world with
  | real => exact real_checked_reads RP shared d i c r st ss
  | simulated =>
    unfold pcheckedCall
    dsimp only [ReadsOnly]
    split
    · rename_i allowed
      exact bind_reads _ _ _ (mono _ _ _ (simReads d.family i c r ss (d.simSamplerCoins i)
        (d.simCodeCoins i) (allowed_of_check RP c r allowed)) (fun _ _ hq _ _ _ => hq)) (fun _ => trivial)
    · trivial

theorem external_sim_reads (origin : Origin) (ho : ∀ i ph, origin ≠ .simulator i ph)
    {T : Type} (p : Program Q A T) (st : Store) (ss : SimStore) :
    ReadsOnly (SimShared shared)
      (embed (external RP.base origin p st ss) : PTrace Public Request Publication Q A Ctx _) :=
  mono _ _ _ (external_reads RP origin p st ss) (fun o _ h i ph e => absurd (h ▸ e) (ho i ph))

include simReads in
theorem any_campaign_reads (mode : Nat → World) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, ReadsOnly (SimShared shared) (pscheduled RP E mode d C c st ss i j o) := by
  induction C with
  | stop b => intros; trivial
  | ask q next ih =>
    intro c st ss i j o
    exact ⟨fun i' ph e => (by cases e), fun a => ih a _ _ _ _ _ _⟩
  | call r deliver next ih =>
    intro c st ss i j o
    apply bind_reads
    · exact any_checked_reads RP shared simReads _ d i c r st ss
    · intro z; exact ih _ _ _ _ _ _ _
  | prove x w next ih =>
    intro c st ss i j o
    apply bind_reads
    · exact external_sim_reads RP shared (.ownProver o) (fun _ _ e => by cases e) _ _ _
    · intro z; exact ih _ _ _ _ _ _ _
  | submit code next ih =>
    intro c st ss i j o
    apply bind_reads
    · exact external_sim_reads RP shared .requester (fun _ _ e => by cases e) _ _ _
    · intro z
      apply bind_reads
      · exact external_sim_reads RP shared (.verifier j) (fun _ _ e => by cases e) _ _ _
      · intro v; exact ih _ _ _ _ _ _ _
  | advance proposed next ih =>
    intro c st ss i j o; exact ih _ _ _ _ _ _

include simSafe simReads in
/-- For ANY mode schedule: a read made by a simulator phase is never answered
from a patch (in particular never from its own patch). -/
theorem sim_read_never_patched (mode : Nat → World) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) :
    ∀ o q own, Aux.patchedRead o q own ∈ auxOf (canonicalExecution RP E mode c C d).journal →
      ∀ i ph, o ≠ .simulator i ph := by
  intro o q own hm i ph ho
  unfold canonicalExecution at hm
  have safe := coalesce_safe shared _
    (safe_allowed_campaign RP shared simSafe E mode d C c RP.base.initial RP.base.simInitial 0 0 0)
  have reads := coalesce_reads _ _
    (any_campaign_reads RP E shared simReads mode d C c RP.base.initial RP.base.simInitial 0 0 0)
  have h1 := shared_no_patchedRead shared d.oracle _ safe OracleState.empty (empty_unpatched _) o q own hm
  obtain ⟨a, ha⟩ := patchedRead_has_read d.oracle _ OracleState.empty o q own hm
  exact h1 (run_reads _ _ reads d.oracle OracleState.empty o q a ha i ph ho)

theorem allsim_cutoff : (fun _ : Nat => World.simulated) = cutoff 0 := by
  funext i
  simp [cutoff]

include simSafe simReads in
/-- All-simulated run: no call phase reads a patch, so ForeignPatchRead is
impossible and ProgrammingBad coincides with DroppedPatch. -/
theorem allsim_no_foreign (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) (k : Nat) :
    ¬ ForeignPatchRead k (auxOf (canonicalExecution RP E (fun _ => .simulated) c C d).journal) := by
  rintro ⟨origin, q, owner, hm, hcases⟩
  rw [allsim_cutoff] at hm
  have hn := cutoff_no_phase_patched RP E shared simSafe simReads 0 d C c origin q owner hm
  rcases hcases with ⟨hk, _⟩ | ⟨_, j, hj, _⟩
  · rw [hn] at hk; cases hk
  · rw [hn] at hj; cases hj

include simSafe simReads in
theorem allsim_pb_iff_dropped (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) (k : Nat) :
    ProgrammingBad k (auxOf (canonicalExecution RP E (fun _ => .simulated) c C d).journal) ↔
      DroppedPatch k (auxOf (canonicalExecution RP E (fun _ => .simulated) c C d).journal) :=
  ⟨fun h => h.resolve_right (allsim_no_foreign RP E shared simSafe simReads d C c k), Or.inl⟩

include simSafe simReads in
/-- The same for every cutoff hybrid. -/
theorem cutoff_pb_iff_dropped (m : Nat) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) (k : Nat) :
    ProgrammingBad k (auxOf (canonicalExecution RP E (cutoff m) c C d).journal) ↔
      DroppedPatch k (auxOf (canonicalExecution RP E (cutoff m) c C d).journal) := by
  refine ⟨fun h => h.resolve_right ?_, Or.inl⟩
  rintro ⟨origin, q, owner, hm, hcases⟩
  have hn := cutoff_no_phase_patched RP E shared simSafe simReads m d C c origin q owner hm
  rcases hcases with ⟨hk, _⟩ | ⟨_, j, hj, _⟩
  · rw [hn] at hk; cases hk
  · rw [hn] at hj; cases hj

end ManySpend.ProgBad
#print axioms ManySpend.ProgBad.pb_iff
#print axioms ManySpend.ProgBad.sim_read_never_patched
#print axioms ManySpend.ProgBad.allsim_no_foreign
#print axioms ManySpend.ProgBad.allsim_pb_iff_dropped
#print axioms ManySpend.ProgBad.cutoff_pb_iff_dropped
