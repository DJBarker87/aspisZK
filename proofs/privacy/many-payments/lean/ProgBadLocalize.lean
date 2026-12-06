import ProgrammedCanonicalLocalization
import ProgrammedInstallClean
import ProgrammedAllowedSafeCampaign
import ProgrammedRealDiagnostics

/-! Localization of every ProgrammingBad diagnostic of a cutoff hybrid to the
installation step of ONE simulated call. Generic in the provider: no
probability, no freshness and no instance property is assumed here.

* A dropped-patch record of owner `j` lies in call `j`'s own simulated phase,
  run from the oracle state reached by the seek to ordinal `j`.
* In a cutoff hybrid no call phase ever reads a patched point, provided the
  allowed simulated phases read only `shared` points and never patch them. -/
set_option autoImplicit false
namespace ManySpend.ProgBad
open HonestCall HonestCall.Rev2 HonestCall.RevPublic ManySpend.CampaignSplice
open ManySpend.CanonicalLocalization ManySpend.ReadShape

variable {Public Request Publication Q A Ctx R S : Type}

/-- Every programming node of the trace has an owner satisfying `P`. -/
def OwnersIn (P : Nat → Prop) : PTrace Public Request Publication Q A Ctx R → Prop
  | .done _ => True
  | .read _ _ next => ∀ a, OwnersIn P (next a)
  | .mark _ next => OwnersIn P next
  | .program i _ next => P i ∧ OwnersIn P next

theorem ownersIn_mono (P U : Nat → Prop) (h : ∀ i, P i → U i)
    (T : PTrace Public Request Publication Q A Ctx R) (hT : OwnersIn P T) : OwnersIn U T := by
  induction T with
  | done r => trivial
  | read o q next ih => exact fun a => ih a (hT a)
  | mark e next ih => exact ih hT
  | program i p next ih => exact ⟨h i hT.1, ih hT.2⟩

theorem ownersIn_bind (P : Nat → Prop) (T : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S)
    (hT : OwnersIn P T) (hf : ∀ r, OwnersIn P (f r)) : OwnersIn P (T.bind f) := by
  induction T with
  | done r => exact hf r
  | read o q next ih => exact fun a => ih a (hT a)
  | mark e next ih => exact ih hT
  | program i p next ih => exact ⟨hT.1, ih hT.2⟩

theorem ownersIn_embed (P : Nat → Prop) (T : Trace Public Request Publication Q A Ctx R) :
    OwnersIn P (embed T) := by
  induction T with
  | done r => trivial
  | read o q next ih => exact fun a => ih a
  | mark e next ih => exact ih

theorem ownersIn_coalesce [DecidableEq Q] [DecidableEq A] (P : Nat → Prop)
    (T : PTrace Public Request Publication Q A Ctx R) (h : OwnersIn P T) :
    OwnersIn P (coalesce T) := by
  induction T with
  | done r => trivial
  | read o q next ih => exact fun a => ih a (h a)
  | mark e next ih => exact ih h
  | program i p next ih => exact ⟨h.1, ih h.2⟩

theorem install_patch_owner [DecidableEq Q] (owner : Nat) (p : Patch Q A) (s : OracleState Q A) :
    ∀ e ∈ (install owner p s).2, ∃ q a out, e = Aux.patch owner q a out := by
  induction p generalizing s with
  | nil => intro e he; simp [install] at he
  | cons z zs ih =>
    cases z with
    | mk v b =>
      intro e he
      simp only [install, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨_, _, _, rfl⟩
      · exact ih _ e he

/-- Every patch record of a run has an owner of one of the trace's nodes. -/
theorem run_patch_owner [DecidableEq Q] (P : Nat → Prop) (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) (hT : OwnersIn P T) (s : OracleState Q A) :
    ∀ owner q a out, Aux.patch owner q a out ∈ auxOf (T.runFrom H s).journal → P owner := by
  induction T generalizing s with
  | done r => intro owner q a out h; simp [PTrace.runFrom, auxOf] at h
  | read o q next ih =>
    intro owner v b out h
    cases hp : findPatch s.patches q with
    | none =>
      simp only [PTrace.runFrom, hp, List.nil_append, auxOf] at h
      exact ih _ (hT _) _ owner v b out h
    | some p =>
      simp only [PTrace.runFrom, hp, List.singleton_append, auxOf, List.mem_cons] at h
      rcases h with eq | h
      · cases eq
      · exact ih _ (hT _) _ owner v b out h
  | mark e next ih => intro owner q a out h; exact ih hT s owner q a out h
  | program i p next ih =>
    intro owner q a out h
    simp only [PTrace.runFrom, aux_append, aux_map_inr, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨q', a', out', eq⟩ := install_patch_owner i p s _ h
      cases eq
      exact hT.1
    · exact ih hT.2 _ owner q a out h

/-- A trace with no programming node, run from a patch-free state, never
answers from a patch and leaves the state patch-free. -/
theorem run_noProgram [DecidableEq Q] (H : Q → A) (T : PTrace Public Request Publication Q A Ctx R)
    (hT : OwnersIn (fun _ => False) T) (s : OracleState Q A) (hs : s.patches = []) :
    (T.runFrom H s).final.patches = [] ∧
      ∀ o q own, Aux.patchedRead o q own ∉ auxOf (T.runFrom H s).journal := by
  induction T generalizing s with
  | done r => exact ⟨hs, by simp [PTrace.runFrom, auxOf]⟩
  | read o q next ih =>
    have hp : findPatch s.patches q = none := by rw [hs]; rfl
    obtain ⟨h1, h2⟩ := ih (effective s.patches H q) (hT _) {s with reads := (q,o) :: s.reads} hs
    refine ⟨by simpa only [PTrace.runFrom] using h1, ?_⟩
    intro o' q' own hm
    simp only [PTrace.runFrom, hp, List.nil_append, auxOf] at hm
    exact h2 o' q' own hm
  | mark e next ih => exact ih hT s hs
  | program i p next ih => exact hT.1.elim

variable {Secrets Witness Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

theorem checked_owners (world : World) (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx)
    (r : Request) (st : Store) (ss : SimStore) :
    OwnersIn (fun o => o = i) (pcheckedCall RP world d i c r st ss) := by
  cases world with
  | real => exact ownersIn_embed _ _
  | simulated =>
    unfold pcheckedCall
    dsimp only [OwnersIn]
    split
    · dsimp only [OwnersIn]
      apply ownersIn_bind
      · unfold simPhaseCall
        dsimp only [OwnersIn]
        apply ownersIn_bind
        · exact ownersIn_embed _ _
        · intro z
          dsimp only [OwnersIn]
          apply ownersIn_bind
          · exact ownersIn_embed _ _
          · intro w
            exact ⟨rfl, trivial⟩
      · intro z; trivial
    · trivial

theorem checked_mark (world : World) (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx)
    (r : Request) (st : Store) (ss : SimStore) :
    ∃ T, pcheckedCall RP world d i c r st ss = .mark (.request i r (RP.base.publicOf d.family c r)) T := by
  cases world <;> exact ⟨_, rfl⟩

/-- Calls of the campaign from counter `i` on own only ordinals `≥ i`. -/
theorem campaign_owners (mode : Nat → World) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, OwnersIn (fun k => i ≤ k) (pscheduled RP E mode d C c st ss i j o) := by
  induction C with
  | stop b => intros; trivial
  | ask q next ih => intro c st ss i j o; exact fun a => ih a _ _ _ _ _ _
  | call r deliver next ih =>
    intro c st ss i j o
    apply ownersIn_bind
    · exact ownersIn_mono _ _ (fun k h => le_of_eq (Eq.symm h)) _ (checked_owners RP _ _ _ _ _ _ _)
    · intro z
      dsimp only [OwnersIn]
      exact ownersIn_mono _ _ (fun k h => Nat.le_of_succ_le h) _ (ih _ _ _ _ _ _ _)
  | prove x w next ih =>
    intro c st ss i j o
    apply ownersIn_bind
    · exact ownersIn_embed _ _
    · intro z; dsimp only [OwnersIn]; exact ih _ _ _ _ _ _ _
  | submit code next ih =>
    intro c st ss i j o
    apply ownersIn_bind
    · exact ownersIn_embed _ _
    · intro z
      apply ownersIn_bind
      · exact ownersIn_embed _ _
      · intro v; dsimp only [OwnersIn]; exact ih _ _ _ _ _ _ _
  | advance proposed next ih =>
    intro c st ss i j o; exact ih _ _ _ _ _ _

/-- The seek to ordinal `k` never runs call `k`. -/
theorem seek_owners (mode : Nat → World) (k : Nat) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, OwnersIn (fun o => o ≠ k) (seek RP E mode k d C c st ss i j o) := by
  induction C with
  | stop b => intros; trivial
  | ask q next ih => intro c st ss i j o; exact fun a => ih a _ _ _ _ _ _
  | call r deliver next ih =>
    intro c st ss i j o
    by_cases h : i = k
    · simp only [seek, if_pos h]; trivial
    · simp only [seek, if_neg h]
      apply ownersIn_bind
      · exact ownersIn_mono _ _ (fun o ho heq => h ((Eq.symm ho).trans heq)) _ (checked_owners RP _ _ _ _ _ _ _)
      · intro z; dsimp only [OwnersIn]; exact ih _ _ _ _ _ _ _
  | prove x w next ih =>
    intro c st ss i j o
    simp only [seek]
    apply ownersIn_bind
    · exact ownersIn_embed _ _
    · intro z; dsimp only [OwnersIn]; exact ih _ _ _ _ _ _ _
  | submit code next ih =>
    intro c st ss i j o
    simp only [seek]
    apply ownersIn_bind
    · exact ownersIn_embed _ _
    · intro z
      apply ownersIn_bind
      · exact ownersIn_embed _ _
      · intro v; dsimp only [OwnersIn]; exact ih _ _ _ _ _ _ _
  | advance proposed next ih =>
    intro c st ss i j o; simp only [seek]; dsimp only [OwnersIn]; exact ih _ _ _ _ _ _

/-- Before the cut, a seek whose earlier ordinals are all real programs nothing. -/
theorem seek_real_noProgram (mode : Nat → World) (k : Nat) (d : Draw Secrets Q A Seed)
    (hm : ∀ i, i < k → mode i = .real) (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, i ≤ k → OwnersIn (fun _ => False) (seek RP E mode k d C c st ss i j o) := by
  induction C with
  | stop b => intros; trivial
  | ask q next ih => intro c st ss i j o hi; exact fun a => ih a _ _ _ _ _ _ hi
  | call r deliver next ih =>
    intro c st ss i j o hi
    by_cases h : i = k
    · simp only [seek, if_pos h]; trivial
    · have hlt : i < k := by omega
      simp only [seek, if_neg h, hm i hlt]
      apply ownersIn_bind
      · exact ownersIn_embed _ _
      · intro z; dsimp only [OwnersIn]; exact ih _ _ _ _ _ _ _ (by omega)
  | prove x w next ih =>
    intro c st ss i j o hi
    simp only [seek]
    apply ownersIn_bind
    · exact ownersIn_embed _ _
    · intro z; dsimp only [OwnersIn]; exact ih _ _ _ _ _ _ _ hi
  | submit code next ih =>
    intro c st ss i j o hi
    simp only [seek]
    apply ownersIn_bind
    · exact ownersIn_embed _ _
    · intro z
      apply ownersIn_bind
      · exact ownersIn_embed _ _
      · intro v; dsimp only [OwnersIn]; exact ih _ _ _ _ _ _ _ hi
  | advance proposed next ih =>
    intro c st ss i j o hi; simp only [seek]; dsimp only [OwnersIn]; exact ih _ _ _ _ _ _ hi

/-- The ordinal reported by a selected cut is the requested one. -/
def CutOrdinalIs (k : Nat) :
    CutT (Public := Public) (Witness := Witness) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx) (Store := Store) (SimStore := SimStore) → Prop
  | .finished _ => True
  | .selected _ _ _ _ _ _ i _ _ => i = k

theorem seek_selected_ordinal [DecidableEq Q] (mode : Nat → World) (k : Nat) (d : Draw Secrets Q A Seed)
    (H : Q → A) (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o (s : OracleState Q A),
      CutOrdinalIs k ((seek RP E mode k d C c st ss i j o).runFrom H s).result := by
  induction C with
  | stop b => intros; trivial
  | ask q next ih =>
    intro c st ss i j o s
    simp only [seek, PTrace.runFrom]
    exact ih _ _ _ _ _ _ _ _
  | call r deliver next ih =>
    intro c st ss i j o s
    by_cases h : i = k
    · simp only [seek, if_pos h, PTrace.runFrom, CutOrdinalIs]; exact h
    · simp only [seek, if_neg h, runFrom_bind, PTrace.runFrom]
      exact ih _ _ _ _ _ _ _ _
  | prove x w next ih =>
    intro c st ss i j o s
    simp only [seek, runFrom_bind, PTrace.runFrom]
    exact ih _ _ _ _ _ _ _ _
  | submit code next ih =>
    intro c st ss i j o s
    simp only [seek, runFrom_bind, PTrace.runFrom]
    exact ih _ _ _ _ _ _ _ _
  | advance proposed next ih =>
    intro c st ss i j o s
    simp only [seek, PTrace.runFrom]
    exact ih _ _ _ _ _ _ _

variable [DecidableEq Q] [DecidableEq A]

/-- A dropped-patch (or any patch) record of owner `j` in the canonical journal
lies in the run of call `j` itself, started from the state reached by the seek. -/
theorem patch_localize (mode : Nat → World) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx)
    (owner : Nat) (q : Q) (a : A) (out : PatchOutcome)
    (hm : Aux.patch owner q a out ∈ auxOf (canonicalExecution RP E mode c C d).journal) :
    ∃ c' r dl nx st ss j o,
      ((seek RP E mode owner d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom
        d.oracle OracleState.empty).result = .selected c' r dl nx st ss owner j o ∧
      Aux.patch owner q a out ∈ auxOf ((coalesce (pcheckedCall RP (mode owner) d owner c' r st ss)).runFrom
        d.oracle ((seek RP E mode owner d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom
          d.oracle OracleState.empty).final).journal := by
  unfold canonicalExecution at hm
  rw [← seek_resume RP E mode owner d C c RP.base.initial RP.base.simInitial 0 0 0, bind_run] at hm
  simp only [aux_append, List.mem_append] at hm
  have hord := seek_selected_ordinal RP E mode owner d d.oracle C c RP.base.initial RP.base.simInitial
    0 0 0 OracleState.empty
  rcases hm with hm | hm
  · exact False.elim (run_patch_owner _ d.oracle _
      (ownersIn_coalesce _ _ (seek_owners RP E mode owner d C c _ _ 0 0 0)) _ owner q a out hm rfl)
  · generalize (seek RP E mode owner d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom
      d.oracle OracleState.empty = f at hm hord ⊢
    cases hr : f.result with
    | finished z =>
      rw [hr] at hm
      simp [resume, coalesce, PTrace.runFrom, auxOf] at hm
    | selected c' r dl nx st ss i j o =>
      rw [hr] at hm hord
      simp only [CutOrdinalIs] at hord
      rw [hord] at hm
      simp only [resume, bind_run, aux_append, List.mem_append] at hm
      rcases hm with hm | hm
      · exact ⟨c', r, dl, nx, st, ss, j, o, by rw [hord], hm⟩
      · simp only [coalesce, PTrace.runFrom, auxOf] at hm
        have := run_patch_owner _ d.oracle _
          (ownersIn_coalesce _ _ (campaign_owners RP E mode d _ c' _ _ (owner+1) j o)) _ owner q a out hm
        omega

/-- A patch record in a checked call's run comes from its allowed simulated phase. -/
theorem checked_patch (world : World) (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx)
    (r : Request) (st : Store) (ss : SimStore) (H : Q → A) (s : OracleState Q A)
    (owner : Nat) (q : Q) (a : A) (out : PatchOutcome)
    (hm : Aux.patch owner q a out ∈ auxOf ((coalesce (pcheckedCall RP world d i c r st ss)).runFrom H s).journal) :
    world = .simulated ∧ RP.base.allowed c r ∧
      Aux.patch owner q a out ∈ auxOf ((coalesce (simPhaseCall RP i c r (RP.base.publicOf d.family c r) ss
        (d.simSamplerCoins i) (d.simCodeCoins i))).runFrom H s).journal := by
  cases world with
  | real =>
    exact False.elim (run_patch_owner (fun _ => False) H _
      (ownersIn_coalesce _ _ (ownersIn_embed _ _)) s owner q a out hm)
  | simulated =>
    simp only [pcheckedCall] at hm
    split at hm
    · rename_i allowed
      refine ⟨rfl, allowed_of_check RP c r allowed, ?_⟩
      simp only [coalesce, PTrace.runFrom, auxOf, coalesce_bind, runFrom_bind, aux_append,
        List.mem_append] at hm
      simpa [coalesce, PTrace.runFrom, auxOf] using hm
    · simp [coalesce, PTrace.runFrom, auxOf] at hm

theorem selected_request_entry (mode : Nat → World) (k : Nat) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c c' : Ctx) (r : Request) (dl : Bool)
    (nx : Option (Reply Publication) → Campaign Public Witness Request Publication Q A Ctx)
    (st : Store) (ss : SimStore) (j o : Nat)
    (reached : ((seek RP E mode k d C c RP.base.initial RP.base.simInitial
      0 0 0).runFrom d.oracle OracleState.empty).result = .selected c' r dl nx st ss k j o) :
    Entry.event (.request k r (RP.base.publicOf d.family c' r)) ∈
      entries (canonicalExecution RP E mode c C d).journal := by
  unfold canonicalExecution
  rw [← seek_resume RP E mode k d C c RP.base.initial RP.base.simInitial 0 0 0, bind_run]
  simp only [entries_append]
  apply List.mem_append_right
  rw [reached]
  simp only [resume, bind_run, entries_append]
  apply List.mem_append_left
  obtain ⟨T, hT⟩ := checked_mark RP (mode k) d k c' r st ss
  rw [hT]
  simp [coalesce, PTrace.runFrom]

/-! ### No call phase reads a patch in a cutoff hybrid -/

def PhaseShared (shared : Q → Prop) (o : Origin) (q : Q) : Prop :=
  phaseOrdinal o ≠ none → shared q

theorem external_reads (origin : Origin) {T : Type} (p : Program Q A T) :
    ∀ st ss, ReadsOnly (fun o _ => o = origin)
      (embed (external RP.base origin p st ss) : PTrace Public Request Publication Q A Ctx _) := by
  induction p with
  | done t => intros; trivial
  | ask q next ih => intro st ss; exact ⟨rfl, fun a => ih a _ _⟩

theorem external_phase (shared : Q → Prop) (origin : Origin) (ho : phaseOrdinal origin = none)
    {T : Type} (p : Program Q A T) (st : Store) (ss : SimStore) :
    ReadsOnly (PhaseShared shared)
      (embed (external RP.base origin p st ss) : PTrace Public Request Publication Q A Ctx _) :=
  mono _ _ _ (external_reads RP origin p st ss) (fun o _ h hn => (hn (h ▸ ho)).elim)

variable (shared : Q → Prop)
variable (simSafe : ∀ family i c r ss sc cc, RP.base.allowed c r →
  SafePatches shared (simPhaseCall RP i c r (RP.base.publicOf family c r) ss sc cc))
variable (simReads : ∀ family i c r ss sc cc, RP.base.allowed c r →
  ReadsOnly (fun _ q => shared q) (simPhaseCall RP i c r (RP.base.publicOf family c r) ss sc cc))

include simReads in
theorem checked_sim_reads (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request)
    (st : Store) (ss : SimStore) :
    ReadsOnly (PhaseShared shared) (pcheckedCall RP .simulated d i c r st ss) := by
  unfold pcheckedCall
  dsimp only [ReadsOnly]
  split
  · rename_i allowed
    exact bind_reads _ _ _ (mono _ _ _ (simReads d.family i c r ss (d.simSamplerCoins i)
      (d.simCodeCoins i) (allowed_of_check RP c r allowed)) (fun _ _ hq _ => hq)) (fun _ => trivial)
  · trivial

include simReads in
theorem sim_campaign_reads (mode : Nat → World) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, (∀ i', i ≤ i' → mode i' = .simulated) →
      ReadsOnly (PhaseShared shared) (pscheduled RP E mode d C c st ss i j o) := by
  induction C with
  | stop b => intros; trivial
  | ask q next ih =>
    intro c st ss i j o hi
    exact ⟨fun hn => (hn rfl).elim, fun a => ih a _ _ _ _ _ _ hi⟩
  | call r deliver next ih =>
    intro c st ss i j o hi
    apply bind_reads
    · rw [hi i le_rfl]
      exact checked_sim_reads RP shared simReads d i c r st ss
    · intro z
      exact ih _ _ _ _ _ _ _ (fun i' h => hi i' (by omega))
  | prove x w next ih =>
    intro c st ss i j o hi
    apply bind_reads
    · exact external_phase RP shared (.ownProver o) rfl _ _ _
    · intro z; exact ih _ _ _ _ _ _ _ hi
  | submit code next ih =>
    intro c st ss i j o hi
    apply bind_reads
    · exact external_phase RP shared .requester rfl _ _ _
    · intro z
      apply bind_reads
      · exact external_phase RP shared (.verifier j) rfl _ _ _
      · intro v; exact ih _ _ _ _ _ _ _ hi
  | advance proposed next ih =>
    intro c st ss i j o hi; exact ih _ _ _ _ _ _ hi

include simSafe simReads in
/-- In the cutoff-`m` hybrid no read of any call phase is answered from a patch:
real phases run while no patch exists; simulated phases read only shared points,
which are never patched. -/
theorem cutoff_no_phase_patched (m : Nat) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) :
    ∀ o q own, Aux.patchedRead o q own ∈ auxOf (canonicalExecution RP E (cutoff m) c C d).journal →
      phaseOrdinal o = none := by
  intro o q own hm
  unfold canonicalExecution at hm
  rw [← seek_resume RP E (cutoff m) m d C c RP.base.initial RP.base.simInitial 0 0 0, bind_run] at hm
  simp only [aux_append, List.mem_append] at hm
  have hseek := seek_real_noProgram RP E (cutoff m) m d
    (fun i hi => by simp only [cutoff, if_pos hi]) C c RP.base.initial RP.base.simInitial 0 0 0
    (Nat.zero_le _)
  have front := run_noProgram d.oracle _ (ownersIn_coalesce _ _ hseek) OracleState.empty rfl
  have hord := seek_selected_ordinal RP E (cutoff m) m d d.oracle C c RP.base.initial RP.base.simInitial
    0 0 0 OracleState.empty
  have hfin : ((seek RP E (cutoff m) m d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom
      d.oracle OracleState.empty).final.patches = [] := by
    rw [← (coalesce_run d.oracle (seek RP E (cutoff m) m d C c RP.base.initial RP.base.simInitial
      0 0 0) OracleState.empty).2.2]
    exact front.1
  rcases hm with hm | hm
  · exact absurd hm (front.2 o q own)
  · generalize (seek RP E (cutoff m) m d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom
      d.oracle OracleState.empty = f at hm hord hfin
    have unp : Unpatched shared f.final := by
      intro q' _
      rw [hfin]
      rfl
    cases hr : f.result with
    | finished z =>
      rw [hr] at hm
      simp [resume, coalesce, PTrace.runFrom, auxOf] at hm
    | selected c' r dl nx st ss i j o' =>
      rw [hr] at hm hord
      simp only [CutOrdinalIs] at hord
      rw [hord] at hm
      have hsim : ∀ i', m ≤ i' → cutoff m i' = .simulated := by
        intro i' h
        simp only [cutoff, if_neg (show ¬ i' < m by omega)]
      have safe : SafePatches shared (coalesce (resume RP E (cutoff m) d
          (.selected c' r dl nx st ss m j o'))) := by
        apply coalesce_safe
        apply safe_bind
        · exact safe_allowed_checked RP shared simSafe _ _ _ _ _ _ _
        · intro z
          exact safe_allowed_campaign RP shared simSafe E _ _ _ _ _ _ _ _ _
      have reads : ReadsOnly (PhaseShared shared) (coalesce (resume RP E (cutoff m) d
          (.selected c' r dl nx st ss m j o'))) := by
        apply coalesce_reads
        apply bind_reads
        · rw [hsim m le_rfl]
          exact checked_sim_reads RP shared simReads d m c' r st ss
        · intro z
          exact sim_campaign_reads RP E shared simReads _ d _ c' _ _ (m+1) j o'
            (fun i' h => hsim i' (by omega))
      have h1 := shared_no_patchedRead shared d.oracle _ safe f.final unp o q own hm
      obtain ⟨a, ha⟩ := patchedRead_has_read d.oracle _ f.final o q own hm
      have h2 := run_reads _ _ reads d.oracle f.final o q a ha
      by_contra hne
      exact h1 (h2 hne)

include simSafe simReads in
/-- ProgrammingBad of any ordinal in a cutoff hybrid comes from a non-installed
patch record of some call `owner`, located in that call's own allowed simulated
phase at the seek state, and the call's request is logged. -/
theorem pb_localize (m : Nat) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) (k : Nat)
    (bad : ProgrammingBad k (auxOf (canonicalExecution RP E (cutoff m) c C d).journal)) :
    ∃ owner c' r dl nx st ss j o q a out,
      ((seek RP E (cutoff m) owner d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom
        d.oracle OracleState.empty).result = .selected c' r dl nx st ss owner j o ∧
      cutoff m owner = .simulated ∧ RP.base.allowed c' r ∧ out ≠ .installed ∧
      Aux.patch owner q a out ∈ auxOf ((coalesce (simPhaseCall RP owner c' r
        (RP.base.publicOf d.family c' r) ss (d.simSamplerCoins owner) (d.simCodeCoins owner))).runFrom
          d.oracle ((seek RP E (cutoff m) owner d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom
            d.oracle OracleState.empty).final).journal ∧
      Entry.event (.request owner r (RP.base.publicOf d.family c' r)) ∈
        entries (canonicalExecution RP E (cutoff m) c C d).journal := by
  rcases bad with ⟨owner, q, a, out, hm, hne, _⟩ | ⟨origin, q, owner, hm, hcases⟩
  · obtain ⟨c', r, dl, nx, st, ss, j, o, hsel, hpart⟩ :=
      patch_localize RP E (cutoff m) d C c owner q a out hm
    obtain ⟨hw, hal, hphase⟩ := checked_patch RP _ d owner c' r st ss _ _ owner q a out hpart
    exact ⟨owner, c', r, dl, nx, st, ss, j, o, q, a, out, hsel, hw, hal, hne, hphase,
      selected_request_entry RP E (cutoff m) owner d C c c' r dl nx st ss j o hsel⟩
  · have hn := cutoff_no_phase_patched RP E shared simSafe simReads m d C c origin q owner hm
    rcases hcases with ⟨hk, _⟩ | ⟨_, j, hj, _⟩
    · rw [hn] at hk; cases hk
    · rw [hn] at hj; cases hj

end ManySpend.ProgBad
#print axioms ManySpend.ProgBad.run_patch_owner
#print axioms ManySpend.ProgBad.patch_localize
#print axioms ManySpend.ProgBad.checked_patch
#print axioms ManySpend.ProgBad.selected_request_entry
#print axioms ManySpend.ProgBad.cutoff_no_phase_patched
#print axioms ManySpend.ProgBad.pb_localize
