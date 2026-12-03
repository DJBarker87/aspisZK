import RplPremStructural

noncomputable section
open Classical HonestCall HonestCall.Rev2
namespace ManySpend.RplPrem
variable {Q A R Public Request Publication Ctx : Type}
/-- Every branch has at most this many oracle reads, counting multiplicity. -/
def ReadsBound : Nat → Program Q A R → Prop
  | _, .done _ => True
  | n, .ask _ next => ∃ m, m + 1 ≤ n ∧ ∀ a, ReadsBound m (next a)

theorem readsBound_mono (p : Program Q A R) {m n : Nat} (hle : m ≤ n)
    (h : ReadsBound m p) : ReadsBound n p := by
  cases p with
  | done _ => trivial
  | ask q next => obtain ⟨k,hk,ha⟩ := h; exact ⟨k,hk.trans hle,ha⟩

theorem readsBound_journal [DecidableEq Q] (p : Program Q A R) (n : Nat)
    (h : ReadsBound n p) (o : Origin) (H : Q → A) (s : OracleState Q A) :
    (entries ((plift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) o p).runFrom H s).journal).length ≤ n := by
  induction p generalizing n s with
  | done _ => exact Nat.zero_le _
  | ask q next ih =>
    obtain ⟨m,hm,ha⟩ := h
    have ht := ih (effective s.patches H q) m (ha _) {s with reads := (q,o)::s.reads}
    simp only [plift] at ht
    simp only [plift, HonestCall.lift, embed, PTrace.runFrom, entries_inl,
      entries_append, List.length_cons, List.length_append]
    cases hp : findPatch s.patches q <;> simp only [entries_nil, entries_inr,
      List.length_nil, Nat.zero_add] <;> omega
end ManySpend.RplPrem
end

noncomputable section
open Classical
namespace ManySpend.RplPrem
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)




open HonestCall HonestCall.Rev2
open PTOP.AspisPrivacyCertificate62

variable (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)

variable (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)

variable (family : Nat → Witness F) (policy : Request → Prop)
  (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
  (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
  (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
  (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)

set_option hygiene false in
local notation "RP" => ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges


open ManySpend.PublicProvider
open PTOP.ComposeFactor33P


open ManySpend.Rpl


theorem treeTasks_length (pub : PVSim.Causal.Publication) :
    (treeTasks pub).length = pub.openings.length * 54 := by
  have hl : (leafTasks pub).length = pub.openings.length * 3 := by
    apply flatMap_const_lengthX
    intro q
    simp
  have hn (level : Nat) : (levelTasks pub level).length = pub.openings.length * 3 := by
    apply flatMap_const_lengthX
    intro q
    simp
  rw [treeTasks, List.length_append, hl,
    flatMap_const_lengthX _ _ _ (fun l => hn (l+1)), List.length_range]
  simp only [treeHeightX]
  omega

theorem readTasks_bound {R : Type} (tasks : List Task)
    (next : TreeReader → Program Bytes State R) (n : Nat)
    (hn : ∀ tr, ReadsBound n (next tr)) :
    ∀ tr, ReadsBound (tasks.length + n) ((readTasks tasks tr).bind next) := by
  induction tasks with
  | nil => intro tr; simpa only [List.length_nil, Nat.zero_add, readTasks, Program.bind] using hn tr
  | cons task rest ih =>
    intro tr
    exact ⟨rest.length+n, by simp, fun a => ih (setLabel tr task.target a)⟩

theorem attemptDraw_opening_count (v : PublicView) (pc : PC50) (dig : State) (k : Nat)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id k seed = .inr (some (pub,replay))) :
    pub.openings.length = 22 := by
  unfold attemptDraw at h
  obtain ⟨_, fields, he⟩ := SimFresh.render_published _ _ _ _ _ _ _ (pub,replay) h
  have hp := congrArg Prod.fst he
  dsimp only at hp
  rw [hp]
  exact (pubOf50_shapeX g (canonicalRep22 base words tower) ext _ _ _).1

theorem callDraw_opening_count (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j,pub,replay))) :
    pub.openings.length = 22 := by
  unfold callDraw callOutcome at h
  cases ho : runRetry (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id) retry31 PTOP.CallLawPivot.K 0 tape with
  | none => rw [ho] at h; simp [modelOutput31] at h
  | some r =>
    obtain ⟨i,out⟩ := r
    rw [ho] at h
    have hstep := SimFresh.runRetry_at _ _ _ _ _ i out ho
    rw [Nat.zero_add] at hstep
    cases out with
    | inl tag => simp [modelOutput31] at h
    | inr op =>
      cases op with
      | none => simp [modelOutput31] at h
      | some o =>
        obtain ⟨p,log⟩ := o
        simp only [modelOutput31, Sum.inr.injEq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hij,hpub,hlog⟩ := h
        subst j pub replay
        exact attemptDraw_opening_count pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 v pc dig i.val (tape i) p log hstep


theorem adapter_read_bound (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State) :
    ReadsBound 1188 (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 serialize variant available x st pc tape dig) := by
  unfold adapterProgram
  dsimp only
  split
  · rename_i i pub replay hp
    have hcount := callDraw_opening_count pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant available x st) pc dig tape i pub replay hp
    have hlen : (treeTasks pub).length + 0 = 1188 := by rw [treeTasks_length, hcount]
    rw [← hlen]
    apply readTasks_bound
    intro tr
    trivial
  · trivial

/-- RP_L actually uses at most 1189 reads: 66 leaves + 17*66 nodes + anchor.
The requested 1252 is therefore a conservative PER-CALL envelope. -/
theorem hReads_per_call (i : Nat) (c : Unit) (r : Request) (x : AspisRR.Public)
    (sample : SS pivot g base words layout tower ext terminal queryPoint foldPoint) (st : WalletStore)
    (seed : S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    ReadsBound 1252 ((ManySpend.Rpl.phases pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 serialize variant available).code i c r x sample st seed) := by
  exact ⟨1188, by omega, fun dig => adapter_read_bound pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 serialize variant available x st sample.1 sample.2 dig⟩

end Simulator
end ManySpend.RplPrem
end
#print axioms ManySpend.RplPrem.readsBound_journal
#print axioms ManySpend.RplPrem.treeTasks_length
#print axioms ManySpend.RplPrem.callDraw_opening_count
#print axioms ManySpend.RplPrem.hReads_per_call
