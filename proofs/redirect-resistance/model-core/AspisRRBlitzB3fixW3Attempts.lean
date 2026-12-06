import AspisRRBlitzB3fixW3History

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option pp.maxSteps 20
namespace AspisRR.BlitzB3fix.W3Attempts
open HonestCall HonestCall.Rev2 AspisRR.RealHidden AspisRR.RealSimSplit AspisRR.RealSwap AspisRR.RealCoupling
open AspisRR.BlitzB3fix.Quotient AspisRR.BlitzB3fix.Forward AspisRR.BlitzB3fix.W3History
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]
attribute [local instance] Classical.propDecidable

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

theorem setCoins_self (d : Draw Secrets Q A Seed) (i : Nat) :
    setCoins d i (d.simSamplerCoins i,d.simCodeCoins i) = d := by
  unfold setCoins
  have hs : (fun m => if m = i then d.simSamplerCoins i else d.simSamplerCoins m) = d.simSamplerCoins := by
    funext m; by_cases h : m = i <;> simp [h]
  have hc : (fun m => if m = i then d.simCodeCoins i else d.simCodeCoins m) = d.simCodeCoins := by
    funext m; by_cases h : m = i <;> simp [h]
  simp only [hs,hc]

theorem call_trace_self (d : Draw Secrets Q A Seed) (i : Nat) (r : Request) (deliver : Bool)
    (next : Option (HonestCall.Reply Publication) → Campaign Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (j o : Nat) (hal : RP.base.allowed c r) :
    pscheduled RP E (fun _ => .simulated) d (.call r deliver next) c st ss i j o =
      .mark (.request i r (RP.base.publicOf d.family c r))
        (.mark (.checked i (RP.base.publicOf d.family c r) true)
          ((preTrace RP i c r (RP.base.publicOf d.family c r) ss (d.simSamplerCoins i) (d.simCodeCoins i)).bind fun w =>
            .program i w.1.2 (.mark (.replyReturned i w.1.1 deliver)
              (pscheduled RP E (fun _ => .simulated) d (next (if deliver then some w.1.1 else none))
                c st w.2 (i+1) j o)))) := by
  have hd : @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) = true := by simp [hal]
  simpa only [setCoins_self] using call_trace RP E d i (d.simSamplerCoins i,d.simCodeCoins i) r deliver next c st ss j o hd

/-- A recorded patch attempt comes from the actual reachable call, including
attempts dropped as readBefore or patchedBefore. -/
theorem patch_at_prefix (ctx : Ctx) (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) (k : Nat) (q : Q) (a : A) (out : PatchOutcome)
    (hm : Aux.patch k q a out ∈ auxOf (simJournal RP E ctx C d)) :
    ∃ h, (prefixRun RP E ctx C k d).result = .inr h ∧ RP.base.allowed h.c h.r ∧
      (q,a) ∈ ((preTrace RP k h.c h.r (RP.base.publicOf d.family h.c h.r) h.ss
        (d.simSamplerCoins k) (d.simCodeCoins k)).runFrom d.oracle (prefixRun RP E ctx C k d).final).result.1.2 := by
  change Aux.patch k q a out ∈ auxOf (fullRun RP E ctx C d).journal at hm
  rw [fullRun_split RP E ctx C d k,auxOf_append] at hm
  rcases List.mem_append.mp hm with hp | hm
  · exact False.elim (noProg_patch k d.oracle _ (pre_noProg RP E d k C ctx RP.base.initial RP.base.simInitial 0 0 0)
      OracleState.empty q a out hp)
  · cases hz : (prefixRun RP E ctx C k d).result with
    | inl b => simp only [hz,cont,PTrace.runFrom,auxOf,List.not_mem_nil] at hm
    | inr h =>
      have hm' : Aux.patch k q a out ∈ auxOf ((cont RP E d k (.inr h)).runFrom d.oracle
          (prefixRun RP E ctx C k d).final).journal := by simpa only [hz] using hm
      by_cases hal : RP.base.allowed h.c h.r
      · refine ⟨h,rfl,hal,?_⟩
        simp only [cont] at hm'
        rw [call_trace_self RP E d k h.r h.deliver h.next h.c h.st h.ss h.j h.o hal,
          mark_journal,mark_journal,runFrom_bind] at hm'
        let w := (preTrace RP k h.c h.r (RP.base.publicOf d.family h.c h.r) h.ss
          (d.simSamplerCoins k) (d.simCodeCoins k)).runFrom d.oracle (prefixRun RP E ctx C k d).final
        change Aux.patch k q a out ∈ auxOf (.inl _ :: .inl _ :: (w.journal ++
          ((PTrace.program k w.result.1.2 (PTrace.mark (.replyReturned k w.result.1.1 h.deliver)
            (pscheduled RP E (fun _ => .simulated) d (h.next (if h.deliver then some w.result.1.1 else none))
              h.c h.st w.result.2 (k+1) h.j h.o))).runFrom d.oracle w.final).journal)) at hm'
        simp only [auxOf,auxOf_append,PTrace.runFrom,auxOf_map_inr] at hm'
        rcases List.mem_append.mp hm' with hp | hm'
        · exact False.elim (noProg_patch k d.oracle _ (noProg_pre RP k k _ _ _ _ _ _) _ q a out hp)
        rcases List.mem_append.mp hm' with hp | hs
        · exact (install_patch k w.result.1.2 w.final k q a out hp).2
        · exact False.elim (noProg_patch k d.oracle _
            (noProg_psched RP E d k _ _ _ _ _ _ _ (Nat.lt_succ_self k)) _ q a out hs)
      · have hn : NoProg k (cont RP E d k (.inr h)) := by
          simp only [cont,pscheduled,pcheckedCall]
          have hd : @decide (RP.base.allowed h.c h.r) (RP.base.allowedDecidable h.c h.r) = false := by simp [hal]
          simp only [hd,if_false,PTrace.bind,NoProg]
          exact noProg_psched RP E d k _ _ _ _ _ _ _ (Nat.lt_succ_self k)
        exact False.elim (noProg_patch k d.oracle _ hn _ q a out hm')

theorem ownersLt_patch {R : Type} (m : Nat) (H : Q → A) (T : PTrace Public Request Publication Q A Ctx R) :
    OwnersLt m T → ∀ s k q a out, Aux.patch k q a out ∈ auxOf (T.runFrom H s).journal → k < m := by
  induction T with
  | done r => intro ht s k q a out hm; simp [PTrace.runFrom,auxOf] at hm
  | mark e next ih => exact ih
  | read o q next ih =>
    intro ht s k q' a out hm
    rw [runFrom_read_eq,auxOf,auxOf_append] at hm
    rcases List.mem_append.mp hm with hm | hm
    · cases hp : findPatch s.patches q <;> simp [hitList,hp,auxOf] at hm
    · exact ih _ (ht _) _ k q' a out hm
  | program i p next ih =>
    intro ht s k q a out hm
    simp only [PTrace.runFrom,auxOf_append,auxOf_map_inr] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact (install_patch i p s k q a out hm).1 ▸ ht.1
    · exact ih ht.2 _ k q a out hm

/-- Attempted patch owners, not just installed-patch reads, are bounded by the
actual request count. The campaign chooses every honest request. -/
theorem attempt_owner_lt (d : Draw Secrets Q A Seed) (H : Q → A)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o s k q a out,
      Aux.patch k q a out ∈ auxOf ((pscheduled RP E (fun _ => .simulated) d C c st ss i j o).runFrom H s).journal →
      k < i + requestCount (entries ((pscheduled RP E (fun _ => .simulated) d C c st ss i j o).runFrom H s).journal) := by
  induction C with
  | stop b => intro c st ss i j o s k q a out hm; simp [pscheduled,PTrace.runFrom,auxOf] at hm
  | ask q0 next ih =>
    intro c st ss i j o s k q a out hm
    simp only [pscheduled,runFrom_read_eq,auxOf,auxOf_append,entries_inl,entries_append,entries_hitList,
      List.nil_append,requestCount_read] at hm ⊢
    rcases List.mem_append.mp hm with hm | hm
    · cases hp : findPatch s.patches q0 <;> simp [hitList,hp,auxOf] at hm
    · exact ih _ _ _ _ i j o _ k q a out hm
  | call r deliver next ih =>
    intro c st ss i j o s k q a out hm
    simp only [pscheduled,runFrom_bind,mark_journal,auxOf_append,auxOf,entries_append,entries_inl,
      requestCount_append,requestCount_event] at hm ⊢
    have hc := pchecked_rc RP d i c r st ss H s
    rcases List.mem_append.mp hm with hm | hm
    · have hk := ownersLt_patch (i+1) H _ (ownersLt_pchecked RP (i+1) i (Nat.lt_succ_self i) d c r st ss) s k q a out hm
      omega
    · have hk := ih _ _ _ _ (i+1) j o _ k q a out hm
      omega
  | prove x w next ih =>
    intro c st ss i j o s k q a out hm
    simp only [pscheduled,runFrom_bind,mark_journal,auxOf_append,auxOf,entries_append,entries_inl,
      requestCount_append,requestCount_event] at hm ⊢
    rcases List.mem_append.mp hm with hm | hm
    · exact False.elim (noProg_patch k H _ (noProg_embed k _) s q a out hm)
    · have hk := ih _ _ _ _ i j (o+1) _ k q a out hm
      omega
  | submit code next ih =>
    intro c st ss i j o s k q a out hm
    simp only [pscheduled,runFrom_bind,mark_journal,auxOf_append,auxOf,entries_append,entries_inl,
      requestCount_append,requestCount_event] at hm ⊢
    rcases List.mem_append.mp hm with hm | hm
    · exact False.elim (noProg_patch k H _ (noProg_embed k _) s q a out hm)
    rcases List.mem_append.mp hm with hm | hm
    · exact False.elim (noProg_patch k H _ (noProg_embed k _) _ q a out hm)
    · have hk := ih _ _ _ _ i (j+1) o _ k q a out hm
      omega
  | advance proposed next ih =>
    intro c st ss i j o s k q a out hm
    simp only [pscheduled,mark_journal,auxOf,entries_inl,requestCount_event] at hm ⊢
    simpa only [Nat.zero_add] using ih _ _ _ _ _ _ _ _ _ _ _ hm

/-- One actual later ordinal is charged against its entire prior simulator-read
list, independent of which earlier call supplied the read. -/
theorem attempt_forward (ctx : Ctx) (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) (zero : Seed × Seed) (j k S : Nat) (ph : Phase) (q : Q) (a : A) (out : PatchOutcome)
    (hk : k < j) (ha : Aux.patch j q a out ∈ auxOf (simJournal RP E ctx C d))
    (hr : (q,.simulator k ph) ∈ (fullRun RP E ctx C d).final.reads)
    (hb : readsFrom (entries (simJournal RP E ctx C d)) simSide ≤ S) :
    forwardHitAt RP E ctx C zero j (priorSimList RP E ctx C j S) d := by
  obtain ⟨h,hz,hal,hp⟩ := patch_at_prefix RP E ctx C d j q a out ha
  have hm := priorSimList_mem RP E ctx C d zero j S q k ph (earlier_read_prefix RP E ctx C d j k ph q hk hr) hb
  simp only [forwardHitAt,hz]
  exact ⟨hal,(q,a),hp,hm⟩

#check @patch_at_prefix
#check @attempt_owner_lt
#check @attempt_forward
#print axioms patch_at_prefix
#print axioms attempt_owner_lt
#print axioms attempt_forward
end AspisRR.BlitzB3fix.W3Attempts
