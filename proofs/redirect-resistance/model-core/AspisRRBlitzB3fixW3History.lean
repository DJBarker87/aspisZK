import AspisRRBlitzB3fixW3Trace

set_option autoImplicit false
set_option pp.maxSteps 8
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace AspisRR.BlitzB3fix.W3History
open HonestCall HonestCall.Rev2 AspisRR.RealHidden AspisRR.RealSimSplit AspisRR.RealSwap AspisRR.RealCoupling
open AspisRR.BlitzB3fix.Quotient AspisRR.BlitzB3fix.Forward
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]
attribute [local instance] Classical.propDecidable

/-- Allowed origins, a syntactic invariant on every branch. -/
def Origins {R : Type} (ok : Origin → Prop) : PTrace Public Request Publication Q A Ctx R → Prop
  | .done _ => True
  | .read o _ next => ok o ∧ ∀ a, Origins ok (next a)
  | .mark _ next => Origins ok next
  | .program _ _ next => Origins ok next

theorem origins_bind {R U : Type} (ok : Origin → Prop) (T : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx U) (ht : Origins ok T)
    (hf : ∀ r, Origins ok (f r)) : Origins ok (T.bind f) := by
  induction T with
  | done r => exact hf r
  | read o q next ih => exact ⟨ht.1,fun a => ih a (ht.2 a)⟩
  | mark e next ih => exact ih ht
  | program i p next ih => exact ih ht

theorem origins_plift {R : Type} (ok : Origin → Prop) (o : Origin) (ho : ok o) (p : Program Q A R) :
    Origins ok (plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p) := by
  induction p with
  | done r => trivial
  | ask q next ih => exact ⟨ho,ih⟩

theorem origins_external {R : Type}
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (ok : Origin → Prop) (o : Origin) (ho : ok o) (p : Program Q A R) :
    ∀ st ss, Origins ok (embed (external P o p st ss)) := by
  induction p with
  | done r => intro st ss; trivial
  | ask q next ih => intro st ss; exact ⟨ho,fun a => ih a _ _⟩

def fromOrdinal (lo : Nat) : Origin → Prop
  | .simulator i _ => lo ≤ i
  | _ => True

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

theorem origins_scheduled (lo : Nat) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, lo ≤ i → Origins (fromOrdinal lo)
      (pscheduled RP E (fun _ => .simulated) d C c st ss i j o) := by
  induction C with
  | stop b => intro c st ss i j o h; trivial
  | ask q next ih => intro c st ss i j o h; exact ⟨trivial,fun a => ih a _ _ _ _ _ _ h⟩
  | call r deliver next ih =>
    intro c st ss i j o h
    simp only [pscheduled]
    refine origins_bind _ _ _ ?_ (fun z => ih _ _ _ _ _ _ _ (by omega))
    simp only [pcheckedCall]
    show Origins _ (PTrace.mark _ _)
    split
    · refine origins_bind _ _ _ ?_ (fun _ => trivial)
      simp only [simPhaseCall]
      exact origins_bind _ _ _ (origins_plift _ _ h _) (fun z =>
        origins_bind _ _ _ (origins_plift _ _ h _) (fun w => trivial))
    · trivial
  | prove x w next ih =>
    intro c st ss i j o h
    exact origins_bind _ _ _ (origins_external RP.base _ _ trivial _ _ _) (fun z => ih _ _ _ _ _ _ _ h)
  | submit code next ih =>
    intro c st ss i j o h
    exact origins_bind _ _ _ (origins_external RP.base _ _ trivial _ _ _) (fun z =>
      origins_bind _ _ _ (origins_external RP.base _ _ trivial _ _ _) (fun v => ih _ _ _ _ _ _ _ h))
  | advance proposed next ih => intro c st ss i j o h; exact ih _ _ _ _ _ _ h

theorem old_read {R : Type} (ok : Origin → Prop) (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) :
    Origins ok T → ∀ s q o, ¬ ok o → (q,o) ∈ (T.runFrom H s).final.reads → (q,o) ∈ s.reads := by
  induction T with
  | done r => intro ht s q o hn hm; exact hm
  | mark e next ih => exact ih
  | program i p next ih =>
    intro ht s q o hn hm
    have := ih ht (install i p s).1 q o hn hm
    simpa only [install_reads] using this
  | read o' q' next ih =>
    intro ht s q o hn hm
    have hh := ih _ (ht.2 _) {s with reads := (q',o')::s.reads} q o hn hm
    rcases List.mem_cons.mp hh with he | hm
    · have heo : o = o' := congrArg Prod.snd he
      exact False.elim (hn (heo.symm ▸ ht.1))
    · exact hm

theorem install_patch (i : Nat) (p : Patch Q A) : ∀ s j q a out,
    Aux.patch j q a out ∈ (install i p s).2 → j = i ∧ (q,a) ∈ p := by
  induction p with
  | nil => intro s j q a out hm; simp [install] at hm
  | cons qa p ih =>
    intro s j q a out hm
    obtain ⟨q',a'⟩ := qa
    simp only [install, List.mem_cons] at hm
    rcases hm with he | hm
    · cases he; exact ⟨rfl,List.mem_cons_self ..⟩
    · obtain ⟨hj,hp⟩ := ih _ j q a out hm
      exact ⟨hj,List.mem_cons_of_mem _ hp⟩

theorem noProg_patch {R : Type} (k : Nat) (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) :
    NoProg k T → ∀ s q a out, Aux.patch k q a out ∉ auxOf (T.runFrom H s).journal := by
  induction T with
  | done r => intro ht s q a out hm; simp [PTrace.runFrom,auxOf] at hm
  | mark e next ih => exact ih
  | read o q next ih =>
    intro ht s q' a out hm
    rw [runFrom_read_eq,auxOf,auxOf_append] at hm
    rcases List.mem_append.mp hm with hm | hm
    · cases hp : findPatch s.patches q <;> simp [hitList,hp,auxOf] at hm
    · exact ih _ (ht _) _ q' a out hm
  | program i p next ih =>
    intro ht s q a out hm
    simp only [PTrace.runFrom,auxOf_append,auxOf_map_inr] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ht.1 (install_patch i p s k q a out hm).1.symm
    · exact ih ht.2 _ q a out hm

theorem pre_noProg (d : Draw Secrets Q A Seed) (k : Nat)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, NoProg k (pre RP E d k C c st ss i j o) := by
  induction C with
  | stop b => intro c st ss i j o; trivial
  | ask q next ih => intro c st ss i j o; exact fun a => ih a _ _ _ _ _ _
  | call r deliver next ih =>
    intro c st ss i j o
    simp only [pre]
    split
    · trivial
    · rename_i h
      exact noProg_bind k _ _ (fun z => ih _ _ _ _ _ _ _) (noProg_pchecked RP k i h d c r st ss)
  | prove x w next ih =>
    intro c st ss i j o
    exact noProg_bind k _ _ (fun z => ih _ _ _ _ _ _ _) (noProg_embed k _)
  | submit code next ih =>
    intro c st ss i j o
    exact noProg_bind k _ _ (fun z => noProg_bind k _ _ (fun v => ih _ _ _ _ _ _ _) (noProg_embed k _))
      (noProg_embed k _)
  | advance proposed next ih => intro c st ss i j o; exact ih _ _ _ _ _ _

/-- Exact all-simulated execution, useful for its final state as well as journal. -/
def fullRun (ctx : Ctx) (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) :=
  (pscheduled RP E (fun _ => .simulated) d C ctx RP.base.initial RP.base.simInitial 0 0 0).runFrom d.oracle OracleState.empty

theorem fullRun_split (ctx : Ctx) (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) (k : Nat) :
    fullRun RP E ctx C d =
      let z := prefixRun RP E ctx C k d
      let w := (cont RP E d k z.result).runFrom d.oracle z.final
      ⟨w.result,z.journal ++ w.journal,w.final⟩ := by
  unfold fullRun prefixRun
  rw [psched_pre RP E d k C ctx RP.base.initial RP.base.simInitial 0 0 0 (Nat.zero_le _),runFrom_bind]

theorem reads_count {R : Type} (t : Origin → Bool) (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) : ∀ s,
    (((T.runFrom H s).final.reads).filter (fun qo => t qo.2)).length =
      (s.reads.filter (fun qo => t qo.2)).length + readsFrom (entries (T.runFrom H s).journal) t := by
  induction T with
  | done r => intro s; simp [PTrace.runFrom,entries,readsFrom]
  | mark e next ih => intro s; simpa only [PTrace.runFrom,entries_inl,readsFrom_cons_event] using ih s
  | program i p next ih =>
    intro s
    simpa only [PTrace.runFrom,entries_append,entries_map_inr,List.nil_append,install_reads] using ih (install i p s).1
  | read o q next ih =>
    intro s
    rw [runFrom_read_eq]
    simp only [entries_inl,entries_append,entries_hitList,List.nil_append,readsFrom_cons_read]
    rw [ih]
    by_cases ht : t o = true <;> simp [List.filter_cons,ht] <;> omega

/-- Earlier-ordinal simulator reads in the final state already occur in the
prefix before j. No simulator-origin forgery is possible through external code. -/
theorem earlier_read_prefix (ctx : Ctx) (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) (j k : Nat) (ph : Phase) (q : Q) (hk : k < j)
    (hm : (q,.simulator k ph) ∈ (fullRun RP E ctx C d).final.reads) :
    (q,.simulator k ph) ∈ (prefixRun RP E ctx C j d).final.reads := by
  rw [fullRun_split RP E ctx C d j] at hm
  cases hz : (prefixRun RP E ctx C j d).result with
  | inl b => simpa only [hz,cont,PTrace.runFrom] using hm
  | inr h =>
    have ht : Origins (fromOrdinal j) (cont RP E d j (.inr h)) :=
      origins_scheduled RP E j d (.call h.r h.deliver h.next) h.c h.st h.ss j h.j h.o (Nat.le_refl _)
    have hm' : (q,.simulator k ph) ∈ ((cont RP E d j (.inr h)).runFrom d.oracle
        (prefixRun RP E ctx C j d).final).final.reads := by
      simpa only [hz] using hm
    exact old_read (fromOrdinal j) d.oracle (cont RP E d j (.inr h)) ht
      (prefixRun RP E ctx C j d).final q (.simulator k ph) (by simp [fromOrdinal]; omega) hm'

/-- Every prefix read fits in the global simulator-read envelope, so truncating
priorSimList to S loses none of its entries. -/
theorem priorSimList_mem (ctx : Ctx) (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) (zero : Seed × Seed) (j S : Nat) (q : Q) (k : Nat) (ph : Phase)
    (hm : (q,.simulator k ph) ∈ (prefixRun RP E ctx C j d).final.reads)
    (hb : readsFrom (entries (simJournal RP E ctx C d)) simSide ≤ S) :
    q ∈ priorSimList RP E ctx C j S (setCoins d j zero) := by
  have hc := reads_count simSide d.oracle (pre RP E d j C ctx RP.base.initial RP.base.simInitial 0 0 0) OracleState.empty
  have hsplit := congrArg (fun w => w.journal) (fullRun_split RP E ctx C d j)
  have hlen : (((prefixRun RP E ctx C j d).final.reads).filter (fun qo => simSide qo.2)).length ≤ S := by
    have he : (((prefixRun RP E ctx C j d).final.reads).filter (fun qo => simSide qo.2)).length =
        readsFrom (entries (prefixRun RP E ctx C j d).journal) simSide := by
      simpa only [prefixRun,OracleState.empty,List.filter_nil,List.length_nil,Nat.zero_add] using hc
    rw [he]
    change readsFrom (entries (fullRun RP E ctx C d).journal) simSide ≤ S at hb
    rw [hsplit,entries_append,readsFrom_append] at hb
    omega
  have hfilter (rs : List (Q × Origin)) :
      (rs.filter (fun qo => simOrigin qo.2)).length ≤ (rs.filter (fun qo => simSide qo.2)).length := by
    induction rs with
    | nil => exact Nat.le_refl 0
    | cons qo rs ih =>
      obtain ⟨q',o'⟩ := qo
      cases o' <;> simp [List.filter_cons,simOrigin,simSide] at * <;> omega
  unfold priorSimList
  rw [prefixRun_setCoins]
  change q ∈ (((prefixRun RP E ctx C j d).final.reads.filter (fun qo => simOrigin qo.2)).map Prod.fst).take S
  have hl : ((((prefixRun RP E ctx C j d).final.reads.filter (fun qo => simOrigin qo.2)).map Prod.fst).length) ≤ S := by
    simpa only [List.length_map] using (hfilter (prefixRun RP E ctx C j d).final.reads).trans hlen
  rw [List.take_of_length_le hl]
  exact List.mem_map.mpr ⟨(q,.simulator k ph),List.mem_filter.mpr ⟨hm,rfl⟩,rfl⟩

#check @pre_noProg
#check @earlier_read_prefix
#check @priorSimList_mem
#print axioms pre_noProg
#print axioms earlier_read_prefix
#print axioms priorSimList_mem
end AspisRR.BlitzB3fix.W3History
