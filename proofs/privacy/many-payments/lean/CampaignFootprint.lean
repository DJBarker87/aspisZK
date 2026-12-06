import CampaignBound

/-! Item 1 (prefixFootprint), generic part. The footprint of the final oracle
state of a seek is at most the number of reads plus the number of attempted
patch points. Reads are bounded by `seek_reads`; patch points are bounded by a
per-call patch envelope `L` through a path bound `PB` on the trace. No oracle
table is evaluated; every statement is by induction on the trace or campaign. -/
set_option autoImplicit false
noncomputable section
open Classical

namespace ManySpend.CampaignBound
open HonestCall HonestCall.Rev2 ManySpend.TraceFold ManySpend.CampaignSplice ManySpend.FiniteTree

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}

/-- One patch attempt is one auxiliary `patch` record. -/
def pc1 : Aux Q A → Nat
  | .patch _ _ _ _ => 1
  | .patchedRead _ _ _ => 0

/-- Number of patch attempts recorded in a journal. -/
def pcount : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A) → Nat
  | [] => 0
  | .inl _ :: l => pcount l
  | .inr a :: l => pc1 a + pcount l

theorem pcount_append (j k : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    pcount (j ++ k) = pcount j + pcount k := by
  induction j with
  | nil => simp only [List.nil_append, pcount, Nat.zero_add]
  | cons x j ih => cases x <;> simp only [List.cons_append, pcount, ih, Nat.add_assoc]

theorem pcount_map_inr (l : List (Aux Q A)) :
    pcount (l.map (Sum.inr (α := Entry Public Request Publication Q A Ctx))) = (l.map pc1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, pcount, List.sum_cons, ih]

section Algebra
variable [DecidableEq Q]

theorem install_size (owner : Nat) : ∀ (l : Patch Q A) (s : OracleState Q A),
    (install owner l s).1.reads = s.reads ∧
    (install owner l s).1.patches.length ≤ s.patches.length + l.length ∧
    ((install owner l s).2.map pc1).sum = l.length := by
  intro l
  induction l with
  | nil => intro s; simp [install]
  | cons e rest ih =>
    intro s
    obtain ⟨q, a⟩ := e
    cases hc : classify s q with
    | installed =>
      have h := ih { s with patches := (q, a, owner) :: s.patches }
      simp only [install, hc, List.map_cons, List.sum_cons, pc1, List.length_cons] at h ⊢
      refine ⟨h.1, ?_, ?_⟩
      · have := h.2.1
        omega
      · have := h.2.2
        omega
    | readBefore o =>
      have h := ih s
      simp only [install, hc, List.map_cons, List.sum_cons, pc1, List.length_cons] at h ⊢
      refine ⟨h.1, ?_, ?_⟩
      · omega
      · have := h.2.2
        omega
    | patchedBefore n =>
      have h := ih s
      simp only [install, hc, List.map_cons, List.sum_cons, pc1, List.length_cons] at h ⊢
      refine ⟨h.1, ?_, ?_⟩
      · omega
      · have := h.2.2
        omega

/-- Size accounting of one run: one retained read per read entry, at most one
retained patch per patch attempt. -/
theorem runFrom_size (H : Q → A) {R : Type} (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ s : OracleState Q A,
      (T.runFrom H s).final.reads.length = s.reads.length + readCount (entries (T.runFrom H s).journal) ∧
      (T.runFrom H s).final.patches.length ≤ s.patches.length + pcount (T.runFrom H s).journal := by
  induction T with
  | done r => intro s; simp [PTrace.runFrom, readCount, pcount, entries]
  | read o q next ih =>
    intro s
    have h := ih (effective s.patches H q) { s with reads := (q, o) :: s.reads }
    cases hp : findPatch s.patches q
    · simp only [PTrace.runFrom, hp, entries_inl, List.nil_append, readCount_cons_read, pcount,
        List.length_cons] at h ⊢
      omega
    · simp only [PTrace.runFrom, hp, entries_inl, entries_append, entries_inr, entries_nil,
        List.nil_append, List.cons_append, readCount_cons_read, pcount, pc1, Nat.zero_add,
        List.length_cons] at h ⊢
      omega
  | mark e next ih =>
    intro s
    have h := ih s
    simp only [PTrace.runFrom, entries_inl, readCount_cons_event, pcount]
    exact h
  | program i p next ih =>
    intro s
    have h := ih (install i p s).1
    have hi := install_size i p s
    have hr := congrArg List.length hi.1
    simp only [PTrace.runFrom, entries_append, entries_map_inr, List.nil_append, pcount_append,
      pcount_map_inr]
    omega

/-- Path bound: every path of the trace programs at most `n` points in total. -/
def PB {R : Type} : PTrace Public Request Publication Q A Ctx R → Nat → Prop
  | .done _, _ => True
  | .read _ _ f, n => ∀ a, PB (f a) n
  | .mark _ t, n => PB t n
  | .program _ p t, n => p.length ≤ n ∧ PB t (n - p.length)

theorem PB_mono {R : Type} (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ n m, PB T n → n ≤ m → PB T m := by
  induction T with
  | done r => intros; trivial
  | read o q next ih => intro n m h hnm a; exact ih a n m (h a) hnm
  | mark e next ih => intro n m h hnm; exact ih n m h hnm
  | program i p next ih =>
    intro n m h hnm
    exact ⟨le_trans h.1 hnm, ih (n - p.length) (m - p.length) h.2 (by omega)⟩

theorem PB_bind {R S : Type} (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ (f : R → PTrace Public Request Publication Q A Ctx S) (a b n : Nat),
      PB T a → (∀ r, PB (f r) b) → a + b = n → PB (T.bind f) n := by
  induction T with
  | done r => intro f a b n ha hf hn; exact PB_mono _ b n (hf r) (by omega)
  | read o q next ih => intro f a b n ha hf hn x; exact ih x f a b n (ha x) hf hn
  | mark e next ih => intro f a b n ha hf hn; exact ih f a b n ha hf hn
  | program i p next ih =>
    intro f a b n ha hf hn
    refine ⟨by have := ha.1; omega, ?_⟩
    exact ih f (a - p.length) b (n - p.length) ha.2 hf (by have := ha.1; omega)

theorem PB_embed {R : Type} (T : Trace Public Request Publication Q A Ctx R) : PB (embed T) 0 := by
  induction T with
  | done r => trivial
  | read o q next ih => intro a; exact ih a
  | mark e next ih => exact ih

theorem PB_runFrom (H : Q → A) {R : Type} (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ n, PB T n → ∀ s : OracleState Q A, pcount (T.runFrom H s).journal ≤ n := by
  induction T with
  | done r => intro n h s; simp [PTrace.runFrom, pcount]
  | read o q next ih =>
    intro n h s
    have t := ih (effective s.patches H q) n (h _) { s with reads := (q, o) :: s.reads }
    cases hp : findPatch s.patches q
    · simp only [PTrace.runFrom, hp, pcount, List.nil_append]
      exact t
    · simp only [PTrace.runFrom, hp, pcount, pc1, List.cons_append, List.nil_append, Nat.zero_add]
      exact t
  | mark e next ih =>
    intro n h s
    simp only [PTrace.runFrom, pcount]
    exact ih n h s
  | program i p next ih =>
    intro n h s
    have t := ih (n - p.length) h.2 (install i p s).1
    have hi := install_size i p s
    have h1 := h.1
    simp only [PTrace.runFrom, pcount_append, pcount_map_inr]
    omega

end Algebra

section Seek
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

/-- Every seek of a CBounded campaign programs at most c*L points on every path,
given a per-call envelope L (the real world programs nothing). -/
theorem seek_pb (L : Nat)
    (hCall : ∀ (world : World) (d : Draw Secrets Q A Seed) (i : Nat) (x : Ctx) (r : Request)
      (st : Store) (ss : SimStore), PB (pcheckedCall RP world d i x r st ss) L)
    (mode : Nat → World) (k : Nat) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ r s c p, CBounded C r s c p → ∀ x st ss i j o,
      PB (seek RP E mode k d C x st ss i j o) (c * L) := by
  induction C with
  | stop b => intros; trivial
  | ask q next ih =>
    intro r s c p hB x st ss i j o
    simp only [CBounded] at hB
    simp only [seek, PB]
    intro a
    exact ih a (r - 1) s c p (hB.2 a) _ _ _ _ _ _
  | call req del next ih =>
    intro r s c p hB x st ss i j o
    simp only [CBounded] at hB
    by_cases hik : i = k
    · simp only [seek, if_pos hik, PB]
    · simp only [seek, if_neg hik]
      have e : L + (c - 1) * L = c * L := by
        obtain ⟨c', rfl⟩ : ∃ t, c = t + 1 := ⟨c - 1, by have := hB.1; omega⟩
        rw [Nat.add_sub_cancel, Nat.succ_mul]
        omega
      refine PB_bind _ _ L ((c - 1) * L) (c * L) (hCall (mode i) d i x req st ss) ?_ e
      intro z
      simp only [PB]
      exact ih _ r s (c - 1) p (hB.2 _) _ _ _ _ _ _
  | prove pub w next ih =>
    intro r s c p hB x st ss i j o
    simp only [CBounded] at hB
    simp only [seek]
    refine PB_bind _ _ 0 (c * L) (c * L) (PB_embed _) ?_ (Nat.zero_add _)
    intro z
    simp only [PB]
    exact ih _ r s c (p - 1) (hB.2 _) _ _ _ _ _ _
  | submit code next ih =>
    intro r s c p hB x st ss i j o
    simp only [CBounded] at hB
    obtain ⟨hs, k', hk, hq, hn⟩ := hB
    simp only [seek]
    refine PB_bind _ _ 0 (c * L) (c * L) (PB_embed _) ?_ (Nat.zero_add _)
    intro z
    refine PB_bind _ _ 0 (c * L) (c * L) (PB_embed _) ?_ (Nat.zero_add _)
    intro v
    simp only [PB]
    exact ih _ (r - k') (s - 1) c p (hn _) _ _ _ _ _ _
  | advance y next ih =>
    intro r s c p hB x st ss i j o
    simp only [CBounded] at hB
    simp only [seek, PB]
    exact ih r s c p hB _ _ _ _ _ _

variable {dq : DecidableEq Q}
variable (V Pw N : Nat)
  (hV : ∀ (pub : Publication) (H' : Q → A), queries H' (E.verify pub) ≤ V)
  (hP : ∀ (x : Ctx) (pub : Public) (w : Witness) (seed : Seed) (H' : Q → A),
    queries H' (E.ownProve x pub w seed) ≤ Pw)
  (hCall : ∀ (world : World) (d : Draw Secrets Q A Seed) (i : Nat) (x : Ctx) (r : Request)
    (st : Store) (ss : SimStore) (H' : Q → A) (s : OracleState Q A),
    readCount (entries ((pcheckedCall RP world d i x r st ss).runFrom H' s).journal) ≤ N)

include hV hP hCall in
/-- The footprint (retained reads plus retained patches) of the final state of
the seek from the empty state, for a CBounded campaign: at most
`bnd V Pw N r s c p + c * L`. -/
theorem seek_footprint (L : Nat)
    (hPB : ∀ (world : World) (d : Draw Secrets Q A Seed) (i : Nat) (x : Ctx) (r : Request)
      (st : Store) (ss : SimStore), PB (pcheckedCall RP world d i x r st ss) L)
    (mode : Nat → World) (k : Nat) (d : Draw Secrets Q A Seed) (H : Q → A)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (r s c p : Nat) (hB : CBounded C r s c p) (x : Ctx) :
    ((seek RP E mode k d C x RP.base.initial RP.base.simInitial 0 0 0).runFrom H OracleState.empty).final.reads.length +
      ((seek RP E mode k d C x RP.base.initial RP.base.simInitial 0 0 0).runFrom H OracleState.empty).final.patches.length ≤
      bnd V Pw N r s c p + c * L := by
  obtain ⟨h1, h2⟩ := runFrom_size H (seek RP E mode k d C x RP.base.initial RP.base.simInitial 0 0 0) OracleState.empty
  have hr := seek_reads RP E V Pw N hV hP hCall mode k d H C r s c p hB x RP.base.initial RP.base.simInitial 0 0 0
    OracleState.empty
  have hp := PB_runFrom H _ _ (seek_pb RP E L hPB mode k d C r s c p hB x RP.base.initial RP.base.simInitial 0 0 0)
    OracleState.empty
  have e1 : (OracleState.empty : OracleState Q A).reads.length = 0 := rfl
  have e2 : (OracleState.empty : OracleState Q A).patches.length = 0 := rfl
  omega

end Seek
end ManySpend.CampaignBound
end
#print axioms ManySpend.CampaignBound.install_size
#print axioms ManySpend.CampaignBound.runFrom_size
#print axioms ManySpend.CampaignBound.PB_bind
#print axioms ManySpend.CampaignBound.PB_runFrom
#print axioms ManySpend.CampaignBound.seek_pb
#print axioms ManySpend.CampaignBound.seek_footprint
