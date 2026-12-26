import redirect3.Campaign

noncomputable section
namespace V2Model.Redirect3
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.Cost2 V2.Cost2.Security
open V2.Sound.Geom V2.Sound.IOP V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Run
open V2.ZK3 V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Funds.BoundedCollision V2Model.FG
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open V2.Funds.UtxoConservation24
variable {h n r k : ℕ} {I V : Type} {f : Derive} (g : Game f I V h n r k)

variable (R : Recovery g) (H : History g R)

/-- A collision here can also arise from two secret keys with the same
owner digest. Each evaluation takes three width-24 permutations. -/
structure Opening where
  sk : Digest24
  salt : Digest24
  value : Fin (2^30)
  asset : M24

def Opening.digest (a : Opening) :=
  modelPoseidon24Ops.noteCommitment (owner a.sk) a.value.val a.asset a.salt

def Opening.words (a : Opening) := joinInput a.sk a.salt
def Opening.collide (p : Opening × Opening) :=
  p.1.words ≠ p.2.words ∧ p.1.digest = p.2.digest

def original (x : Keys h) (b : Note h) (c : CreatedNote) (f : Derive) : Opening :=
  ⟨x b.key,b.path.salt f x,c.value,c.assetId⟩

theorem created {L : CampaignLedger} {c : CreatedNote} (mem : c ∈ notes L) :
    modelPoseidon24Ops.noteCommitment c.owner c.value.val c.assetId c.salt = c.commitment := by
  rcases List.mem_append.mp mem with d | s
  · obtain ⟨⟨d,i⟩,_,rfl⟩ := List.mem_map.mp d
    rfl
  · obtain ⟨⟨e,i⟩,_,hc⟩ := List.mem_flatMap.mp s
    cases kind : e.pub.kind <;> simp [kind] at hc
    · rcases hc with rfl|rfl <;> rfl
    · subst c; rfl

structure Spends where
  extract : Sample h n r → Fin k → SpendEntry
  correct : ∀ z, R.ok z.1 z.2 → ∀ i, let a := (plan g z.1).submit (view g R z) i
    g.accept (view g R z).1 a →
    (extract z i).pub.nullifier = a.pay.nullifier ∧
      ProfileSpendRelation (profile f) (extract z i).pub (extract z i).wit

variable (E : Spends g R)

def spentInput (z : Sample h n r) (i : Fin k) : Opening :=
  let e := E.extract z i
  ⟨e.wit.sk,e.wit.salt,e.wit.inputValue,e.pub.assetId⟩

/-- Count every accepted input matching a registered commitment, even when
the extracted nullifier differs from the wallet's. -/
def theft (z : Sample h n r) :=
  ∃ i, let a := (plan g z.1).submit (view g R z) i
       g.accept (view g R z).1 a ∧
       ∃ b ∈ targets g z.1 (view g R z), ∃ c ∈ notes (H.ledger z),
         c.origin = b.origin ∧ c.salt = b.path.salt f z.1 ∧ c.owner = owner (z.1 b.key) ∧
         inputCommitment24 modelPoseidon24Ops (E.extract z i).pub (E.extract z i).wit =
           c.commitment ∧ ¬ authorised g z.1 (view g R z) b a

private def depositOrigins (ds : List DepositNote) (start : ℕ) : List NoteOrigin :=
  (ds.zipIdx start).map fun p => .deposit p.2 p.1.lane p.1.pairIdx

private def spendOrigins (ss : List SpendEntry) (start : ℕ) : List NoteOrigin :=
  (ss.zipIdx start).flatMap fun p =>
    match p.1.pub.kind with
    | .privateTransfer => [.transferRecipient p.2, .spendChange p.2]
    | .withdrawal => [.spendChange p.2]

private theorem depositOrigins_mem {ds : List DepositNote} {start : ℕ} {o : NoteOrigin}
    (h : o ∈ depositOrigins ds start) :
    ∃ idx l i, o = .deposit idx l i ∧ start ≤ idx := by
  induction ds generalizing start with
  | nil => simp [depositOrigins] at h
  | cons d rest ih =>
    simp only [depositOrigins, List.zipIdx_cons, List.map_cons, List.mem_cons] at h
    rcases h with rfl | hr
    · exact ⟨start, d.lane, d.pairIdx, rfl, le_rfl⟩
    · obtain ⟨idx, l, i, eq, ge⟩ := ih hr
      exact ⟨idx, l, i, eq, by omega⟩

private theorem depositOrigins_nodup (ds : List DepositNote) (start : ℕ) :
    (depositOrigins ds start).Nodup := by
  induction ds generalizing start with
  | nil => simp [depositOrigins]
  | cons d rest ih =>
    simp only [depositOrigins, List.zipIdx_cons, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (start + 1)⟩
    intro mem
    obtain ⟨idx, _, _, eq, ge⟩ := depositOrigins_mem mem
    cases eq
    omega

private theorem spendOrigins_mem {ss : List SpendEntry} {start : ℕ} {o : NoteOrigin}
    (h : o ∈ spendOrigins ss start) :
    ∃ idx, (o = .transferRecipient idx ∨ o = .spendChange idx) ∧ start ≤ idx := by
  induction ss generalizing start with
  | nil => simp [spendOrigins] at h
  | cons e rest ih =>
    simp only [spendOrigins, List.zipIdx_cons, List.flatMap_cons, List.mem_append] at h
    rcases h with hd | hr
    · cases hk : e.pub.kind <;> simp only [hk, List.mem_cons, List.not_mem_nil, or_false] at hd
      · rcases hd with rfl | rfl
        · exact ⟨start, .inl rfl, le_rfl⟩
        · exact ⟨start, .inr rfl, le_rfl⟩
      · exact ⟨start, .inr hd, le_rfl⟩
    · obtain ⟨idx, eq, ge⟩ := ih hr
      exact ⟨idx, eq, by omega⟩

private theorem spendOrigins_nodup (ss : List SpendEntry) (start : ℕ) :
    (spendOrigins ss start).Nodup := by
  induction ss generalizing start with
  | nil => simp [spendOrigins]
  | cons e rest ih =>
    simp only [spendOrigins, List.zipIdx_cons, List.flatMap_cons]
    cases hk : e.pub.kind
    · simp only [List.cons_append, List.nil_append, List.nodup_cons]
      refine ⟨?_, ?_, ih (start + 1)⟩
      · intro mem
        rcases List.mem_cons.mp mem with eq | hr
        · cases eq
        · obtain ⟨idx, eq | eq, ge⟩ := spendOrigins_mem hr
          · cases eq; omega
          · cases eq
      · intro mem
        obtain ⟨idx, eq | eq, ge⟩ := spendOrigins_mem mem
        · cases eq
        · cases eq; omega
    · simp only [List.cons_append, List.nil_append, List.nodup_cons]
      refine ⟨?_, ih (start + 1)⟩
      intro mem
      obtain ⟨idx, eq | eq, ge⟩ := spendOrigins_mem mem
      · cases eq
      · cases eq; omega

theorem notes_origin_nodup (L : CampaignLedger) :
    ((notes L).map CreatedNote.origin).Nodup := by
  have eqMap : (notes L).map CreatedNote.origin =
      depositOrigins L.deposits 0 ++ spendOrigins L.spends 0 := by
    unfold notes createdNotes depositOrigins spendOrigins
    rw [List.map_append, List.map_map, List.map_flatMap]
    congr 1
    apply List.flatMap_congr
    intro ⟨e, idx⟩ _
    cases hk : e.pub.kind <;> simp [hk]
  rw [eqMap, List.nodup_append]
  refine ⟨depositOrigins_nodup L.deposits 0, spendOrigins_nodup L.spends 0, ?_⟩
  intro a ha b hb
  obtain ⟨_, _, _, rfl, _⟩ := depositOrigins_mem ha
  obtain ⟨_, eq | eq, _⟩ := spendOrigins_mem hb <;> (rw [eq]; intro h; cases h)

theorem find?_origin_eq_some {L : CampaignLedger} {c : CreatedNote} (hc : c ∈ notes L) :
    (notes L).find? (fun c' => decide (c'.origin = c.origin)) = some c := by
  have aux : ∀ xs : List CreatedNote, (xs.map CreatedNote.origin).Nodup →
      c ∈ xs → xs.find? (fun c' => decide (c'.origin = c.origin)) = some c := by
    intro xs
    induction xs with
    | nil => intro _ h; cases h
    | cons a rest ih =>
      intro nd mem
      rw [List.map_cons, List.nodup_cons] at nd
      rcases List.mem_cons.mp mem with rfl | hrest
      · simp
      · have ne : a.origin ≠ c.origin := fun eq =>
          nd.1 (eq ▸ List.mem_map_of_mem hrest)
        simp [ne, ih nd.2 hrest]
  exact aux (notes L) (notes_origin_nodup L) hc

def spentOpenings (z : Sample h n r) : List Opening :=
  (List.finRange k).map (spentInput g R E z)

/-- Origin-filter ledger notes against registered targets so each target contributes
at most one opening, independent of total pool size. -/
def targetOpenings (z : Sample h n r) : List Opening :=
  (targets g z.1 (view g R z)).filterMap fun b =>
    ((notes (H.ledger z)).find? fun c => decide (c.origin = b.origin)).map
      fun c => original z.1 b c f

/-- Evaluate `Opening.digest` once per opening before comparing stored digests. -/
def tabulateOpening (xs : List Opening) : List (Opening × Digest24) :=
  xs.map fun o => (o, o.digest)

def findOpening (z : Sample h n r) : Option (Opening × Opening) :=
  let spentRows := tabulateOpening (spentOpenings g R E z)
  let targetRows := tabulateOpening (targetOpenings g R H z)
  ((spentRows.product targetRows).find? fun e =>
    decide (e.1.1.words ≠ e.2.1.words ∧ e.1.2 = e.2.2)).map
    fun e => (e.1.1, e.2.1)

def bindingHit := success (findOpening g R H E) Opening.collide

theorem spentOpenings_length (z : Sample h n r) :
    (spentOpenings g R E z).length = k := by
  simp [spentOpenings]

theorem targetOpenings_length_le (z : Sample h n r) :
    (targetOpenings g R H z).length ≤ (targets g z.1 (view g R z)).length :=
  List.length_filterMap_le _ _

theorem consumption (z : Sample h n r) (ok : R.ok z.1 z.2)
    (bad : theft g R H E z) :
    win g z.1 (view g R z) ∨ bindingHit g R H E z := by
  obtain ⟨i,acc,b,hb,c,hc,orig,salt,pk,eq,no⟩ := bad
  let a := (plan g z.1).submit (view g R z) i
  by_cases same : a.pay.nullifier = nf (b.input f z.1)
  · exact .inl ⟨i,acc,b,hb,same,no⟩
  obtain ⟨pub,rel⟩ := E.correct z ok i acc
  let o₁ := spentInput g R E z i
  let o₂ := original z.1 b c f
  have matching : o₁.digest = o₂.digest := by
    have rhs : o₂.digest = c.commitment := by
      unfold o₂ original Opening.digest
      dsimp only
      rw [← pk,← salt]
      exact created hc
    exact eq.trans rhs.symm
  have diff : o₁.words ≠ o₂.words := fun e =>
    same (pub.symm.trans (rel.1.nullifierEq.trans (congrArg nf e)))
  have ho₁ : o₁ ∈ spentOpenings g R E z := List.mem_map_of_mem (List.mem_finRange _)
  have hfind : (notes (H.ledger z)).find? (fun c' => decide (c'.origin = b.origin)) = some c := by
    rw [← orig]
    exact find?_origin_eq_some hc
  have ho₂ : o₂ ∈ targetOpenings g R H z :=
    List.mem_filterMap.mpr ⟨b, hb, by simp [hfind, o₂]⟩
  let spentRows := tabulateOpening (spentOpenings g R E z)
  let targetRows := tabulateOpening (targetOpenings g R H z)
  let test := fun e : (Opening × Digest24) × (Opening × Digest24) =>
    decide (e.1.1.words ≠ e.2.1.words ∧ e.1.2 = e.2.2)
  have somePair : ((spentRows.product targetRows).find? test).isSome := by
    rw [List.find?_isSome]
    refine ⟨((o₁, o₁.digest), (o₂, o₂.digest)),
      List.mem_product.mpr ⟨List.mem_map_of_mem ho₁, List.mem_map_of_mem ho₂⟩,
      decide_eq_true ⟨diff, matching⟩⟩
  obtain ⟨⟨u,v⟩,res⟩ := Option.isSome_iff_exists.mp somePair
  obtain ⟨hu,hv⟩ := List.mem_product.mp (List.mem_of_find?_eq_some res)
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
  have proof := List.find?_some res
  have yes : x.words ≠ y.words ∧ x.digest = y.digest := of_decide_eq_true proof
  exact .inr ⟨(x, y),
    congrArg (Option.map fun e : (Opening × Digest24) × (Opening × Digest24) => (e.1.1, e.2.1)) res,
    yes⟩

/-- Primitive-call log for tabulating `Opening.digest` (`3` width-24 permutations per opening:
`1` for `owner` and `2` for `noteCommitment`). -/
def openingCalls (k : ℕ) (xs : List Opening) : List (Work.Call k) :=
  xs.flatMap fun _ => List.replicate 3 (Work.Call.permute .outside)

theorem charge_append {k : ℕ} (a b : List (Work.Call k)) :
    Work.charge (a ++ b) = Work.charge a + Work.charge b := by
  simp [Work.charge]

theorem charge_openingCalls (k : ℕ) (xs : List Opening) :
    Work.charge (openingCalls k xs) = 3 * xs.length := by
  induction xs with
  | nil => simp [openingCalls, Work.charge]
  | cons _ rest ih =>
    simp only [openingCalls, List.flatMap_cons, charge_append, List.length_cons] at ih ⊢
    rw [ih]
    have three : Work.charge (List.replicate 3 (Work.Call.permute (k := k) .outside)) = 3 := by
      simp [Work.charge, Work.price]
    rw [three]
    omega

def findOpeningCalls (z : Sample h n r) : List (Work.Call k) :=
  openingCalls k (spentOpenings g R E z) ++ openingCalls k (targetOpenings g R H z)

theorem findOpeningCalls_charge (z : Sample h n r) :
    Work.charge (findOpeningCalls g R H E z) = 3 * (k + (targetOpenings g R H z).length) := by
  rw [findOpeningCalls, charge_append, charge_openingCalls, charge_openingCalls,
    spentOpenings_length, Nat.mul_add]

theorem findOpeningCalls_charge_le (z : Sample h n r) :
    Work.charge (findOpeningCalls g R H E z) ≤
      3 * (k + (targets g z.1 (view g R z)).length) := by
  rw [findOpeningCalls_charge]
  exact Nat.mul_le_mul_left 3 (Nat.add_le_add_left (targetOpenings_length_le g R H z) k)

/-- Primitive-call log for tabulating `nf` (`2` width-24 permutations per input). -/
def nfCalls (k : ℕ) (xs : List Input20) : List (Work.Call k) :=
  xs.flatMap fun _ => List.replicate 2 (Work.Call.permute .outside)

theorem charge_nfCalls (k : ℕ) (xs : List Input20) :
    Work.charge (nfCalls k xs) = 2 * xs.length := by
  induction xs with
  | nil => simp [nfCalls, Work.charge]
  | cons _ rest ih =>
    simp only [nfCalls, List.flatMap_cons, charge_append, List.length_cons] at ih ⊢
    rw [ih]
    have two : Work.charge (List.replicate 2 (Work.Call.permute (k := k) .outside)) = 2 := by
      simp [Work.charge, Work.price]
    rw [two]
    omega

def collisionCalls (z : Sample h n r) : List (Work.Call k) :=
  nfCalls k (inputs g R z)

theorem collisionCalls_charge_le (z : Sample h n r) :
    Work.charge (collisionCalls g R z) ≤
      2 * ((targets g z.1 (view g R z)).length + k) := by
  rw [collisionCalls, charge_nfCalls]
  exact Nat.mul_le_mul_left 2 (scanSize g R z)

/-- Derived auxiliary primitive-call ceiling combining honest-proof simulation (`2972 n`),
batch extraction (`57 k`), deposits/owner/honest derivations (`3 D + h + 6 n`),
tabulated `collision` (`2 (T + k)`), and tabulated origin-filtered `findOpening` (`3 (k + T)`). -/
def auxCeiling (n h k D T : ℕ) : ℕ :=
  2972 * n + 57 * k + (3 * D + h + 6 * n) + 2 * (T + k) + 3 * (k + T)

/-- Derived auxiliary primitive budget at `n = h = k = 2^20`, `D = 8 * 2^20`, `T = 3 * 2^20`. -/
def uDerived : ℕ := auxCeiling (2^20) (2^20) (2^20) (8 * 2^20) (3 * 2^20)

theorem uDerived_eq : uDerived = 3229614080 := by decide

/-- Concrete `Work.Receipt` assembly for the three reductions from explicit primitive-call lists. -/
structure AuxReceipt (Q D T : ℕ) (z : Sample h n r) where
  caller : List (Work.Call k)
  sim : List (Work.Call k)
  setup : List (Work.Call k)
  batch : List (Work.Call k)
  callerLe : Work.charge caller ≤ Q
  simLe : Work.charge sim ≤ 2972 * n
  setupLe : Work.charge setup ≤ 3 * D + h + 6 * n
  batchLe : Work.charge batch ≤ 57 * k
  targetsLe : (targets g z.1 (view g R z)).length ≤ T

def saltReceipt {Q D T : ℕ} {z : Sample h n r}
    (a : AuxReceipt g R Q D T z) : Work.Receipt k :=
  ⟨a.caller, a.sim ++ a.setup, a.batch⟩

def nfReceipt {Q D T : ℕ} {z : Sample h n r}
    (a : AuxReceipt g R Q D T z) : Work.Receipt k :=
  ⟨a.caller, a.sim ++ a.setup ++ collisionCalls g R z, a.batch⟩

def openingReceipt {Q D T : ℕ} {z : Sample h n r}
    (a : AuxReceipt g R Q D T z) : Work.Receipt k :=
  ⟨a.caller, a.sim ++ a.setup ++ findOpeningCalls g R H E z, a.batch⟩

theorem receipts_bound {Q D T : ℕ} {z : Sample h n r}
    (a : AuxReceipt g R Q D T z) :
    let u := auxCeiling n h k D T
    Work.charge (saltReceipt g R a).extra + Work.charge (saltReceipt g R a).batch ≤ u ∧
    Work.charge (nfReceipt g R a).extra + Work.charge (nfReceipt g R a).batch ≤ u ∧
    Work.charge (openingReceipt g R H E a).extra + Work.charge (openingReceipt g R H E a).batch ≤ u := by
  have h1 := a.simLe
  have h2 := a.setupLe
  have h3 := a.batchLe
  have h4 := (collisionCalls_charge_le g R z).trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right a.targetsLe k))
  have h5 := (findOpeningCalls_charge_le g R H E z).trans (Nat.mul_le_mul_left 3 (Nat.add_le_add_left a.targetsLe k))
  unfold auxCeiling saltReceipt nfReceipt openingReceipt
  simp only [charge_append]
  omega

def fullLoss (x : Keys h) (v : View I) :=
  win g x v ∨ ¬ ∃ sw ∈ (simWorldLaw v2EquivF_comp n r).support,
    view g R (x,sw) = v ∧ R.ok x sw ∧ ¬ repeated (H.ledger (x,sw)) ∧ ¬ theft g R H E (x,sw)

#print axioms created
#print axioms notes_origin_nodup
#print axioms find?_origin_eq_some
#print axioms spentOpenings_length
#print axioms targetOpenings_length_le
#print axioms consumption
#print axioms findOpeningCalls_charge
#print axioms findOpeningCalls_charge_le
#print axioms collisionCalls_charge_le
#print axioms uDerived_eq
#print axioms receipts_bound
end V2Model.Redirect3
