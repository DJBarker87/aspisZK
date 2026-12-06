import AspisRRBlitzGlueHidden

/-! Additive per-call freshness. Old declarations stay unchanged in RealHidden. -/
set_option autoImplicit false
namespace AspisRR.BlitzB3fix.Hidden
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealHidden
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier W' : Type}


section
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

noncomputable def PatchFreshBelow (n : Nat) (slaw : Nat → Law (Seed × Seed)) (eps delta : ℚ) : Prop :=
  ∀ (i : Nat), i < n → ∀ (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (H : Q → A) (s : OracleState Q A)
    (deliver : Bool) (m : Nat) (R : Vis Publication SimStore Q A → List Q),
    (∀ v, (R v).length ≤ m) →
    (slaw i).mass (hidHit RP i c r x ss H s deliver R) ≤ m * eps + delta


/-- THE CORE: call `k` itself. -/
theorem core_le (E : Environment Public Witness Publication Q A Ctx Seed) (slaw : Nat → Law (Seed × Seed))
    (n : Nat) (eps delta : ℚ) (hPF : PatchFreshBelow RP n slaw eps delta) (d : Draw Secrets Q A Seed) (H : Q → A) (k T : Nat) (hk : k < n)
    (r : Request) (deliver : Bool)
    (next : Option (Reply Publication) → Campaign Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (j o : Nat) (s : OracleState Q A)
    (hs : OwnInv k (fun _ => False) s) :
    (slaw k).mass (fun σ => HitK RP k T
      ((pscheduled RP E (fun _ => .simulated) (setCoins d k σ) (.call r deliver next) c st ss k j o).runFrom H s).journal)
      ≤ T * eps + delta := by
  have h0 : 0 ≤ (T : ℚ) * eps + delta := by
    have := hPF k hk c r (RP.base.publicOf d.family c r) ss H s deliver T (fun _ => []) (fun _ => Nat.zero_le _)
    exact le_trans (mass_nonneg _ _) this
  cases hal : @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) with
  | false =>
    have hF : ¬ (@decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) = true) := by
      rw [hal]; exact Bool.false_ne_true
    apply mass_le_of_false _ _ _ h0
    intro σ h
    have hN : NoProg k (pscheduled RP E (fun _ => .simulated) (setCoins d k σ) (.call r deliver next) c st ss k j o) := by
      simp only [pscheduled, pcheckedCall, if_neg hF, PTrace.bind, NoProg]
      exact noProg_psched RP E _ k _ _ _ _ _ _ _ (Nat.lt_succ_self k)
    obtain ⟨⟨o', q, hm, _⟩, _⟩ := h
    exact (run_noProg k (fun _ => False) H _ hN s hs).2 o' q hm
  | true =>
    let x := RP.base.publicOf d.family c r
    let R : Vis Publication SimStore Q A → List Q := fun v =>
      (rAddrs (entries ((pscheduled RP E (fun _ => .simulated) d (next v.1) c st v.2.1 (k+1) j o).runFrom
        H v.2.2).journal)).take T
    refine le_trans (mass_mono _ _ (hidHit RP k c r x ss H s deliver R) (fun σ h => ?_))
      (hPF k hk c r x ss H s deliver T R (fun v => List.length_take_le _ _))
    rw [call_trace RP E d k σ r deliver next c st ss j o hal] at h
    rw [mark_journal, mark_journal, runFrom_bind] at h
    -- the pieces of call `k`
    let w := (preTrace RP k c r x ss σ.1 σ.2).runFrom H s
    let P := w.result.1.2
    let reply := w.result.1.1
    let sC := w.final
    let f : Q × A → Bool := fun qb => shownB RP deliver reply qb.1
    let s1 := (install k P sC).1
    let s2 := (install k (P.filter f) sC).1
    let Tc := pscheduled RP E (fun _ => .simulated) d (next (if deliver then some reply else none)) c st w.result.2
      (k+1) j o
    have hJ : ((PTrace.program k P (PTrace.mark (.replyReturned k reply deliver) Tc)).runFrom H sC).journal =
        (install k P sC).2.map Sum.inr ++ (.inl (.event (.replyReturned k reply deliver)) :: (Tc.runFrom H s1).journal) := rfl
    change HitK RP k T (.inl _ :: .inl _ :: (w.journal ++
      ((PTrace.program k P (PTrace.mark (.replyReturned k reply deliver) Tc)).runFrom H sC).journal)) at h
    rw [hJ] at h
    obtain ⟨⟨o', q, hm, hns⟩, hn⟩ := h
    have hsC := run_noProg k (fun _ => False) H _ (noProg_pre RP k k c r x ss σ.1 σ.2) s hs
    -- the hit is in the rest of the execution
    have hm' : Aux.patchedRead o' q k ∈ auxOf (Tc.runFrom H s1).journal := by
      simp only [auxOf, auxOf_append, auxOf_map_inr] at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact False.elim (hsC.2 o' q hm)
      rcases List.mem_append.mp hm with hm | hm
      · exact absurd hm (install_noRead k P sC o' q k)
      · exact hm
    -- the point is not shown
    have hrep : Entry.event (.replyReturned k reply deliver) ∈ entries (.inl (.event (.request k r x)) ::
        .inl (.event (.checked k x true)) :: (w.journal ++ ((install k P sC).2.map Sum.inr ++
          (.inl (.event (.replyReturned k reply deliver)) :: (Tc.runFrom H s1).journal))) :
          List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) := by
      simp [entries_append]
    have hnsB : ¬ (shownB RP deliver reply q = true) := fun hb =>
      hns (shownB_shownBy RP _ k deliver reply q hrep hb)
    -- the read count of the rest is at most T
    have hn' : nReads (entries (Tc.runFrom H s1).journal) ≤ T := by
      simp only [entries_inl, entries_append, entries_map_inr, List.nil_append, nReads, nReads_append] at hn
      omega
    -- Claim 2 applied to the rest of the execution
    have hAg := agree_hyb k P sC (shownB RP deliver reply)
    have hI := ownInv_hyb k P sC (shownB RP deliver reply) hsC.1
    have hT : NoProg k Tc := noProg_psched RP E d k _ _ _ _ _ _ _ (Nat.lt_succ_self k)
    obtain ⟨q', ⟨⟨a, ha⟩, hfa, _⟩, hq'⟩ := claim2 k
      (fun q' => (∃ a, (q', a) ∈ P) ∧ shownB RP deliver reply q' = false ∧ findReader sC.reads q' = none)
      (fun q' => shownB RP deliver reply q' = true) H Tc hT _ _ hAg hI o' q hm' hnsB
    simp only [hidHit]
    exact ⟨(q', a), ha, hfa, mem_take_mono q' _ _ _ hn' hq'⟩

/-- Per call `k`: every start before call `k`. -/
theorem hit_le (E : Environment Public Witness Publication Q A Ctx Seed) (slaw : Nat → Law (Seed × Seed))
    (n : Nat) (eps delta : ℚ) (heps : 0 ≤ eps) (hd : 0 ≤ delta) (hPF : PatchFreshBelow RP n slaw eps delta) (d : Draw Secrets Q A Seed) (H : Q → A) (k T : Nat) (hk : k < n)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o s, i ≤ k → OwnInv k (fun _ => False) s →
      (slaw k).mass (fun σ => HitK RP k T
        ((pscheduled RP E (fun _ => .simulated) (setCoins d k σ) C c st ss i j o).runFrom H s).journal)
        ≤ T * eps + delta := by
  have h0 : 0 ≤ (T : ℚ) * eps + delta := add_nonneg (mul_nonneg (Nat.cast_nonneg T) heps) hd
  induction C with
  | stop b =>
    intro c st ss i j o s _ _
    apply mass_le_of_false _ _ _ h0
    intro σ h
    obtain ⟨⟨o', q, hm, _⟩, _⟩ := h
    simp [pscheduled, PTrace.runFrom, auxOf] at hm
  | ask q next ih =>
    intro c st ss i j o s hik hs
    have hs' : OwnInv k (fun _ => False) { s with reads := (q, .requester) :: s.reads } := hs
    refine le_trans (mass_mono _ _ _ (fun σ h => ?_))
      (ih (effective s.patches H q) c (RP.base.observeRead q (effective s.patches H q) st)
        (RP.base.simObserveRead q (effective s.patches H q) ss) i j o _ hik hs')
    simp only [pscheduled, runFrom_read_eq] at h
    have h2 := hitK_cons RP k T _ _ h
    exact hitK_append RP k T _ _ (fun o' q' hm => by
      obtain ⟨_, a, ha⟩ := hitList_owner s.patches .requester q o' q' k hm
      exact hs q a ha) h2
  | call r deliver next ih =>
    intro c st ss i j o s hik hs
    rcases Nat.lt_or_ge i k with hlt | hge
    · let a := (pcheckedCall RP .simulated d i c r st ss).runFrom H s
      have hsa : OwnInv k (fun _ => False) a.final :=
        (run_noProg k (fun _ => False) H _ (noProg_pchecked RP k i (by omega) d c r st ss) s hs).1
      refine le_trans (mass_mono _ _ _ (fun σ h => ?_))
        (ih (if deliver then some a.result.1 else none) c a.result.2.1 a.result.2.2 (i+1) j o a.final
          (by omega) hsa)
      simp only [pscheduled] at h
      rw [pchecked_setCoins RP d k i σ (by omega)] at h
      have h2 := hitK_bind RP k T H _ _ s (noProg_pchecked RP k i (by omega) d c r st ss) hs h
      simp only [mark_journal] at h2
      exact hitK_cons RP k T _ _ h2
    · have e : i = k := by omega
      rw [e]
      exact core_le RP E slaw n eps delta hPF d H k T hk r deliver next c st ss j o s hs
  | prove x w next ih =>
    intro c st ss i j o s hik hs
    let A0 : PTrace Public Request Publication Q A Ctx (Reply Publication × Store × SimStore) :=
      embed (external RP.base (.ownProver o) (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
        then E.ownProve c x w (d.ownCoins o) else .done none) st ss)
    let a := A0.runFrom H s
    have hsa : OwnInv k (fun _ => False) a.final := (run_noProg k (fun _ => False) H _ (noProg_embed k _) s hs).1
    refine le_trans (mass_mono _ _ _ (fun σ h => ?_))
      (ih a.result.1 c a.result.2.1 a.result.2.2 i j (o+1) a.final hik hsa)
    simp only [pscheduled] at h
    have h2 := hitK_bind RP k T H A0 _ s (noProg_embed k _) hs h
    simp only [mark_journal] at h2
    exact hitK_cons RP k T _ _ h2
  | submit code next ih =>
    intro c st ss i j o s hik hs
    let A0 : PTrace Public Request Publication Q A Ctx (Publication × Store × SimStore) :=
      embed (external RP.base .requester code st ss)
    let a := A0.runFrom H s
    let B0 : PTrace Public Request Publication Q A Ctx (Bool × Store × SimStore) :=
      embed (external RP.base (.verifier j) (E.verify a.result.1) a.result.2.1 a.result.2.2)
    let b := B0.runFrom H a.final
    have hsa : OwnInv k (fun _ => False) a.final := (run_noProg k (fun _ => False) H _ (noProg_embed k _) s hs).1
    have hsb : OwnInv k (fun _ => False) b.final :=
      (run_noProg k (fun _ => False) H _ (noProg_embed k _) a.final hsa).1
    refine le_trans (mass_mono _ _ _ (fun σ h => ?_))
      (ih b.result.1 c b.result.2.1 b.result.2.2 i (j+1) o b.final hik hsb)
    simp only [pscheduled] at h
    have h2 := hitK_bind RP k T H A0 _ s (noProg_embed k _) hs h
    have h3 := hitK_bind RP k T H B0 _ a.final (noProg_embed k _) hsa h2
    simp only [mark_journal] at h3
    exact hitK_cons RP k T _ _ h3
  | advance proposed next ih =>
    intro c st ss i j o s hik hs
    refine le_trans (mass_mono _ _ _ (fun σ h => ?_)) (ih (E.contextStep c proposed) st ss i j o s hik hs)
    simp only [pscheduled, mark_journal] at h
    exact hitK_cons RP k T _ _ h


variable (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)

/-- Bounded union: the predecessor helper unnecessarily required every ordinal. -/
theorem mass_exists_below {X : Type} (law : Law X) (P : Nat → X → Prop) (B : ℚ) :
    ∀ n : Nat, (∀ k, k < n → law.mass (P k) ≤ B) →
      law.mass (fun x => ∃ k, k < n ∧ P k x) ≤ n * B
  | 0, _ => by
    rw [mass_zero law _ (fun x ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero k))]
    simp
  | n+1, h => by
    have h1 := mass_mono law (fun x => ∃ k, k < n+1 ∧ P k x)
      (fun x => (∃ k, k < n ∧ P k x) ∨ P n x) (fun x ⟨k, hk, hp⟩ => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
        · exact Or.inl ⟨k, hk, hp⟩
        · exact Or.inr (hk ▸ hp))
    have h2 := mass_or_le law (fun x => ∃ k, k < n ∧ P k x) (P n)
    have h3 := mass_exists_below law P B n (fun k hk => h k (by omega))
    have h4 := h n (Nat.lt_succ_self n)
    push_cast
    linarith

/-- THE GENERIC B3 BOUND (larger event). With call `k`'s simulator coins
independent of the rest (`CoinResample`), the provider premise `PatchFresh`,
at most `T` reads in all and at most `n` honest-call requests on the law's support:
the mass of a hidden read is at most `n * (T * eps + delta)`. -/
theorem hidden_read_le (law : Law (Draw Secrets Q A Seed)) (slaw : Nat → Law (Seed × Seed)) (eps delta : ℚ) (n : Nat)
    (heps : 0 ≤ eps) (hd : 0 ≤ delta) (hC : CoinResample law slaw) (hPF : PatchFreshBelow RP n slaw eps delta)
    (C : Campaign Public Witness Request Publication Q A Ctx) (T : Nat)
    (hb : ∀ d ∈ law.weights.map Prod.fst, nReads (entries (simJournal RP E ctx C d)) ≤ T ∧
      requestCount (entries (simJournal RP E ctx C d)) ≤ n) :
    law.mass (fun d => HiddenRead RP (simJournal RP E ctx C d)) ≤ n * (T * eps + delta) := by
  have step : ∀ k, k < n → law.mass (fun d => HitK RP k T (simJournal RP E ctx C d)) ≤ T * eps + delta := by
    intro k hk
    rw [hC k]
    have h1 := wsum_le (T * eps + delta) law.weights
      (fun d => (slaw k).mass (fun σ => HitK RP k T (simJournal RP E ctx C (setCoins d k σ)))) law.nonnegative
      (fun z _ => hit_le RP E slaw n eps delta heps hd hPF z.1 z.1.oracle k T hk C ctx _ _ 0 0 0 OracleState.empty
        (Nat.zero_le k) (fun q a h => by simp [OracleState.empty, findPatch] at h))
    rw [law.normalized, one_mul] at h1
    exact h1
  refine le_trans (mass_mono_support law _ (fun d => ∃ k, k < n ∧ HitK RP k T (simJournal RP E ctx C d)) ?_)
    (mass_exists_below law (fun k d => HitK RP k T (simJournal RP E ctx C d)) _ n step)
  intro d hd h
  obtain ⟨o, q, k, hm, hs⟩ := h
  obtain ⟨hT, hn⟩ := hb d hd
  have hk : k < 0 + requestCount (entries (simJournal RP E ctx C d)) :=
    owner_lt RP E d d.oracle C ctx _ _ 0 0 0 OracleState.empty
      (fun q a k h => by simp [OracleState.empty, findPatch] at h) o q k hm
  exact ⟨k, by omega, ⟨o, q, hm, hs⟩, hT⟩

/-- B3 for `HiddenPatchFailureC`, for any extractor. -/
theorem b3_le (V : PublicParser Public Statement Nullifier) (Rel : Public → W' → Prop)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (law : Law (Draw Secrets Q A Seed)) (slaw : Nat → Law (Seed × Seed)) (eps delta : ℚ) (n : Nat)
    (heps : 0 ≤ eps) (hd : 0 ≤ delta) (hC : CoinResample law slaw) (hPF : PatchFreshBelow RP n slaw eps delta)
    (C : Campaign Public Witness Request Publication Q A Ctx) (T : Nat)
    (hb : ∀ d ∈ law.weights.map Prod.fst, nReads (entries (simJournal RP E ctx C d)) ≤ T ∧
      requestCount (entries (simJournal RP E ctx C d)) ≤ n) :
    law.mass (fun d => HiddenPatchFailureC RP V Rel extract (simJournal RP E ctx C d)) ≤ n * (T * eps + delta) :=
  le_trans (mass_mono law _ _ (fun d h => hiddenC_sub RP V Rel extract _ h))
    (hidden_read_le RP E ctx law slaw eps delta n heps hd hC hPF C T hb)


end
#check @PatchFreshBelow
#check @core_le
#check @hit_le
#check @hidden_read_le
#check @b3_le
#print axioms core_le
#print axioms hit_le
#print axioms hidden_read_le
#print axioms b3_le
end AspisRR.BlitzB3fix.Hidden
