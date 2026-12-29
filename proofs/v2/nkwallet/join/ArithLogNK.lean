import nkwallet.join.ArithPrefixNK
import nkwallet.join.MatchRealNK
import nkwallet.join.Log14NK

/-!
# V2-PIN-8 Exact `log12` (`logOfNK (pin8Oracle H)`) Fixed-Point and Merkle Layer Correspondence (`ArithLogNK`)

Ports `arith10/ArithLog.lean` onto `OnlineNK` (`fillNK`, `nextNK`, `neededNK`), `ReorderNK.logOfNK`,
`RealArithInstanceNK.realArithNK`, `RealCausalNK`, and `HeaderTransport.pin8Oracle`.
-/

noncomputable section
namespace V2.NKWallet.Join.ArithLogNK

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online Wire Wire.Joint V2.MultiRho3 V2.Coupling.R3.FieldOrder
open V2.Coupling.Fifteen.Arith (rowBlk)
open V2.Coupling.NK.R3.Stop12
open V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.RealArithNK V2.NKWallet.Mask.CausalNK V2.NKWallet.Mask.HeaderTransport
open V2.NKWallet.Join.OnlineNK V2.NKWallet.Join.ReorderNK V2.NKWallet.Join.Helper3NK
open V2.NKWallet.Join.RealArithInstanceNK V2.NKWallet.Join.RealCausalNK V2.NKWallet.Join.MatchRealNK
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

local instance : NeZero (2 * N - 1) := ⟨by decide⟩
local notation "e₀" => Cost2.v2EquivF_comp

theorem pin8Oracle_treeKey (H : MultiRho3.Hash) (req : Request) (w : Coins) (L : Log)
    (t : Forest.Tree) (v : Vertex) :
    pin8Oracle H (treeKey req w L t v) = H (treeKey req w L t v) := by
  unfold pin8Oracle treeKey
  obtain ⟨av, rfl⟩ := vertex.surjective v
  rw [Equiv.symm_apply_apply]
  cases av with
  | inl u =>
    rw [swapHeader8_of_len_ne]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn, octets]
    rcases t with ⟨i, j⟩
    fin_cases j <;> simp [Forest.width]
  | inr qp =>
    rw [swapHeader8_of_len_ne]
    simp [branch, octets]

theorem fill_not_mem (e : Fin orderF ≃ F) (c : Request) (w : Coins) (f : Bytes → Digest)
    (m : ℕ) (p : Fin m → Event) (l : Log) (ev : Event)
    (h : ∀ j : Fin m, p j ≠ ev) :
    fillNK e c w f m p l ev = l ev := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    unfold fillNK
    rw [ih (Fin.tail p) _ (fun j => h j.succ)]
    exact Function.update_of_ne (h 0).symm _ _

private theorem fill_congr' (e : Fin orderF ≃ F) (c : Request) (w : Coins) (f : Bytes → Digest)
    {a b : ℕ} (hab : a = b) (pa : Fin a → Event) (pb : Fin b → Event)
    (h : ∀ j : Fin a, pa j = pb ⟨j.val, hab ▸ j.isLt⟩) (l : Log) :
    fillNK e c w f a pa l = fillNK e c w f b pb l := by
  subst hab
  congr 1; funext j; exact h j

/-- `Online.fill` splits cleanly at any index `n1 ≤ n1 + n2`. -/
theorem fill_split (e : Fin orderF ≃ F) (c : Request) (w : Coins) (f : Bytes → Digest)
    (n1 n2 : ℕ) (p : Fin (n1 + n2) → Event) (l : Log) :
    fillNK e c w f (n1 + n2) p l =
      fillNK e c w f n2 (fun j => p ⟨n1 + j.val, by omega⟩)
        (fillNK e c w f n1 (fun i => p ⟨i.val, by omega⟩) l) := by
  induction n1 generalizing l with
  | zero =>
    exact fill_congr' e c w f (Nat.zero_add n2) p _ (fun j => by congr 1; apply Fin.ext; simp) l
  | succ n1 ih =>
    let p' : Fin ((n1 + n2) + 1) → Event := fun j => p ⟨j.val, by omega⟩
    rw [fill_congr' e c w f (show n1 + 1 + n2 = (n1 + n2) + 1 by omega) p p' (fun _ => rfl) l]
    conv_lhs => unfold fillNK
    dsimp only
    rw [ih (Fin.tail p') _]
    have htail1 : (fun j : Fin n2 => Fin.tail p' ⟨n1 + j.val, by omega⟩) =
        fun j => p ⟨n1 + 1 + j.val, by omega⟩ := by
      funext j; dsimp [Fin.tail, Fin.succ, p']; congr 1; apply Fin.ext; dsimp; omega
    have htail2 : (fun i : Fin n1 => Fin.tail p' ⟨i.val, by omega⟩) =
        Fin.tail (fun i : Fin (n1 + 1) => p ⟨i.val, by omega⟩) := by
      funext i; rfl
    rw [htail1, htail2]
    rfl

/-- Prefix of `logOf` strictly before `ev` in `Online.order`. -/
def logBefore (e : Fin orderF ≃ F) (H : MultiRho3.Hash) (req : Request) (w : Coins)
    (ev : Event) : Log :=
  fillNK e req w H (time ev) (fun j => Online.order.symm ⟨j.val, lt_trans j.isLt (Online.order ev).isLt⟩)
    (fun _ => none)

/-- `logBefore ev` agrees with `logOf` on every strictly earlier event `j`. -/
theorem logBefore_eq_logOf (e : Fin orderF ≃ F) (H : MultiRho3.Hash) (req : Request) (w : Coins)
    (ev j : Event) (hj : time j < time ev) :
    logBefore e H req w ev j = logOfNK e H req w j := by
  let t := time ev
  let rem := 8 * widthAttempt - t
  have hsum : t + rem = 8 * widthAttempt := by
    have := (Online.order ev).isLt; dsimp [t, rem, time]; omega
  have hlog : logOfNK e H req w =
      fillNK e req w H (t + rem) (fun k => Online.order.symm ⟨k.val, by omega⟩) (fun _ => none) := by
    unfold logOfNK
    have : ∀ (a b : ℕ) (hab : a = b) (pa : Fin a → Event) (pb : Fin b → Event),
        (∀ u : Fin a, pa u = pb ⟨u.val, hab ▸ u.isLt⟩) →
        fillNK e req w H a pa (fun _ => none) = fillNK e req w H b pb (fun _ => none) := by
      rintro a _ rfl pa pb h; congr 1; funext u; exact h u
    exact this _ _ hsum.symm _ _ (fun _ => rfl)
  rw [hlog, fill_split]
  symm
  apply fill_not_mem
  intro k heq
  have hk := congrArg Online.order heq
  rw [Equiv.apply_symm_apply] at hk
  have hval := congrArg Fin.val hk
  dsimp [time, t] at hj hval
  omega

/-- At `ev`, `logOf` evaluates `Online.next` on `logBefore ev` and hashes with `H`. -/
theorem logOf_at (e : Fin orderF ≃ F) (H : MultiRho3.Hash) (req : Request) (w : Coins)
    (ev : Event) :
    logOfNK e H req w ev =
      (nextNK e req w (logBefore e H req w ev) ev).map (fun b => (b, H b)) := by
  let t := time ev
  let rem := 8 * widthAttempt - (t + 1)
  have ht_lt : t < 8 * widthAttempt := (Online.order ev).isLt
  have hsum : t + (1 + rem) = 8 * widthAttempt := by omega
  have hlog : logOfNK e H req w =
      fillNK e req w H (t + (1 + rem)) (fun k => Online.order.symm ⟨k.val, by omega⟩) (fun _ => none) := by
    unfold logOfNK
    have : ∀ (a b : ℕ) (hab : a = b) (pa : Fin a → Event) (pb : Fin b → Event),
        (∀ u : Fin a, pa u = pb ⟨u.val, hab ▸ u.isLt⟩) →
        fillNK e req w H a pa (fun _ => none) = fillNK e req w H b pb (fun _ => none) := by
      rintro a _ rfl pa pb h; congr 1; funext u; exact h u
    exact this _ _ hsum.symm _ _ (fun _ => rfl)
  rw [hlog, fill_split]
  have hrem_split : fillNK e req w H (1 + rem)
      (fun j : Fin (1 + rem) => Online.order.symm ⟨t + j.val, by omega⟩)
      (logBefore e H req w ev) ev =
      (nextNK e req w (logBefore e H req w ev) ev).map (fun b => (b, H b)) := by
    let p1 : Fin (rem + 1) → Event := fun j => Online.order.symm ⟨t + j.val, by omega⟩
    rw [fill_congr' e req w H (Nat.add_comm 1 rem) _ p1 (fun _ => rfl) _]
    conv_lhs => unfold fillNK
    dsimp only
    have hp0 : p1 0 = ev := by
      dsimp only [p1, Fin.val_zero, Nat.add_zero]
      have : (⟨t, ht_lt⟩ : Fin (8 * widthAttempt)) = Online.order ev := Fin.ext rfl
      rw [this, Equiv.symm_apply_apply]
    rw [fill_not_mem]
    · rw [hp0, record, Function.update_self]
      cases nextNK e req w (logBefore e H req w ev) ev with
      | none => rfl
      | some b => rfl
    · intro j heq
      have hk := congrArg Online.order heq
      dsimp only [Fin.tail, Fin.succ, p1] at hk
      rw [Equiv.apply_symm_apply] at hk
      have hval := congrArg Fin.val hk
      dsimp [t, time] at hval
      omega
  exact hrem_split

/-! ### 2. Causality of `Online.next` on `realArith` (fixed-point equation for `logOf`) -/

private theorem needed_congr_of_past (e : Fin orderF ≃ F) (w : Coins) (l₁ l₂ : Log)
    (b : Event) (same : ∀ j, time j < time b → l₁ j = l₂ j) :
    neededNK e w l₁ (attemptOf b) (Joint.step b) ↔ neededNK e w l₂ (attemptOf b) (Joint.step b) := by
  have fwd (l s : Log) (eq : ∀ j, time j < time b → l j = s j)
      (h : neededNK e w s (attemptOf b) (Joint.step b)) : neededNK e w l (attemptOf b) (Joint.step b) := by
    have old (i : Fin 8) (k : Fin 245)
        (hi : i < attemptOf b ∨ (i = attemptOf b ∧ k.val < Joint.step b)) :
        replies l i k = replies s i k :=
      congrArg (fun v : Option (Bytes × Digest) => (v.map Prod.snd).getD 0)
        (eq _ (priorRead i k b hi))
    have eqTo : TrialHash.agreeTo (replies l (attemptOf b)) (replies s (attemptOf b)) (Joint.step b) :=
      fun k hk => old _ k (.inr ⟨rfl, hk⟩)
    have ready := TrialHash.enabledPast e _ _ _ _ le_rfl eqTo ⟨h.2.1, h.2.2.1⟩
    have late (hl : 221 ≤ Joint.step b) := challengePast _ _ (fun k hk => eqTo k (hk.trans_le hl))
    refine ⟨⟨h.1.1, ?_⟩, ready.1, ready.2, ?_, ?_⟩
    · intro j hj
      rw [verdict12, show replies l j = replies s j from funext fun k => old j k (.inl hj)]
      exact h.1.2 j hj
    · intro hl; rw [late hl]; exact h.2.2.2.1 hl
    · intro hl; rw [verdict12, late (by omega)]; exact h.2.2.2.2 hl
  exact ⟨fwd l₂ l₁ (fun j hj => (same j hj).symm), fwd l₁ l₂ same⟩

/-- For any `Request` built from `realArith` on a `ValidPayment`, `Online.next` at `ev`
depends only on events strictly before `ev` in `Online.order`. -/
theorem next_congr_of_past (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFnNK) (hv : ValidPaymentRowsNK a.statement t actOf) (w : Coins) (l₁ l₂ : Log)
    (ev : Event) (same : ∀ j, time j < time ev → l₁ j = l₂ j) :
    let req : Request := ⟨a.bytes, realArithNK e a t actOf⟩
    nextNK e req w l₁ ev = nextNK e req w l₂ ev := by
  intro req
  have hneed := needed_congr_of_past e w l₁ l₂ ev same
  rcases ev with ⟨⟨i, tr⟩, v⟩ | ⟨i, m⟩
  · -- Tree event
    have hgate : neededNK e w l₁ i (if tr = 2 then 200 else 0) ↔
        neededNK e w l₂ i (if tr = 2 then 200 else 0) := by
      simpa [attemptOf, Joint.step, tick] using hneed
    simp only [nextNK]
    by_cases hg : neededNK e w l₁ i (if tr = 2 then 200 else 0)
    · rw [ite_eq_left hg, ite_eq_left (hgate.mp hg)]
      apply congrArg some
      unfold treeKey
      obtain ⟨q, rfl⟩ := vertex.surjective v
      rcases q with u | q
      · simp only [Equiv.symm_apply_apply]
        apply congrArg (· ++ octets (w.salt (i, tr) u))
        apply congrArg ([0x10, Forest.tag (i, tr)] ++ ·)
        apply congrArg List.ofFn
        funext k
        unfold leafBytes
        fin_cases tr
        · simp [req, realArithNK]
        · change (if (1 : Fin 3) = 0 then _ else if (1 : Fin 3) = 1 then _ else _) =
              if (1 : Fin 3) = 0 then _ else if (1 : Fin 3) = 1 then _ else _
          simp only [show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
          have hsec : req.arithmetic.second (w.expansion i) (replies l₁ i) =
              req.arithmetic.second (w.expansion i) (replies l₂ i) := by
            apply realArithNK_second_causal e a t actOf
            intro j hj
            exact congrArg (fun x : Option (Bytes × Digest) => (x.map Prod.snd).getD 0)
              (same (.inr (i, j)) (Joint.priorRead_t1 i j (vertex (.inl u)) hj))
          rw [hsec]
        · change (if (2 : Fin 3) = 0 then _ else if (2 : Fin 3) = 1 then _ else _) =
              if (2 : Fin 3) = 0 then _ else if (2 : Fin 3) = 1 then _ else _
          simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false]
          have hfold : req.arithmetic.folded (w.expansion i) (replies l₁ i) =
              req.arithmetic.folded (w.expansion i) (replies l₂ i) := by
            have hagree : TrialHash.agreeTo (replies l₁ i) (replies l₂ i) 13 := by
              intro j hj
              exact congrArg (fun x : Option (Bytes × Digest) => (x.map Prod.snd).getD 0)
                (same (.inr (i, j)) (priorRead i j (treeAt i 2 (vertex (.inl u)))
                  (.inr ⟨rfl, show j.val < 200 by omega⟩)))
            have hlate : ∀ k : Fin 245, 134 ≤ k.val → k.val < 200 → replies l₁ i k = replies l₂ i k := by
              intro k _ hk
              exact congrArg (fun x : Option (Bytes × Digest) => (x.map Prod.snd).getD 0)
                (same (.inr (i, k)) (priorRead i k (treeAt i 2 (vertex (.inl u)))
                  (.inr ⟨rfl, hk⟩)))
            exact realArithNK_folded_causal_open e a t actOf (w.expansion i) hagree hlate
          rw [hfold]
      · simp only [Equiv.symm_apply_apply]
        have hlt_l : time (treeAt i tr (Forest.left q)) < time (treeAt i tr (vertex (.inr q))) := by
          rw [treeTime, treeTime]
          have eq : (vertex (.inr q)).val = q.val := rfl
          have hl : (Forest.left q).val = 2 * q.val + 1 := rfl
          have h : q.val < 2097151 := q.isLt
          have hN : N = 2097152 := rfl
          simp only [eq, hl]; omega
        have hlt_r : time (treeAt i tr (Forest.right q)) < time (treeAt i tr (vertex (.inr q))) := by
          rw [treeTime, treeTime]
          have eq : (vertex (.inr q)).val = q.val := rfl
          have hr : (Forest.right q).val = 2 * q.val + 2 := rfl
          have h : q.val < 2097151 := q.isLt
          have hN : N = 2097152 := rfl
          simp only [eq, hr]; omega
        have hl := same _ hlt_l
        have hr := same _ hlt_r
        simp only [answer, treeAt] at hl hr ⊢
        rw [hl, hr]
    · rw [ite_eq_right hg, ite_eq_right (mt hgate.mpr hg)]
  · -- Transcript event
    have hgate : neededNK e w l₁ i m.val ↔ neededNK e w l₂ i m.val := by
      simpa [attemptOf, Joint.step, tick] using hneed
    simp only [nextNK]
    by_cases hg : neededNK e w l₁ i m.val
    · rw [ite_eq_left hg, ite_eq_left (hgate.mp hg)]
      have hagree : TrialHash.agreeTo (replies l₁ i) (replies l₂ i) m.val := by
        intro j hj
        exact congrArg (fun x : Option (Bytes × Digest) => (x.map Prod.snd).getD 0)
          (same (.inr (i, j)) (priorRead i j (readAt i m) (.inr ⟨rfl, hj⟩)))
      have hop := operation_agreeTo e (replies l₁ i) (replies l₂ i) m.val hagree
      have hpar := parentAt_agreeTo e (replies l₁ i) (replies l₂ i) m.val hagree
      have hv_eq : (if h : m.val = 0 then root l₁ i 0 else
          replies l₁ i ⟨parentAt (stops e (replies l₁ i)) m.val,
            (backwards _ _ h).trans m.isLt⟩) =
          (if h : m.val = 0 then root l₂ i 0 else
          replies l₂ i ⟨parentAt (stops e (replies l₂ i)) m.val,
            (backwards _ _ h).trans m.isLt⟩) := by
        split_ifs with h0
        · have ht0 : time (treeAt i 0 ⟨0, by decide⟩) < time (readAt i m) := by
            rw [treeTime, readTime]; simp [h0]
          exact congrArg (fun x : Option (Bytes × Digest) => (x.map Prod.snd).getD 0) (same _ ht0)
        · have hlt := backwards (stops e (replies l₁ i)) m.val h0
          have hfin : (⟨parentAt (stops e (replies l₁ i)) m.val, hlt.trans m.isLt⟩ : Fin 245) =
              ⟨parentAt (stops e (replies l₂ i)) m.val,
                (backwards _ _ h0).trans m.isLt⟩ := Fin.ext hpar
          rw [← hfin]
          exact hagree _ hlt
      unfold Online.transcript
      dsimp only
      rw [hv_eq, hop]
      cases hcase : operation (stops e (replies l₂ i)) m.val with
      | start => rfl
      | reseedAt => rfl
      | readAt tail => rfl
      | skip => rfl
      | absorb r =>
        dsimp only
        cases hsh : Exchange.shape r with
        | none => simp only [Option.map_none]
        | some tn =>
          rcases tn with ⟨tag, n⟩
          have hloc := valid (stops e (replies l₂ i)) m
          rw [hcase] at hloc
          have hbody_eq : Online.body req w l₁ i r n = Online.body req w l₂ i r n := by
            unfold Online.body
            by_cases hr4 : r = 4
            · rw [ite_eq_left hr4, ite_eq_left hr4]
              have hm13 : m.val = 13 := by rw [hr4] at hloc; exact hloc.1
              have ht1 : time (treeAt i 1 ⟨0, by decide⟩) < time (readAt i m) := by
                rw [treeTime, readTime]; simp [hm13]
              exact congrArg octets (congrArg (fun x : Option (Bytes × Digest) => (x.map Prod.snd).getD 0) (same _ ht1))
            · rw [ite_eq_right hr4, ite_eq_right hr4]
              by_cases hr31 : r = 31
              · rw [ite_eq_left hr31, ite_eq_left hr31]
              · rw [ite_eq_right hr31, ite_eq_right hr31]
                have hbody : ∀ k, k < (if r = 33 then 60 else n / 4) →
                    req.arithmetic.body (w.expansion i) (replies l₁ i) r k =
                      req.arithmetic.body (w.expansion i) (replies l₂ i) r k :=
                  fun k hk => realArithNK_body_causal e a t actOf hv (w.expansion i) hsh hloc ⟨hr4, hr31⟩
                    (fun j hj _ => hagree j hj) (hgate.mp hg).2.2.1 (hgate.mp hg).2.2.2.1 k hk
                by_cases hr33 : r = 33
                · rw [ite_eq_left hr33, ite_eq_left hr33]
                  have hm200 : m.val = 200 := by rw [hr33] at hloc; exact hloc.1
                  have ht2 : time (treeAt i 2 ⟨0, by decide⟩) < time (readAt i m) := by
                    rw [treeTime, readTime]; simp [hm200]
                  have hrt2 : root l₁ i 2 = root l₂ i 2 :=
                    congrArg (fun x : Option (Bytes × Digest) => (x.map Prod.snd).getD 0) (same _ ht2)
                  rw [hrt2]
                  apply congrArg (octets (root l₂ i 2) ++ ·)
                  unfold Online.words; apply congrArg List.flatten; apply congrArg List.ofFn; funext k
                  rw [hbody k.val (by rw [ite_eq_left hr33]; exact k.isLt)]
                · rw [ite_eq_right hr33, ite_eq_right hr33]
                  unfold Online.words; apply congrArg List.flatten; apply congrArg List.ofFn; funext k
                  rw [hbody k.val (by rw [ite_eq_right hr33]; exact k.isLt)]
          simp only [Option.map_some, hbody_eq]
    · rw [ite_eq_right hg, ite_eq_right (mt hgate.mpr hg)]

/-- Exact fixed-point equation for `MultiRho3.logOf` on any `ValidPayment`:
every event `ev` in `L = logOf e H req w` equals `(nextNK e req w L ev).map (fun b => (b, H b))`. -/
theorem logOf_fixpoint (e : Fin orderF ≃ F) (H : MultiRho3.Hash)
    (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFnNK) (hv : ValidPaymentRowsNK a.statement t actOf)
    (w : Coins) (ev : Event) :
    let req : Request := ⟨a.bytes, realArithNK e a t actOf⟩
    let L := logOfNK e H req w
    L ev = (nextNK e req w L ev).map (fun b => (b, H b)) := by
  intro req L
  dsimp only [L]
  rw [logOf_at]
  rw [next_congr_of_past e a t actOf hv w (logBefore e H req w ev) (logOfNK e H req w) ev
    (fun j hj => logBefore_eq_logOf e H req w ev j hj)]

/-! ### 3. Exact Merkle tree correspondence for all 3 trees (`t = 0, 1, 2`) -/

def treeTag (t : Fin 3) : U8 :=
  if t = 0 then aspis_core.r0.merkle.C1_TAG
  else if t = 1 then aspis_core.r0.merkle.C2_TAG
  else 114#u8

theorem byte_treeTag (i : Fin 8) (t : Fin 3) :
    byte (treeTag t) = Forest.tag (i, t) := by
  fin_cases t <;> simp [treeTag, Forest.tag, aspis_core.r0.merkle.C1_TAG, aspis_core.r0.merkle.C2_TAG, byte]

theorem saltBlock_eq_saltWord (H : MultiRho3.Hash) (p : Forest.Derivation.Public)
    (s : Digest) (i : Fin 8) (t : Fin 3) (u : Leaf) :
    let D := H (List.ofFn p.bytes)
    let salt_seed := rowBlk H p s i ⟨7 + t.val, by omega⟩
    saltBlock (V2.Coupling.block ∘ H) salt_seed u.val = V2.Coupling.block (saltWord H p D s (i, t) u) := by
  intro D salt_seed
  unfold saltBlock saltWord
  simp only [Function.comp_apply, salt_seed, rowBlk, V2.Coupling.roundtrip]
  have hidx : oldTape H p D s (Forest.Derivation.treeIndex (i, t)) =
      MultiRho3.row H p D s i ⟨7 + t.val, by omega⟩ := by
    fin_cases t <;> (unfold Forest.Derivation.treeIndex; rw [MultiRho3.rowAt])
  rw [hidx]

/-- Leaf digest equality: `ProverRefine4.leafDigest (V2.Coupling.block ∘ H)` matches `H (treeKey ...)` for all 3 trees. -/
theorem leafDigest_eq_treeKey (H : MultiRho3.Hash) (p : Forest.Derivation.Public)
    (s : Digest) (i : Fin 8) (t : Fin 3) (u : Leaf)
    (req : Request) (L : Log) (π : Equiv.Perm Observer.Expansion) (e : Fin orderF ≃ F)
    (payload : Bytes)
    (hpay : payload = List.ofFn (leafBytes req.arithmetic ((permSeed π e p (H (List.ofFn p.bytes)) H s).expansion i) (replies L i) (i, t) u)) :
    let W := permSeed π e p (H (List.ofFn p.bytes)) H s
    let salt_seed := rowBlk H p s i ⟨7 + t.val, by omega⟩
    ProverRefine4.leafDigest (V2.Coupling.block ∘ H) (treeTag t) salt_seed u.val payload =
      V2.Coupling.block (H (treeKey req W L (i, t) (vertex (.inl u)))) := by
  intro W salt_seed
  unfold ProverRefine4.leafDigest treeKey
  rw [Equiv.symm_apply_apply, byte_treeTag i t, saltBlock_eq_saltWord H p s i t u, hpay]
  simp only [Function.comp_apply, V2.Coupling.roundtrip, W, permSeed]

/-- 0-based `Vertex` of Merkle layer `d ≤ 21`, horizontal index `j < 2 ^ (21 - d)`. -/
def heapVertex (d : ℕ) (hd : d ≤ 21) (j : ℕ) (hj : j < 2 ^ (21 - d)) : Vertex :=
  ⟨2 ^ (21 - d) + j - 1, by
    have hpow : 2 ^ (21 - d) ≤ 2 ^ 21 := Nat.pow_le_pow_right (by decide) (by omega)
    change 2 ^ (21 - d) + j - 1 < 2 * 2097152 - 1
    omega⟩

/-- Full Merkle tree equality for any tree `t : Fin 3`: every layer `d ≤ 21` and index
`j < 2 ^ (21 - d)` in `fullMerkleLayer (V2.Coupling.block ∘ H) leaves` equals `V2.Coupling.block (answer L ...)`! -/
theorem merkle_layer_eq_log
    (H : MultiRho3.Hash) (a : Online.Input) (tw : IOP.Witness M)
    (actOf : ActiveFnNK) (hv : ValidPaymentRowsNK a.statement tw actOf)
    (w : Coins) (i : Fin 8) (t : Fin 3) (leaves : ℕ → Block)
    (hneed : neededNK e₀ w (logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a tw actOf⟩ w) i (if t = 2 then 200 else 0))
    (hleaf : ∀ u : Leaf,
      leaves u.val = V2.Coupling.block (H (treeKey ⟨a.bytes, realArithNK e₀ a tw actOf⟩ w
        (logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a tw actOf⟩ w) (i, t) (vertex (.inl u))))) :
    let req : Request := ⟨a.bytes, realArithNK e₀ a tw actOf⟩
    let L := logOfNK e₀ (pin8Oracle H) req w
    ∀ (d : ℕ) (hd : d ≤ 21) (j : ℕ) (hj : j < 2 ^ (21 - d)),
      fullMerkleLayer (V2.Coupling.block ∘ H) leaves d j = V2.Coupling.block (answer L (.inl ((i, t), heapVertex d hd j hj))) := by
  intro req L d
  induction d with
  | zero =>
    intro hd j hj
    have hv_eq : heapVertex 0 hd j hj = vertex (.inl ⟨j, hj⟩) := by
      apply Fin.ext
      change 2 ^ 21 + j - 1 = (N - 1) + j
      change 2 ^ 21 + j - 1 = (2097152 - 1) + j
      omega
    rw [fullMerkleLayer, hleaf ⟨j, hj⟩, hv_eq]
    have hfix := logOf_fixpoint e₀ (pin8Oracle H) a tw actOf hv w (.inl ((i, t), vertex (.inl ⟨j, hj⟩)))
    dsimp only at hfix
    change _ = V2.Coupling.block (answer (logOfNK e₀ (pin8Oracle H) req w) (.inl ((i, t), vertex (.inl ⟨j, hj⟩))))
    rw [answer, hfix, nextNK, ite_eq_left hneed]
    simp only [Option.map_some, Option.getD_some, pin8Oracle_treeKey]
  | succ d ih =>
    intro hd j hj
    have hd' : d ≤ 21 := by omega
    have hpow : 2 ^ (21 - d) = 2 * 2 ^ (21 - (d + 1)) := by
      rw [show 21 - d = (21 - (d + 1)) + 1 by omega, pow_succ, mul_comm]
    have hj0 : 2 * j < 2 ^ (21 - d) := by omega
    have hj1 : 2 * j + 1 < 2 ^ (21 - d) := by omega
    have hq_lt : 2 ^ (21 - (d + 1)) + j - 1 < N - 1 := by
      have h1 : 2 ^ (21 - (d + 1)) ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) (by omega)
      change 2 ^ (21 - (d + 1)) + j - 1 < 2097152 - 1
      omega
    let q : Parent := ⟨2 ^ (21 - (d + 1)) + j - 1, hq_lt⟩
    have hv_eq : heapVertex (d + 1) hd j hj = vertex (.inr q) := by
      apply Fin.ext; rfl
    have hpos : 0 < 2 ^ (21 - (d + 1)) := Nat.two_pow_pos _
    have hleft : heapVertex d hd' (2 * j) hj0 = left q := by
      apply Fin.ext; change 2 ^ (21 - d) + 2 * j - 1 = 2 * (2 ^ (21 - (d + 1)) + j - 1) + 1; omega
    have hright : heapVertex d hd' (2 * j + 1) hj1 = right q := by
      apply Fin.ext; change 2 ^ (21 - d) + (2 * j + 1) - 1 = 2 * (2 ^ (21 - (d + 1)) + j - 1) + 2; omega
    rw [fullMerkleLayer, ih hd' (2 * j) hj0, ih hd' (2 * j + 1) hj1, hleft, hright, hv_eq]
    have hfix := logOf_fixpoint e₀ (pin8Oracle H) a tw actOf hv w (.inl ((i, t), vertex (.inr q)))
    dsimp only at hfix
    change merkleNode (V2.Coupling.block ∘ H) _ _ = V2.Coupling.block (answer (logOfNK e₀ (pin8Oracle H) req w) (.inl ((i, t), vertex (.inr q))))
    conv_rhs => rw [answer, hfix, nextNK, ite_eq_left hneed]
    simp only [Option.map_some, Option.getD_some, pin8Oracle_treeKey, Online.parent,
      merkleNode, Function.comp_apply, V2.Coupling.roundtrip]
    rfl

/-- Exact Merkle root equality for tree `t : Fin 3`. -/
theorem merkle_root_eq_log
    (H : MultiRho3.Hash) (a : Online.Input) (tw : IOP.Witness M)
    (actOf : ActiveFnNK) (hv : ValidPaymentRowsNK a.statement tw actOf)
    (w : Coins) (i : Fin 8) (t : Fin 3) (leaves : ℕ → Block)
    (hneed : neededNK e₀ w (logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a tw actOf⟩ w) i (if t = 2 then 200 else 0))
    (hleaf : ∀ u : Leaf,
      leaves u.val = V2.Coupling.block (H (treeKey ⟨a.bytes, realArithNK e₀ a tw actOf⟩ w
        (logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a tw actOf⟩ w) (i, t) (vertex (.inl u))))) :
    let req : Request := ⟨a.bytes, realArithNK e₀ a tw actOf⟩
    let L := logOfNK e₀ (pin8Oracle H) req w
    fullMerkleLayer (V2.Coupling.block ∘ H) leaves 21 0 = V2.Coupling.block (root L i t) := by
  intro req L
  have h := merkle_layer_eq_log H a tw actOf hv w i t leaves hneed hleaf 21 le_rfl 0 (by decide)
  have hv0 : heapVertex 21 le_rfl 0 (by decide) = ⟨0, by decide⟩ := Fin.ext (by decide)
  simpa only [hv0, root] using h

/-- Exact Merkle sibling-layer equality: `value (fullMerkleLayer ... n j) = Wire.layer L i t n j`
for every `n < 21` and `j < 2 ^ (21 - n)`. -/
theorem merkle_sibling_layer_eq_log
    (H : MultiRho3.Hash) (a : Online.Input) (tw : IOP.Witness M)
    (actOf : ActiveFnNK) (hv : ValidPaymentRowsNK a.statement tw actOf)
    (w : Coins) (i : Fin 8) (t : Fin 3) (leaves : ℕ → Block)
    (hneed : neededNK e₀ w (logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a tw actOf⟩ w) i (if t = 2 then 200 else 0))
    (hleaf : ∀ u : Leaf,
      leaves u.val = V2.Coupling.block (H (treeKey ⟨a.bytes, realArithNK e₀ a tw actOf⟩ w
        (logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a tw actOf⟩ w) (i, t) (vertex (.inl u)))))
    (n : ℕ) (hn : n < 21) (j : ℕ) (hj : j < 2 ^ (21 - n)) :
    let req : Request := ⟨a.bytes, realArithNK e₀ a tw actOf⟩
    let L := logOfNK e₀ (pin8Oracle H) req w
    value (fullMerkleLayer (V2.Coupling.block ∘ H) leaves n j) = Wire.layer L i t n j := by
  intro req L
  have hpow : 2 ^ (21 - n) = 2 * 2 ^ (20 - n) := by
    rw [show 21 - n = (20 - n) + 1 by omega, pow_succ, mul_comm]
  have hdivN : N / 2 ^ (n + 1) = 2 ^ (20 - n) := by
    change 2 ^ 21 / 2 ^ (n + 1) = 2 ^ (20 - n)
    rw [Nat.pow_div (by omega) (by decide)]
    congr 1; omega
  have hq_lt : 2 ^ (20 - n) + j / 2 - 1 < N - 1 := by
    have h1 : 2 ^ (20 - n) ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) (by omega)
    change 2 ^ (20 - n) + j / 2 - 1 < 2097152 - 1
    omega
  let q : Parent := ⟨2 ^ (20 - n) + j / 2 - 1, hq_lt⟩
  have hpos : 0 < 2 ^ (20 - n) := Nat.two_pow_pos _
  have hparent_eq : Fin.ofNat (2 * N - 1) (N / 2 ^ (n + 1) + j / 2 - 1) = vertex (.inr q) := by
    apply Fin.ext
    change (N / 2 ^ (n + 1) + j / 2 - 1) % (2 * N - 1) = 2 ^ (20 - n) + j / 2 - 1
    have hN : N = 2097152 := rfl
    have hlt_q : q.val < 2097151 := q.isLt
    change 2 ^ (20 - n) + j / 2 - 1 < 2097151 at hlt_q
    rw [hdivN, Nat.mod_eq_of_lt (by rw [hN]; omega)]
  have hfix := logOf_fixpoint e₀ (pin8Oracle H) a tw actOf hv w (.inl ((i, t), vertex (.inr q)))
  dsimp only at hfix
  have hheap : Wire.heap L i t (N / 2 ^ (n + 1) + j / 2) =
      branch (answer L (.inl ((i, t), Forest.left q))) (answer L (.inl ((i, t), Forest.right q))) := by
    dsimp only [L]
    rw [Wire.heap, Wire.keyAt, hparent_eq, hfix, nextNK, ite_eq_left hneed, Online.parent]
    rfl
  rw [Wire.layer, hheap]
  have hnode := merkle_layer_eq_log H a tw actOf hv w i t leaves hneed hleaf n (by omega) j hj
  rw [hnode, V2.Coupling.roundtrip]
  by_cases heven : j % 2 = 0
  · have hchild : heapVertex n (by omega) j hj = Forest.left q := by
      apply Fin.ext; change 2 ^ (21 - n) + j - 1 = 2 * (2 ^ (20 - n) + j / 2 - 1) + 1; omega
    rw [heven, hchild]
    simpa only [Nat.mul_zero, Nat.add_zero] using (Exchange.pieces _ _).1.symm
  · have hodd : j % 2 = 1 := by omega
    have hchild : heapVertex n (by omega) j hj = Forest.right q := by
      apply Fin.ext; change 2 ^ (21 - n) + j - 1 = 2 * (2 ^ (20 - n) + j / 2 - 1) + 2; omega
    rw [hodd, hchild]
    simpa only [Nat.mul_one] using (Exchange.pieces _ _).2.symm


#print axioms logOf_fixpoint
#print axioms merkle_layer_eq_log
#print axioms merkle_root_eq_log
#print axioms merkle_sibling_layer_eq_log
end V2.NKWallet.Join.ArithLogNK
