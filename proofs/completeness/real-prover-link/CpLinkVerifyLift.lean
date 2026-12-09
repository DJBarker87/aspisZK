import PlatformWord
import CpLinkVerifyFieldBridge
import CpLinkPackRounds
import ClientTowerAddRefine
import ClientEmbeddings
import ClientM31MulRefine
import ClientReduceRefine

/-! # Canonical-Preserving Cross-Emission Lift Framework (`ProverAspis` → `AspisX1`)

Provides `LiftOkWith tr P r1 r2` (and its typeclass specialization `LiftOk r1 r2`):
whenever `r1 = ok a`, we have `r2 = ok (tr a) ∧ P a`.

This threads canonicality (`CanonQM31` / `CanonWide` / `CanonWeights` / etc.)
uniformly through `Aeneas.Std.bind`, `loop`, `Array` / `Slice` / `Vec` indexing &
mutation, `ControlFlow`, and `core.result.Result` branching, enabling clean,
compositional proofs of the feature-flag-differing verifier stages
(`final_sumcheck_checks`, `prepare_packed`, `fold_sums`).

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section
namespace CpLink.VerifyBridge

open Aeneas Aeneas.Std Result
open PTOP.R2L.S8

/-! ## Section 1: Core `LiftOkWith` Combinators -/

/-- Whenever PA computation `r1` returns `ok a`, X1 computation `r2` returns `ok (tr a)`
and `a` satisfies the invariant `P`. -/
def LiftOkWith {α β : Type _} (tr : α → β) (P : α → Prop)
    (r1 : Result α) (r2 : Result β) : Prop :=
  ∀ a, r1 = ok a → r2 = ok (tr a) ∧ P a

theorem wp_to_ok_l {α : Type _} {m : Result α} {p : α → Prop}
    (h : m ⦃ p ⦄) : ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, (Aeneas.Std.WP.spec_ok v).mp h⟩
  | div => exact (Aeneas.Std.WP.spec_div.mp h).elim
  | vis e k => exact ((Aeneas.Std.WP.spec_vis e k).mp h).elim

theorem ok_inj_l {α : Type _} {a b : α} (h : (ok a : Result α) = ok b) : a = b :=
  (Aeneas.Std.WP.spec_ok b).mp (h ▸ (Aeneas.Std.WP.spec_ok a).mpr rfl)

theorem fail_ne_ok_l {α : Type _} (e : Error) (a : α) :
    (fail e : Result α) ≠ ok a := by
  intro h
  have hwp : (fail e : Result α) ⦃ fun _ => True ⦄ := h ▸ (Aeneas.Std.WP.spec_ok a).mpr trivial
  exact (Aeneas.Std.WP.spec_fail e).mp hwp

theorem ok_of_bind_ok_l {α β : Type _} {m : Result α} {k : α → Result β} {b : β}
    (h : Aeneas.Std.bind m k = ok b) : ∃ a, m = ok a ∧ k a = ok b := by
  cases m with
  | ret a => exact ⟨a, rfl, by rwa [bind_ok] at h⟩
  | div =>
    rw [Aeneas.Std.bind_div] at h
    have hwp : (div : Result β) ⦃ fun _ => True ⦄ := h ▸ (Aeneas.Std.WP.spec_ok b).mpr trivial
    exact False.elim ((Aeneas.Std.WP.spec_div).mp hwp)
  | vis e f =>
    rw [Aeneas.Std.bind_vis] at h
    have hwp : (vis e (fun x => Aeneas.Std.bind (f x) k) : Result β) ⦃ fun _ => True ⦄ :=
      h ▸ (Aeneas.Std.WP.spec_ok b).mpr trivial
    exact False.elim ((Aeneas.Std.WP.spec_vis e _).mp hwp)

theorem listN_eq_of_toList_eq_l {α : Type _} :
    ∀ {n : Nat} {a b : Aeneas.Data.ListN.ListN α n}, a.toList = b.toList → a = b
  | _, .nil, .nil, _ => rfl
  | _, .cons _ _, .cons _ _, h => by
    simp only [Aeneas.Data.ListN.ListN.toList, List.cons.injEq] at h
    rw [h.1, listN_eq_of_toList_eq_l h.2]

theorem array_eq_of_val_eq_l {α : Type _} {n : Usize} {a b : Array α n}
    (h : a.val = b.val) : a = b := by
  cases a; cases b
  congr
  exact listN_eq_of_toList_eq_l h

theorem LiftOkWith.ok {α β : Type _} {tr : α → β} {P : α → Prop} {a : α} (ha : P a) :
    LiftOkWith tr P (Result.ok a) (Result.ok (tr a)) := by
  intro a' h
  have := ok_inj_l h
  subst this
  exact ⟨rfl, ha⟩

theorem LiftOkWith.bind {α β γ δ : Type _}
    {tr1 : α → β} {P : α → Prop} {tr2 : γ → δ} {Q : γ → Prop}
    {r1 : Result α} {r2 : Result β} {k1 : α → Result γ} {k2 : β → Result δ}
    (hr : LiftOkWith tr1 P r1 r2)
    (hk : ∀ a, P a → LiftOkWith tr2 Q (k1 a) (k2 (tr1 a))) :
    LiftOkWith tr2 Q (Aeneas.Std.bind r1 k1) (Aeneas.Std.bind r2 k2) := by
  intro c hc
  obtain ⟨a, ha, hkc⟩ := ok_of_bind_ok_l hc
  obtain ⟨hr2, hPa⟩ := hr a ha
  rw [hr2, bind_ok]
  exact hk a hPa c hkc

theorem LiftOkWith.bind_eq {α γ δ : Type _}
    {tr2 : γ → δ} {Q : γ → Prop}
    {r : Result α} {k1 : α → Result γ} {k2 : α → Result δ}
    (hk : ∀ a, LiftOkWith tr2 Q (k1 a) (k2 a)) :
    LiftOkWith tr2 Q (Aeneas.Std.bind r k1) (Aeneas.Std.bind r k2) :=
  LiftOkWith.bind (tr1 := id) (P := fun _ => True) (fun _ h => ⟨h, trivial⟩) (fun a _ => hk a)

theorem LiftOkWith.of_eq {α : Type _} (r : Result α) :
    LiftOkWith id (fun _ => True) r r :=
  fun _ h => ⟨h, trivial⟩

theorem LiftOkWith.of_mapRes_canon {α β : Type _} {tr : α → β} {P : α → Prop}
    {r1 : Result α} {r2 : Result β}
    (heq : r2 = mapRes tr r1)
    (hP : ∀ a, r1 = Result.ok a → P a) :
    LiftOkWith tr P r1 r2 := by
  intro a ha
  rw [heq, ha, mapRes_ok]
  exact ⟨rfl, hP a ha⟩

theorem LiftOkWith.conseq {α β : Type _} {tr : α → β} {P Q : α → Prop}
    {r1 : Result α} {r2 : Result β}
    (h : LiftOkWith tr P r1 r2) (hPQ : ∀ a, P a → Q a) :
    LiftOkWith tr Q r1 r2 := by
  intro a ha
  obtain ⟨h2, hPa⟩ := h a ha
  exact ⟨h2, hPQ a hPa⟩

theorem LiftOkWith.ite {α β : Type _} {tr : α → β} {P : α → Prop}
    {c : Prop} [Decidable c] {t1 e1 : Result α} {t2 e2 : Result β}
    (ht : c → LiftOkWith tr P t1 t2)
    (he : ¬ c → LiftOkWith tr P e1 e2) :
    LiftOkWith tr P (if c then t1 else e1) (if c then t2 else e2) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact he hc

def mapCF2 {α β γ δ : Type _} (f : α → β) (g : γ → δ) :
    ControlFlow α γ → ControlFlow β δ
  | .cont a => .cont (f a)
  | .done c => .done (g c)

def predCF {α γ : Type _} (P : α → Prop) (Q : γ → Prop) : ControlFlow α γ → Prop
  | .cont a => P a
  | .done c => Q c

private theorem loop_step_l {α β : Type _} (f : α → Result (ControlFlow α β)) (a : α) :
    loop f a =
      Aeneas.Std.bind (f a) (fun cf => match cf with
        | .cont a' => loop f a'
        | .done r => ok r) := by
  rw [loop]
  cases f a with
  | ret cf => simp only [bind_ok]; cases cf <;> rfl
  | div => rfl
  | vis e k => rfl

theorem LiftOkWith.loop {α β γ δ : Type}
    {trS : α → β} {PS : α → Prop} {trR : γ → δ} {PR : γ → Prop}
    {b1 : α → Result (ControlFlow α γ)} {b2 : β → Result (ControlFlow β δ)}
    (hb : ∀ s, PS s → LiftOkWith (mapCF2 trS trR) (predCF PS PR) (b1 s) (b2 (trS s)))
    (s0 : α) (hs0 : PS s0) :
    LiftOkWith trR PR (Aeneas.Std.loop b1 s0) (Aeneas.Std.loop b2 (trS s0)) := by
  let Q : α → γ → Prop := fun s r =>
    PS s → Aeneas.Std.loop b2 (trS s) = Result.ok (trR r) ∧ PR r
  have hfix : ∀ s r, Aeneas.Std.loop b1 s = Result.ok r → Q s r := by
    apply Aeneas.Std.loop.fixpoint_induct (body := b1)
      (motive := fun f => ∀ s r, f s = Result.ok r → Q s r)
    · exact itree_admissible_ok Q
    · intro f hf s r hstep hs
      obtain ⟨cf, hcf, hrest⟩ := ok_of_bind_ok_l hstep
      obtain ⟨hb2, hPcf⟩ := hb s hs cf hcf
      rw [loop_step_l, hb2, bind_ok]
      cases cf with
      | done c =>
        have hrc : c = r := ok_inj_l hrest
        subst hrc
        exact ⟨rfl, hPcf⟩
      | cont s' =>
        exact hf s' r hrest hPcf
  intro r hr
  exact hfix s0 r hr hs0

/-! ## Section 2: `HasTr`, `HasCanon`, and `LiftOk` Typeclasses -/

class HasTr (α : Type _) (β : outParam (Type _)) where
  tr : α → β

class HasCanon (α : Type _) where
  canon : α → Prop

abbrev LiftOk {α β : Type _} [HasTr α β] [HasCanon α]
    (r1 : Result α) (r2 : Result β) : Prop :=
  LiftOkWith HasTr.tr HasCanon.canon r1 r2

-- Identity / plain Rust types
instance : HasTr Never Never := ⟨id⟩
instance : HasCanon Never := ⟨fun _ => True⟩
instance : HasTr Unit Unit := ⟨id⟩
instance : HasCanon Unit := ⟨fun _ => True⟩
instance : HasTr Bool Bool := ⟨id⟩
instance : HasCanon Bool := ⟨fun _ => True⟩
instance : HasTr U8 U8 := ⟨id⟩
instance : HasCanon U8 := ⟨fun _ => True⟩
instance : HasTr U16 U16 := ⟨id⟩
instance : HasCanon U16 := ⟨fun _ => True⟩
instance : HasTr U32 U32 := ⟨id⟩
instance : HasCanon U32 := ⟨fun _ => True⟩
instance : HasTr U64 U64 := ⟨id⟩
instance : HasCanon U64 := ⟨fun _ => True⟩
instance : HasTr Usize Usize := ⟨id⟩
instance : HasCanon Usize := ⟨fun _ => True⟩
instance : HasTr (core.ops.range.Range Usize) (core.ops.range.Range Usize) := ⟨id⟩
instance : HasCanon (core.ops.range.Range Usize) := ⟨fun _ => True⟩

-- Compound types
instance {α β γ δ : Type _} [HasTr α β] [HasTr γ δ] : HasTr (α × γ) (β × δ) :=
  ⟨fun p => (HasTr.tr p.1, HasTr.tr p.2)⟩
instance {α γ : Type _} [HasCanon α] [HasCanon γ] : HasCanon (α × γ) :=
  ⟨fun p => HasCanon.canon p.1 ∧ HasCanon.canon p.2⟩

instance {α β : Type _} [HasTr α β] : HasTr (Option α) (Option β) :=
  ⟨Option.map HasTr.tr⟩
instance {α : Type _} [HasCanon α] : HasCanon (Option α) :=
  ⟨fun o => match o with | none => True | some x => HasCanon.canon x⟩

instance {α β : Type _} {N : Usize} [HasTr α β] : HasTr (Array α N) (Array β N) :=
  ⟨mapArray HasTr.tr⟩
instance {α : Type _} {N : Usize} [HasCanon α] : HasCanon (Array α N) :=
  ⟨fun a => ∀ x ∈ a.val, HasCanon.canon x⟩

def mapSlice {α β : Type _} (f : α → β) (s : Slice α) : Slice β :=
  Slice.from (s.val.map f) (by simpa [List.length_map] using s.property)

def mapVec {α β : Type _} (f : α → β) (v : alloc.vec.Vec α) : alloc.vec.Vec β :=
  alloc.vec.Vec.from (v.val.map f) (by simpa [List.length_map] using v.property)

theorem mapSlice_val {α β : Type _} (f : α → β) (s : Slice α) :
    (mapSlice f s).val = s.val.map f :=
  Slice.from_val _ _

instance {α β : Type _} [HasTr α β] : HasTr (Slice α) (Slice β) :=
  ⟨mapSlice HasTr.tr⟩
instance {α : Type _} [HasCanon α] : HasCanon (Slice α) :=
  ⟨fun s => ∀ x ∈ s.val, HasCanon.canon x⟩

instance {α β : Type _} [HasTr α β] : HasTr (alloc.vec.Vec α) (alloc.vec.Vec β) :=
  ⟨mapVec HasTr.tr⟩
instance {α : Type _} [HasCanon α] : HasCanon (alloc.vec.Vec α) :=
  ⟨fun v => ∀ x ∈ v.val, HasCanon.canon x⟩

def mapCoreResult {α β ε₁ ε₂ : Type _} (f : α → β) (g : ε₁ → ε₂) :
    core.result.Result α ε₁ → core.result.Result β ε₂
  | .Ok a => .Ok (f a)
  | .Err e => .Err (g e)

instance {α β ε₁ ε₂ : Type _} [HasTr α β] [HasTr ε₁ ε₂] :
    HasTr (core.result.Result α ε₁) (core.result.Result β ε₂) :=
  ⟨mapCoreResult HasTr.tr HasTr.tr⟩
instance {α ε : Type _} [HasCanon α] : HasCanon (core.result.Result α ε) :=
  ⟨fun r => match r with | .Ok a => HasCanon.canon a | .Err _ => True⟩

instance {α β γ δ : Type _} [HasTr α β] [HasTr γ δ] :
    HasTr (ControlFlow α γ) (ControlFlow β δ) :=
  ⟨mapCF2 HasTr.tr HasTr.tr⟩
instance {α γ : Type _} [HasCanon α] [HasCanon γ] : HasCanon (ControlFlow α γ) :=
  ⟨predCF HasCanon.canon HasCanon.canon⟩

def mapOpsCF {α β γ δ : Type _} (f : α → β) (g : γ → δ) :
    core.ops.control_flow.ControlFlow α γ → core.ops.control_flow.ControlFlow β δ
  | .Continue c => .Continue (g c)
  | .Break b => .Break (f b)

instance {α β γ δ : Type _} [HasTr α β] [HasTr γ δ] :
    HasTr (core.ops.control_flow.ControlFlow α γ) (core.ops.control_flow.ControlFlow β δ) :=
  ⟨mapOpsCF HasTr.tr HasTr.tr⟩
instance {α γ : Type _} [HasCanon α] [HasCanon γ] :
    HasCanon (core.ops.control_flow.ControlFlow α γ) :=
  ⟨fun cf => match cf with | .Continue c => HasCanon.canon c | .Break b => HasCanon.canon b⟩

-- ProverAspis → AspisX1 domain types
instance : HasTr ProverAspis.aspis_core.field.CM31 AspisX1.aspis_core.field.CM31 := ⟨trCM31⟩
instance : HasCanon ProverAspis.aspis_core.field.CM31 := ⟨PVQM31.CanonCM31⟩

instance : HasTr ProverAspis.aspis_core.field.QM31 AspisX1.aspis_core.field.QM31 := ⟨trQM31⟩
instance : HasCanon ProverAspis.aspis_core.field.QM31 := ⟨PVQM31.CanonQM31⟩

instance : HasTr ProverAspis.aspis_core.field.wide_exact.WideExact
    AspisX1.aspis_core.field.wide_exact.WideExact := ⟨trWideExact⟩
instance : HasCanon ProverAspis.aspis_core.field.wide_exact.WideExact := ⟨CanonWide⟩

instance : HasTr ProverAspis.aspis_core.circle.SecureCirclePoint
    AspisX1.aspis_core.circle.SecureCirclePoint := ⟨trSecureCirclePoint⟩
instance : HasCanon ProverAspis.aspis_core.circle.SecureCirclePoint :=
  ⟨fun p => PVQM31.CanonQM31 p.x ∧ PVQM31.CanonQM31 p.y⟩

instance : HasTr ProverAspis.transport.Variant AspisX1.aspis_r1_cost_probe.transport.Variant :=
  ⟨trVariant⟩
instance : HasCanon ProverAspis.transport.Variant := ⟨fun _ => True⟩

instance : HasTr ProverAspis.verifier.Error AspisX1.aspis_r1_cost_probe.verifier.Error :=
  ⟨trError⟩
instance : HasCanon ProverAspis.verifier.Error := ⟨fun _ => True⟩

def trWeights (w : ProverAspis.weights.Weights) : AspisX1.aspis_r1_cost_probe.weights.Weights :=
  ⟨trVariant w.variant,
   mapArray (mapArray (mapArray trQM31)) w.factors,
   mapArray (mapArray trQM31) w.points,
   mapArray trQM31 w.extra⟩

def CanonWeights (w : ProverAspis.weights.Weights) : Prop :=
  HasCanon.canon w.factors ∧ HasCanon.canon w.points ∧ HasCanon.canon w.extra

instance : HasTr ProverAspis.weights.Weights AspisX1.aspis_r1_cost_probe.weights.Weights :=
  ⟨trWeights⟩
instance : HasCanon ProverAspis.weights.Weights := ⟨CanonWeights⟩

def trFastDot (d : ProverAspis.fast_pairing.canonical.Dot) :
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot :=
  ⟨d.sums⟩

def trKbyKDot (d : ProverAspis.fast_pairing.KbyKDot) :
    AspisX1.aspis_r1_cost_probe.fast_pairing.KbyKDot :=
  ⟨trFastDot d.dot, d.count⟩

def trEbyKDot (d : ProverAspis.fast_pairing.EbyKDot) :
    AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot :=
  ⟨trFastDot d.c0, trFastDot d.c1, d.count⟩

instance : HasTr ProverAspis.fast_pairing.canonical.Dot
    AspisX1.aspis_r1_cost_probe.fast_pairing.canonical.Dot := ⟨trFastDot⟩
instance : HasCanon ProverAspis.fast_pairing.canonical.Dot := ⟨fun _ => True⟩

instance : HasTr ProverAspis.fast_pairing.KbyKDot
    AspisX1.aspis_r1_cost_probe.fast_pairing.KbyKDot := ⟨trKbyKDot⟩
instance : HasCanon ProverAspis.fast_pairing.KbyKDot := ⟨fun _ => True⟩

instance : HasTr ProverAspis.fast_pairing.EbyKDot
    AspisX1.aspis_r1_cost_probe.fast_pairing.EbyKDot := ⟨trEbyKDot⟩
instance : HasCanon ProverAspis.fast_pairing.EbyKDot := ⟨fun _ => True⟩

/-! ## Section 3: Array / Slice / Vec / Try-Branch `LiftOk` Combinators -/

theorem mapArray_val {α β : Type _} {N : Usize} (f : α → β) (a : Array α N) :
    (mapArray f a).val = a.val.map f :=
  mapListN_toList f a.list

theorem mapArray_repeat {α β : Type _} {N : Usize} (f : α → β) (x : α) :
    mapArray f (Array.repeat N x) = Array.repeat N (f x) := by
  apply array_eq_of_val_eq_l
  rw [mapArray_val, Array.repeat_val, Array.repeat_val, List.map_replicate]

theorem canon_array_repeat {α : Type _} {N : Usize} [HasCanon α] {x : α} (hx : HasCanon.canon x) :
    HasCanon.canon (Array.repeat N x) := by
  intro y hy
  rw [Array.repeat_val, List.mem_replicate] at hy
  exact hy.2 ▸ hx

theorem LiftOk.array_index_usize {α β : Type _} {N : Usize} [HasTr α β] [HasCanon α]
    (a : Array α N) (i : Usize) (ha : HasCanon.canon a) :
    LiftOk (Array.index_usize a i) (Array.index_usize (HasTr.tr a) i) := by
  intro x hx
  unfold Array.index_usize at hx ⊢
  cases hget : a.val[i.val]? with
  | none =>
    have h1 : a[i]? = none := hget
    rw [h1] at hx
    exact absurd hx (fail_ne_ok_l _ _)
  | some y =>
    have h1 : a[i]? = some y := hget
    rw [h1] at hx
    have hxy : y = x := ok_inj_l hx
    subst hxy
    have h2 : (HasTr.tr a)[i]? = some (HasTr.tr y) := by
      change (mapArray HasTr.tr a).val[i.val]? = some (HasTr.tr y)
      rw [mapArray_val, List.getElem?_map, hget]; rfl
    rw [h2]
    exact ⟨rfl, ha y (List.mem_of_getElem? hget)⟩

private theorem mem_of_mem_set_l {α : Type _} :
    ∀ {l : List α} {i : Nat} {x y : α}, y ∈ l.set i x → y ∈ l ∨ y = x
  | [], _, _, _, h => by simp at h
  | _ :: t, 0, x, y, h => by
    simp only [List.set, List.mem_cons] at h
    rcases h with rfl | ht
    · exact Or.inr rfl
    · exact Or.inl (List.mem_cons_of_mem _ ht)
  | h0 :: t, i + 1, x, y, h => by
    simp only [List.set, List.mem_cons] at h
    rcases h with rfl | ht
    · exact Or.inl (List.mem_cons_self)
    · rcases mem_of_mem_set_l ht with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · exact Or.inr h2

theorem LiftOk.array_update {α β : Type _} {N : Usize} [HasTr α β] [HasCanon α]
    (a : Array α N) (i : Usize) (x : α)
    (ha : HasCanon.canon a) (hx : HasCanon.canon x) :
    LiftOk (Array.update a i x) (Array.update (HasTr.tr a) i (HasTr.tr x)) := by
  intro a' ha'
  have hlt : i.val < a.val.length := by
    by_contra hge
    have hnone : a[i]? = none := by
      change a.val[i.val]? = none
      exact List.getElem?_eq_none (Nat.le_of_not_lt hge)
    unfold Array.update at ha'
    rw [hnone] at ha'
    exact absurd ha' (fail_ne_ok_l _ _)
  obtain ⟨a1, ha1, ha1v⟩ := wp_to_ok_l (Array.update_spec a i x hlt)
  have h1 : a1 = a' := ok_inj_l (ha1.symm.trans ha')
  subst h1
  have hlt2 : i.val < (HasTr.tr a).length := by
    change i.val < (mapArray HasTr.tr a).val.length
    rw [mapArray_val, List.length_map]; exact hlt
  obtain ⟨a2, ha2, ha2v⟩ := wp_to_ok_l (Array.update_spec (HasTr.tr a) i (HasTr.tr x) hlt2)
  rw [ha2]
  have hset_eq : a2 = HasTr.tr a1 := by
    apply array_eq_of_val_eq_l
    rw [ha2v, ha1v]
    change ((mapArray HasTr.tr a).set i (HasTr.tr x)).val = (mapArray HasTr.tr (a.set i x)).val
    rw [Array.set_val_eq, mapArray_val, mapArray_val, Array.set_val_eq, List.map_set]
  refine ⟨by rw [hset_eq], ?_⟩
  intro y hy
  rw [ha1v, Array.set_val_eq] at hy
  rcases mem_of_mem_set_l hy with hy' | rfl
  · exact ha y hy'
  · exact hx

theorem LiftOk.array_index_mut_usize {α β γ δ : Type _} {N : Usize}
    [HasTr α β] [HasCanon α] [HasTr γ δ] [HasCanon γ]
    (a : Array α N) (i : Usize)
    {k1 : α × (α → Array α N) → Result γ}
    {k2 : β × (β → Array β N) → Result δ}
    (ha : HasCanon.canon a)
    (hk : ∀ x (b1 : α → Array α N) (b2 : β → Array β N),
      HasCanon.canon x →
      (∀ y, HasCanon.canon y → HasTr.tr (b1 y) = b2 (HasTr.tr y) ∧ HasCanon.canon (b1 y)) →
      LiftOk (k1 (x, b1)) (k2 (HasTr.tr x, b2))) :
    LiftOk (Aeneas.Std.bind (Array.index_mut_usize a i) k1)
           (Aeneas.Std.bind (Array.index_mut_usize (HasTr.tr a) i) k2) := by
  intro c hc
  obtain ⟨⟨x, b1⟩, hmut, hkc⟩ := ok_of_bind_ok_l hc
  unfold Array.index_mut_usize at hmut
  obtain ⟨x1, hx1, hret⟩ := ok_of_bind_ok_l hmut
  have hpeq : (x1, a.set i) = (x, b1) := ok_inj_l hret
  cases hpeq
  obtain ⟨hx2, hx1_canon⟩ := LiftOk.array_index_usize a i ha x hx1
  have hm2 : Array.index_mut_usize (HasTr.tr a) i = ok (HasTr.tr x, (HasTr.tr a).set i) := by
    unfold Array.index_mut_usize
    simp only [hx2, bind_tc_ok]
  rw [hm2, bind_ok]
  have hback : ∀ y, HasCanon.canon y →
      HasTr.tr (a.set i y) = (HasTr.tr a).set i (HasTr.tr y) ∧ HasCanon.canon (a.set i y) := by
    intro y hy
    refine ⟨?_, ?_⟩
    · apply array_eq_of_val_eq_l
      change (mapArray HasTr.tr (a.set i y)).val = ((mapArray HasTr.tr a).set i (HasTr.tr y)).val
      rw [mapArray_val, Array.set_val_eq, Array.set_val_eq, mapArray_val, List.map_set]
    · intro z hz
      rw [Array.set_val_eq] at hz
      rcases mem_of_mem_set_l hz with hz' | rfl
      · exact ha z hz'
      · exact hy
  exact hk x (a.set i) ((HasTr.tr a).set i) hx1_canon hback c hkc

theorem LiftOk.slice_index_usize {α β : Type _} [HasTr α β] [HasCanon α]
    (s : Slice α) (i : Usize) (hs : HasCanon.canon s) :
    LiftOk (Slice.index_usize s i) (Slice.index_usize (HasTr.tr s) i) := by
  intro x hx
  unfold Slice.index_usize at hx ⊢
  cases hget : s.val[i.val]? with
  | none =>
    have h1 : s[i]? = none := hget
    rw [h1] at hx
    exact absurd hx (fail_ne_ok_l _ _)
  | some y =>
    have h1 : s[i]? = some y := hget
    rw [h1] at hx
    have hxy : y = x := ok_inj_l hx
    subst hxy
    have h2 : (HasTr.tr s)[i]? = some (HasTr.tr y) := by
      change (mapSlice HasTr.tr s).val[i.val]? = some (HasTr.tr y)
      rw [mapSlice_val, List.getElem?_map, hget]; rfl
    rw [h2]
    exact ⟨rfl, hs y (List.mem_of_getElem? hget)⟩

theorem LiftOk.lift_to_slice {α β : Type _} {N : Usize} [HasTr α β] [HasCanon α]
    (a : Array α N) (ha : HasCanon.canon a) :
    LiftOk (lift (Array.to_slice a)) (lift (Array.to_slice (HasTr.tr a))) := by
  intro s hs
  have h1 : Array.to_slice a = s := ok_inj_l hs
  subst h1
  have heq : Array.to_slice (HasTr.tr a) = HasTr.tr (Array.to_slice a) := by
    apply Slice.ext
    change (Array.to_slice (mapArray HasTr.tr a)).val = (mapSlice HasTr.tr (Array.to_slice a)).val
    rw [mapSlice_val]
    simp only [Array.to_slice, Slice.from_val]
    exact mapArray_val HasTr.tr a
  refine ⟨by change ok (Array.to_slice (HasTr.tr a)) = ok (HasTr.tr (Array.to_slice a)); rw [heq], ?_⟩
  intro x hx
  simp only [Array.to_slice, Slice.from_val] at hx
  exact ha x hx

theorem LiftOk.try_branch {α β ε₁ ε₂ : Type _}
    [HasTr α β] [HasCanon α] [HasTr ε₁ ε₂] [HasCanon ε₁]
    (r : core.result.Result α ε₁) (hr : HasCanon.canon r) :
    LiftOk (core.result.Result.Insts.CoreOpsTry.branch r)
           (core.result.Result.Insts.CoreOpsTry.branch (HasTr.tr r)) := by
  cases r with
  | Ok a =>
    intro cf hcf
    have h1 := ok_inj_l hcf
    subst h1
    exact ⟨rfl, hr⟩
  | Err e =>
    intro cf hcf
    have h1 := ok_inj_l hcf
    subst h1
    exact ⟨rfl, trivial⟩

theorem LiftOk.from_residual {α β ε₁ ε₂ : Type _}
    [HasTr α β] [HasCanon α] [HasTr ε₁ ε₂] [HasCanon ε₁]
    (residual : core.result.Result Never ε₁) :
    LiftOk
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        α (core.convert.FromSame ε₁) residual)
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        β (core.convert.FromSame ε₂) (HasTr.tr residual)) := by
  cases residual with
  | Ok i => cases i
  | Err e =>
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      core.convert.FromSame core.convert.FromSame.from
    dsimp only [HasTr.tr, mapCoreResult]
    simp only [bind_tc_ok]
    intro r hr
    have h1 := ok_inj_l hr
    subst h1
    exact ⟨rfl, trivial⟩

/-! ## Section 4: Canonicality & `LiftOk` for All Base Field Operations -/

theorem canon_qm31_zero : PVQM31.CanonQM31 ProverAspis.aspis_core.field.QM31.ZERO :=
  PVQM31.qm31_zero_canon

theorem canon_qm31_one : PVQM31.CanonQM31 ProverAspis.aspis_core.field.QM31.ONE :=
  PVQM31.qm31_one_canon

theorem canon_wide_zero : CanonWide ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO := by
  unfold ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO
  exact ⟨PVQM31.qm31_zero_canon, PVQM31.qm31_zero_canon⟩

theorem canon_wide_one : CanonWide ProverAspis.aspis_core.field.wide_exact.WideExact.ONE := by
  unfold ProverAspis.aspis_core.field.wide_exact.WideExact.ONE
  exact ⟨PVQM31.qm31_one_canon, PVQM31.qm31_zero_canon⟩

theorem trQM31_one :
    trQM31 ProverAspis.aspis_core.field.QM31.ONE = AspisX1.aspis_core.field.QM31.ONE := by
  simp only [trQM31, trCM31, ProverAspis.aspis_core.field.QM31.ONE, AspisX1.aspis_core.field.QM31.ONE,
    ProverAspis.aspis_core.field.M31.ONE, AspisX1.aspis_core.field.M31.ONE,
    ProverAspis.aspis_core.field.M31.ZERO, AspisX1.aspis_core.field.M31.ZERO]

theorem trQM31_zero_l :
    trQM31 ProverAspis.aspis_core.field.QM31.ZERO = AspisX1.aspis_core.field.QM31.ZERO := by
  simp only [trQM31, trCM31, ProverAspis.aspis_core.field.QM31.ZERO, AspisX1.aspis_core.field.QM31.ZERO,
    ProverAspis.aspis_core.field.CM31.ZERO, AspisX1.aspis_core.field.CM31.ZERO,
    ProverAspis.aspis_core.field.M31.ZERO, AspisX1.aspis_core.field.M31.ZERO]

theorem trWideExact_one :
    trWideExact ProverAspis.aspis_core.field.wide_exact.WideExact.ONE =
    AspisX1.aspis_core.field.wide_exact.WideExact.ONE := by
  unfold trWideExact ProverAspis.aspis_core.field.wide_exact.WideExact.ONE
    AspisX1.aspis_core.field.wide_exact.WideExact.ONE
  dsimp only
  rw [trQM31_one, trQM31_zero_l]

theorem m31_add_lift (a b : U32) (ha : PVQM31.CanonM31 a) (hb : PVQM31.CanonM31 b) :
    LiftOkWith id PVQM31.CanonM31
      (ProverAspis.aspis_core.field.M31.add a b)
      (AspisX1.aspis_core.field.M31.add a b) := by
  intro z hz
  obtain ⟨z', hz', hcz', _⟩ := PVQM31.m31_add_refines a b ha hb
  have hEq : z' = z := ok_inj_l (hz'.symm.trans hz)
  subst hEq
  rw [← pa_m31_add_eq_x1, hz']
  exact ⟨rfl, hcz'⟩

theorem m31_sub_lift (a b : U32) (ha : PVQM31.CanonM31 a) (hb : PVQM31.CanonM31 b) :
    LiftOkWith id PVQM31.CanonM31
      (ProverAspis.aspis_core.field.M31.sub a b)
      (AspisX1.aspis_core.field.M31.sub a b) := by
  intro z hz
  obtain ⟨z', hz', hcz', _⟩ := PVQM31.m31_sub_refines a b ha hb
  have hEq : z' = z := ok_inj_l (hz'.symm.trans hz)
  subst hEq
  rw [← pa_m31_sub_eq_x1, hz']
  exact ⟨rfl, hcz'⟩

theorem m31_mul_lift (a b : U32) (ha : PVQM31.CanonM31 a) (hb : PVQM31.CanonM31 b) :
    LiftOkWith id PVQM31.CanonM31
      (ProverAspis.aspis_core.field.M31.mul a b)
      (AspisX1.aspis_core.field.M31.mul a b) := by
  intro z hz
  obtain ⟨z', hz', hcz', _⟩ := PVQM31.m31_mul_refines a b ha hb
  have hEq : z' = z := ok_inj_l (hz'.symm.trans hz)
  subst hEq
  rw [← pa_m31_mul_eq_x1, hz']
  exact ⟨rfl, hcz'⟩

theorem m31_double_lift (a : U32) (ha : PVQM31.CanonM31 a) :
    LiftOkWith id PVQM31.CanonM31
      (ProverAspis.aspis_core.field.M31.double a)
      (AspisX1.aspis_core.field.M31.double a) := by
  intro z hz
  obtain ⟨z', hz', hcz', _⟩ := PVQM31.m31_double_refines a ha
  have hEq : z' = z := ok_inj_l (hz'.symm.trans hz)
  subst hEq
  rw [← pa_m31_double_eq_x1, hz']
  exact ⟨rfl, hcz'⟩

theorem cm31_add_lift (a b : ProverAspis.aspis_core.field.CM31)
    (ha : PVQM31.CanonCM31 a) (hb : PVQM31.CanonCM31 b) :
    LiftOk (ProverAspis.aspis_core.field.CM31.add a b)
           (AspisX1.aspis_core.field.CM31.add (HasTr.tr a) (HasTr.tr b)) := by
  intro z hz
  obtain ⟨z', hz', hcz', _⟩ := PVQM31.cm31_add_refines a b ha hb
  have hEq : z' = z := ok_inj_l (hz'.symm.trans hz)
  subst hEq
  change AspisX1.aspis_core.field.CM31.add (trCM31 a) (trCM31 b) = ok (trCM31 z') ∧ _
  rw [pa_cm31_add_eq_x1, hz', mapRes_ok]
  exact ⟨rfl, hcz'⟩

theorem cm31_sub_lift (a b : ProverAspis.aspis_core.field.CM31)
    (ha : PVQM31.CanonCM31 a) (hb : PVQM31.CanonCM31 b) :
    LiftOk (ProverAspis.aspis_core.field.CM31.sub a b)
           (AspisX1.aspis_core.field.CM31.sub (HasTr.tr a) (HasTr.tr b)) := by
  intro z hz
  obtain ⟨z', hz', hcz', _⟩ := PVQM31.cm31_sub_refines a b ha hb
  have hEq : z' = z := ok_inj_l (hz'.symm.trans hz)
  subst hEq
  change AspisX1.aspis_core.field.CM31.sub (trCM31 a) (trCM31 b) = ok (trCM31 z') ∧ _
  rw [pa_cm31_sub_eq_x1, hz', mapRes_ok]
  exact ⟨rfl, hcz'⟩

theorem qm31_add_lift (a b : ProverAspis.aspis_core.field.QM31)
    (ha : PVQM31.CanonQM31 a) (hb : PVQM31.CanonQM31 b) :
    LiftOk (ProverAspis.aspis_core.field.QM31.add a b)
           (AspisX1.aspis_core.field.QM31.add (HasTr.tr a) (HasTr.tr b)) := by
  intro z hz
  obtain ⟨z', hz', hcz', _⟩ := PVQM31.qm31_add_refines a b ha hb
  have hEq : z' = z := ok_inj_l (hz'.symm.trans hz)
  subst hEq
  change AspisX1.aspis_core.field.QM31.add (trQM31 a) (trQM31 b) = ok (trQM31 z') ∧ _
  rw [pa_qm31_add_eq_x1, hz', mapRes_ok]
  exact ⟨rfl, hcz'⟩

theorem qm31_sub_lift (a b : ProverAspis.aspis_core.field.QM31)
    (ha : PVQM31.CanonQM31 a) (hb : PVQM31.CanonQM31 b) :
    LiftOk (ProverAspis.aspis_core.field.QM31.sub a b)
           (AspisX1.aspis_core.field.QM31.sub (HasTr.tr a) (HasTr.tr b)) := by
  intro z hz
  obtain ⟨z', hz', hcz', _⟩ := PVQM31.qm31_sub_refines a b ha hb
  have hEq : z' = z := ok_inj_l (hz'.symm.trans hz)
  subst hEq
  change AspisX1.aspis_core.field.QM31.sub (trQM31 a) (trQM31 b) = ok (trQM31 z') ∧ _
  rw [pa_qm31_sub_eq_x1, hz', mapRes_ok]
  exact ⟨rfl, hcz'⟩

theorem qm31_mul_m31_lift (a : ProverAspis.aspis_core.field.QM31) (s : U32)
    (ha : PVQM31.CanonQM31 a) (hs : PVQM31.CanonM31 s) :
    LiftOk (ProverAspis.aspis_core.field.QM31.mul_m31 a s)
           (AspisX1.aspis_core.field.QM31.mul_m31 (HasTr.tr a) s) := by
  intro z hz
  obtain ⟨z', hz', hcz', _⟩ := PVQM31.qm31_mul_m31_refines a s ha hs
  have hEq : z' = z := ok_inj_l (hz'.symm.trans hz)
  subst hEq
  change AspisX1.aspis_core.field.QM31.mul_m31 (trQM31 a) s = ok (trQM31 z') ∧ _
  rw [pa_qm31_mul_m31_eq_x1, hz', mapRes_ok]
  exact ⟨rfl, hcz'⟩

theorem qm31_mul_lift (a b : ProverAspis.aspis_core.field.QM31)
    (ha : PVQM31.CanonQM31 a) (hb : PVQM31.CanonQM31 b) :
    LiftOk (ProverAspis.aspis_core.field.QM31.mul a b)
           (AspisX1.aspis_core.field.QM31.mul (HasTr.tr a) (HasTr.tr b)) := by
  intro z hz
  obtain ⟨z', hz', hx1, hcz'⟩ := pa_qm31_mul_eq_x1 a b ha hb
  have hEq : z' = z := ok_inj_l (hz'.symm.trans hz)
  subst hEq
  exact ⟨hx1, hcz'⟩

theorem qm31_square_lift (a : ProverAspis.aspis_core.field.QM31)
    (ha : PVQM31.CanonQM31 a) :
    LiftOk (ProverAspis.aspis_core.field.QM31.square a)
           (AspisX1.aspis_core.field.QM31.square (HasTr.tr a)) := by
  intro z hz
  obtain ⟨z', hz', hx1, hcz'⟩ := pa_qm31_square_eq_x1 a ha
  have hEq : z' = z := ok_inj_l (hz'.symm.trans hz)
  subst hEq
  exact ⟨hx1, hcz'⟩

theorem wide_from_qm31_lift (q : ProverAspis.aspis_core.field.QM31) (hq : PVQM31.CanonQM31 q) :
    LiftOk (ProverAspis.aspis_core.field.wide_exact.WideExact.from_qm31 q)
           (AspisX1.aspis_core.field.wide_exact.WideExact.from_qm31 (HasTr.tr q)) := by
  intro w hw
  change AspisX1.aspis_core.field.wide_exact.WideExact.from_qm31 (trQM31 q) = ok (trWideExact w) ∧ _
  rw [pa_wide_from_qm31_eq_x1, hw, mapRes_ok]
  refine ⟨rfl, ?_⟩
  unfold ProverAspis.aspis_core.field.wide_exact.WideExact.from_qm31 at hw
  have hcq := canonical_qm31_of_canon q hq
  rw [hcq, bind_ok] at hw
  have hweq := ok_inj_l hw
  rw [← hweq]
  exact ⟨hq, PVQM31.qm31_zero_canon⟩

theorem wide_add_lift (a b : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (ha : CanonWide a) (hb : CanonWide b) :
    LiftOk (ProverAspis.aspis_core.field.wide_exact.WideExact.add a b)
           (AspisX1.aspis_core.field.wide_exact.WideExact.add (HasTr.tr a) (HasTr.tr b)) := by
  intro w hw
  change AspisX1.aspis_core.field.wide_exact.WideExact.add (trWideExact a) (trWideExact b) = ok (trWideExact w) ∧ _
  rw [pa_wide_add_eq_x1, hw, mapRes_ok]
  refine ⟨rfl, ?_⟩
  unfold ProverAspis.aspis_core.field.wide_exact.WideExact.add at hw
  obtain ⟨c0, hc0, hw⟩ := ok_of_bind_ok_l hw
  obtain ⟨c1, hc1, hw⟩ := ok_of_bind_ok_l hw
  obtain ⟨c0', hc0', hcc0, _⟩ := PVQM31.qm31_add_refines a.c0 b.c0 ha.1 hb.1
  obtain ⟨c1', hc1', hcc1, _⟩ := PVQM31.qm31_add_refines a.c1 b.c1 ha.2 hb.2
  have h0 : c0' = c0 := ok_inj_l (hc0'.symm.trans hc0)
  have h1 : c1' = c1 := ok_inj_l (hc1'.symm.trans hc1)
  have hweq := ok_inj_l hw
  rw [← hweq, ← h0, ← h1]
  exact ⟨hcc0, hcc1⟩

theorem wide_sub_lift (a b : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (ha : CanonWide a) (hb : CanonWide b) :
    LiftOk (ProverAspis.aspis_core.field.wide_exact.WideExact.sub a b)
           (AspisX1.aspis_core.field.wide_exact.WideExact.sub (HasTr.tr a) (HasTr.tr b)) := by
  intro w hw
  change AspisX1.aspis_core.field.wide_exact.WideExact.sub (trWideExact a) (trWideExact b) = ok (trWideExact w) ∧ _
  rw [pa_wide_sub_eq_x1, hw, mapRes_ok]
  refine ⟨rfl, ?_⟩
  unfold ProverAspis.aspis_core.field.wide_exact.WideExact.sub at hw
  obtain ⟨c0, hc0, hw⟩ := ok_of_bind_ok_l hw
  obtain ⟨c1, hc1, hw⟩ := ok_of_bind_ok_l hw
  obtain ⟨c0', hc0', hcc0, _⟩ := PVQM31.qm31_sub_refines a.c0 b.c0 ha.1 hb.1
  obtain ⟨c1', hc1', hcc1, _⟩ := PVQM31.qm31_sub_refines a.c1 b.c1 ha.2 hb.2
  have h0 : c0' = c0 := ok_inj_l (hc0'.symm.trans hc0)
  have h1 : c1' = c1 := ok_inj_l (hc1'.symm.trans hc1)
  have hweq := ok_inj_l hw
  rw [← hweq, ← h0, ← h1]
  exact ⟨hcc0, hcc1⟩

theorem wide_mul_m31_lift (a : ProverAspis.aspis_core.field.wide_exact.WideExact) (s : U32)
    (ha : CanonWide a) (hs : PVQM31.CanonM31 s) :
    LiftOk (ProverAspis.aspis_core.field.wide_exact.WideExact.mul_m31 a s)
           (AspisX1.aspis_core.field.wide_exact.WideExact.mul_m31 (HasTr.tr a) s) := by
  intro w hw
  change AspisX1.aspis_core.field.wide_exact.WideExact.mul_m31 (trWideExact a) s = ok (trWideExact w) ∧ _
  rw [pa_wide_mul_m31_eq_x1, hw, mapRes_ok]
  refine ⟨rfl, ?_⟩
  unfold ProverAspis.aspis_core.field.wide_exact.WideExact.mul_m31 at hw
  obtain ⟨m, hm, hw⟩ := ok_of_bind_ok_l hw
  have hcm : PVQM31.CanonM31 m := by
    have hp_nz : ProverAspis.aspis_core.field.P.val ≠ 0 := by
      unfold ProverAspis.aspis_core.field.P; decide
    have hspec := U32.rem_spec (x := s) (y := ProverAspis.aspis_core.field.P) hp_nz
    obtain ⟨r', hr', hr'v⟩ := wp_to_ok_l hspec
    have hreq : r' = m := ok_inj_l (hr'.symm.trans hm)
    subst hreq
    unfold PVQM31.CanonM31
    rw [hr'v]
    have hp_eq : ProverAspis.aspis_core.field.P.val = 2147483647 := by
      unfold ProverAspis.aspis_core.field.P; decide
    rw [hp_eq]
    exact Nat.mod_lt s.val (by omega)
  obtain ⟨c0, hc0, hw⟩ := ok_of_bind_ok_l hw
  obtain ⟨c1, hc1, hw⟩ := ok_of_bind_ok_l hw
  obtain ⟨c0', hc0', hcc0, _⟩ := PVQM31.qm31_mul_m31_refines a.c0 m ha.1 hcm
  obtain ⟨c1', hc1', hcc1, _⟩ := PVQM31.qm31_mul_m31_refines a.c1 m ha.2 hcm
  have h0 : c0' = c0 := ok_inj_l (hc0'.symm.trans hc0)
  have h1 : c1' = c1 := ok_inj_l (hc1'.symm.trans hc1)
  have hweq := ok_inj_l hw
  rw [← hweq, ← h0, ← h1]
  exact ⟨hcc0, hcc1⟩

theorem wide_mul_qm31_lift (a : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (s : ProverAspis.aspis_core.field.QM31)
    (ha : CanonWide a) (hs : PVQM31.CanonQM31 s) :
    LiftOk (ProverAspis.aspis_core.field.wide_exact.WideExact.mul_qm31 a s)
           (AspisX1.aspis_core.field.wide_exact.WideExact.mul_qm31 (HasTr.tr a) (HasTr.tr s)) := by
  intro w hw
  obtain ⟨w', hw', hx1, hcw'⟩ := pa_wide_mul_qm31_eq_x1 a s ha hs
  have hEq : w' = w := ok_inj_l (hw'.symm.trans hw)
  subst hEq
  exact ⟨hx1, hcw'⟩

theorem wide_mul_lift (a b : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (ha : CanonWide a) (hb : CanonWide b) :
    LiftOk (ProverAspis.aspis_core.field.wide_exact.WideExact.mul a b)
           (AspisX1.aspis_core.field.wide_exact.WideExact.mul (HasTr.tr a) (HasTr.tr b)) := by
  intro w hw
  obtain ⟨w', hw', hx1, hcw'⟩ := pa_wide_mul_eq_x1 a b ha hb
  have hEq : w' = w := ok_inj_l (hw'.symm.trans hw)
  subst hEq
  exact ⟨hx1, hcw'⟩

theorem wide_from_le_bytes_lift (bytes : Slice U8) :
    LiftOk (ProverAspis.aspis_core.field.wide_exact.WideExact.from_le_bytes bytes)
           (AspisX1.aspis_core.field.wide_exact.WideExact.from_le_bytes bytes) := by
  intro o ho
  change AspisX1.aspis_core.field.wide_exact.WideExact.from_le_bytes bytes =
    ok (Option.map trWideExact o) ∧ _
  rw [eq_WideExact_from_le_bytes, ho, mapRes_ok]
  refine ⟨rfl, ?_⟩
  cases o with
  | none => trivial
  | some w => exact pa_wide_from_le_bytes_canon bytes w ho

/-! ## Section 5: `Transcript` & `sampler.qm31_sample` & `claims_bytes` `LiftOk` -/

def trTranscript {H1 H2 : Type _} (h2 : H2) (t : ProverAspis.transcript.Transcript H1) :
    AspisX1.aspis_r1_cost_probe.transcript.Transcript H2 :=
  ⟨t.state, h2⟩

theorem transcript_resume_lift {H1 H2 : Type _}
    (d1 : ProverAspis.aspis_core.digest.Digest32 H1)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2)
    (h1 : H1) (h2 : H2) (st : Array U8 32#usize) :
    LiftOkWith (trTranscript h2) (fun t => t.hash = h1)
      (ProverAspis.transcript.Transcript.resume d1 h1 st)
      (AspisX1.aspis_r1_cost_probe.transcript.Transcript.resume d2 h2 st) := by
  intro t ht
  have h1eq := ok_inj_l ht
  subst h1eq
  exact ⟨rfl, rfl⟩

theorem transcript_absorb_lift {H1 H2 : Type _}
    (d1 : ProverAspis.aspis_core.digest.Digest32 H1)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2)
    (h1 : H1) (h2 : H2) (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.transcript.Transcript H1) (ht : t.hash = h1)
    (row : U8) (payload : Slice U8) :
    LiftOkWith (trTranscript h2) (fun t' => t'.hash = h1)
      (ProverAspis.transcript.Transcript.absorb d1 t row payload)
      (AspisX1.aspis_r1_cost_probe.transcript.Transcript.absorb d2 (trTranscript h2 t) row payload) := by
  unfold ProverAspis.transcript.Transcript.absorb
    AspisX1.aspis_r1_cost_probe.transcript.Transcript.absorb
  dsimp only [trTranscript]
  rw [ht]
  intro t' ht'
  simp only [Aeneas.Std.lift, bind_ok] at ht' ⊢
  obtain ⟨a1, ha1, hret⟩ := ok_of_bind_ok_l ht'
  rw [← hd.digest_eq, ha1, bind_ok]
  have heq := ok_inj_l hret
  subst heq
  exact ⟨rfl, rfl⟩

theorem transcript_block_lift {H1 H2 : Type _}
    (d1 : ProverAspis.aspis_core.digest.Digest32 H1)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2)
    (h1 : H1) (h2 : H2) (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.transcript.Transcript H1) (ht : t.hash = h1)
    (row : U8) (payload : Slice U8) :
    LiftOkWith (fun p => (p.1, trTranscript h2 p.2)) (fun p => p.2.hash = h1)
      (ProverAspis.transcript.Transcript.block d1 t row payload)
      (AspisX1.aspis_r1_cost_probe.transcript.Transcript.block d2 (trTranscript h2 t) row payload) := by
  unfold ProverAspis.transcript.Transcript.block
    AspisX1.aspis_r1_cost_probe.transcript.Transcript.block
  apply LiftOkWith.bind (transcript_absorb_lift d1 d2 h1 h2 hd t ht row payload)
  intro t1 ht1
  dsimp only [trTranscript]
  rw [ht1]
  intro pair hpair
  simp only [Aeneas.Std.lift, bind_ok] at hpair ⊢
  obtain ⟨blk, hblk, hpair⟩ := ok_of_bind_ok_l hpair
  rw [← hd.digest_eq, hblk, bind_ok]
  obtain ⟨a, ha, hpair⟩ := ok_of_bind_ok_l hpair
  rw [← hd.digest_eq, ha, bind_ok]
  have heq := ok_inj_l hpair
  subst heq
  exact ⟨rfl, rfl⟩

theorem sampler_qm31_div_pass_eq (rank : Array U32 8#usize) :
    AspisX1.aspis_r1_cost_probe.sampler.qm31_div_pass rank =
    ProverAspis.sampler.qm31_div_pass rank := by
  unfold AspisX1.aspis_r1_cost_probe.sampler.qm31_div_pass ProverAspis.sampler.qm31_div_pass
  congr 1
  unfold AspisX1.aspis_r1_cost_probe.sampler.qm31_div_pass_loop
    ProverAspis.sampler.qm31_div_pass_loop
  congr 1; funext ⟨r, rem, j⟩
  unfold AspisX1.aspis_r1_cost_probe.sampler.qm31_div_pass_loop.body
    ProverAspis.sampler.qm31_div_pass_loop.body
  rw [pa_P_eq_x1]

theorem sampler_qm31_digits_eq (block : Array U8 32#usize) :
    AspisX1.aspis_r1_cost_probe.sampler.qm31_digits block =
    ProverAspis.sampler.qm31_digits block := by
  unfold AspisX1.aspis_r1_cost_probe.sampler.qm31_digits ProverAspis.sampler.qm31_digits
  dsimp only
  have h0 : AspisX1.aspis_r1_cost_probe.sampler.qm31_digits_loop0 block (Array.repeat 8#usize 0#u32) 0#usize =
      ProverAspis.sampler.qm31_digits_loop0 block (Array.repeat 8#usize 0#u32) 0#usize := rfl
  rw [h0]
  congr 1; funext rank1
  unfold AspisX1.aspis_r1_cost_probe.sampler.qm31_digits_loop1 ProverAspis.sampler.qm31_digits_loop1
  congr 1; funext ⟨r, d, i⟩
  unfold AspisX1.aspis_r1_cost_probe.sampler.qm31_digits_loop1.body
    ProverAspis.sampler.qm31_digits_loop1.body
  simp only [sampler_qm31_div_pass_eq]

private theorem qm31_div_pass_loop_rem_lt :
    ∀ (s : Array U32 8#usize × U64 × Usize) (res : Array U32 8#usize × U64),
      ProverAspis.sampler.qm31_div_pass_loop s.1 s.2.1 s.2.2 = ok res →
      s.2.1.val < 2147483647 → res.2.val < 2147483647 := by
  intro s res hloop
  let Q : (Array U32 8#usize × U64 × Usize) → (Array U32 8#usize × U64) → Prop :=
    fun st r => st.2.1.val < 2147483647 → r.2.val < 2147483647
  have hfix : ∀ st r,
      Aeneas.Std.loop
        (fun (rank1, remainder1, j1) => ProverAspis.sampler.qm31_div_pass_loop.body rank1 remainder1 j1)
        st = ok r → Q st r := by
    apply Aeneas.Std.loop.fixpoint_induct
      (motive := fun f => ∀ st r, f st = ok r → Q st r)
    · exact itree_admissible_ok Q
    · intro f ih ⟨rank1, rem1, j1⟩ r hstep hlt
      obtain ⟨cf, hcf, hrest⟩ := ok_of_bind_ok_l hstep
      unfold ProverAspis.sampler.qm31_div_pass_loop.body at hcf
      by_cases hj : j1 > 0#usize
      · simp only [hj, ↓reduceIte, Aeneas.Std.lift, bind_ok] at hcf
        obtain ⟨i1, _, hcf⟩ := ok_of_bind_ok_l hcf
        obtain ⟨i4, _, hcf⟩ := ok_of_bind_ok_l hcf
        obtain ⟨a, _, hcf⟩ := ok_of_bind_ok_l hcf
        obtain ⟨rem2, hrem2, hcf⟩ := ok_of_bind_ok_l hcf
        have hcf_eq : ControlFlow.cont (a, rem2, Std.Usize.wrapping_sub j1 1#usize) = cf := ok_inj_l hcf
        subst hcf_eq
        have hp_val : (core.convert.num.FromU64U32.from ProverAspis.aspis_core.field.P).val = 2147483647 := by
          unfold ProverAspis.aspis_core.field.P; decide
        have hspec := U64.rem_spec (x := (Std.U64.wrapping_shl rem1 32#u32 ||| core.convert.num.FromU64U32.from i1))
          (y := core.convert.num.FromU64U32.from ProverAspis.aspis_core.field.P) (by omega)
        obtain ⟨r', hr', hr'v⟩ := wp_to_ok_l hspec
        have hreq : r' = rem2 := ok_inj_l (hr'.symm.trans hrem2)
        subst hreq
        have hrem2_lt : r'.val < 2147483647 := by rw [hr'v, hp_val]; exact Nat.mod_lt _ (by omega)
        exact ih (a, r', Std.Usize.wrapping_sub j1 1#usize) r hrest hrem2_lt
      · simp only [hj, ↓reduceIte] at hcf
        have hcf_eq : ControlFlow.done (rank1, rem1) = cf := ok_inj_l hcf
        subst hcf_eq
        have hreq : (rank1, rem1) = r := ok_inj_l hrest
        subst hreq
        exact hlt
  exact hfix s res hloop

private theorem qm31_div_pass_digit_canon (rank : Array U32 8#usize)
    (out : Array U32 8#usize × U32)
    (h : ProverAspis.sampler.qm31_div_pass rank = ok out) :
    PVQM31.CanonM31 out.2 := by
  unfold ProverAspis.sampler.qm31_div_pass at h
  obtain ⟨⟨rank1, rem⟩, hloop, hret⟩ := ok_of_bind_ok_l h
  have hrem_lt : rem.val < 2147483647 :=
    qm31_div_pass_loop_rem_lt (rank, 0#u64, 8#usize) (rank1, rem) hloop
      (by change (0#u64 : U64).val < 2147483647; decide)
  simp only [Aeneas.Std.lift, bind_ok] at hret
  have hEq : (rank1, UScalar.cast .U32 rem) = out := ok_inj_l hret
  subst hEq
  unfold PVQM31.CanonM31
  dsimp only
  simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth]
  exact (Nat.mod_le _ _).trans_lt hrem_lt

private theorem qm31_digits_loop1_canon :
    ∀ (s : Array U32 8#usize × Array U32 4#usize × Usize) (d : Array U32 4#usize),
      ProverAspis.sampler.qm31_digits_loop1 s.1 s.2.1 s.2.2 = ok d →
      (∀ x ∈ s.2.1.val, PVQM31.CanonM31 x) → ∀ x ∈ d.val, PVQM31.CanonM31 x := by
  intro s d hloop
  let Q : (Array U32 8#usize × Array U32 4#usize × Usize) → Array U32 4#usize → Prop :=
    fun st r => (∀ x ∈ st.2.1.val, PVQM31.CanonM31 x) → ∀ x ∈ r.val, PVQM31.CanonM31 x
  have hfix : ∀ st r,
      Aeneas.Std.loop
        (fun (rank1, digits1, i1) => ProverAspis.sampler.qm31_digits_loop1.body rank1 digits1 i1)
        st = ok r → Q st r := by
    apply Aeneas.Std.loop.fixpoint_induct
      (motive := fun f => ∀ st r, f st = ok r → Q st r)
    · exact itree_admissible_ok Q
    · intro f ih ⟨rank1, digits1, i1⟩ r hstep hinv
      obtain ⟨cf, hcf, hrest⟩ := ok_of_bind_ok_l hstep
      unfold ProverAspis.sampler.qm31_digits_loop1.body at hcf
      by_cases hi : i1 < 4#usize
      · simp only [hi, ↓reduceIte] at hcf
        obtain ⟨⟨q, dig⟩, hdiv, hcf⟩ := ok_of_bind_ok_l hcf
        obtain ⟨a, ha, hcf⟩ := ok_of_bind_ok_l hcf
        simp only [Aeneas.Std.lift, bind_ok] at hcf
        have hcf_eq : ControlFlow.cont (q, a, Std.Usize.wrapping_add i1 1#usize) = cf := ok_inj_l hcf
        subst hcf_eq
        have hdig : PVQM31.CanonM31 dig := qm31_div_pass_digit_canon rank1 (q, dig) hdiv
        have ha_canon : ∀ x ∈ a.val, PVQM31.CanonM31 x := by
          have hlt : i1.val < digits1.val.length := by
            rw [digits1.property]; exact hi
          obtain ⟨a1, ha1, ha1v⟩ := wp_to_ok_l (Array.update_spec digits1 i1 dig hlt)
          have hae : a1 = a := ok_inj_l (ha1.symm.trans ha)
          subst hae
          intro y hy
          rw [ha1v, Array.set_val_eq] at hy
          rcases mem_of_mem_set_l hy with hy' | rfl
          · exact hinv y hy'
          · exact hdig
        exact ih (q, a, Std.Usize.wrapping_add i1 1#usize) r hrest ha_canon
      · simp only [hi, ↓reduceIte] at hcf
        have hcf_eq : ControlFlow.done digits1 = cf := ok_inj_l hcf
        subst hcf_eq
        have hreq : digits1 = r := ok_inj_l hrest
        subst hreq
        exact hinv
  exact hfix s d hloop

private theorem qm31_digits_canon (block : Array U8 32#usize) (d : Array U32 4#usize)
    (h : ProverAspis.sampler.qm31_digits block = ok d) :
    ∀ x ∈ d.val, PVQM31.CanonM31 x := by
  unfold ProverAspis.sampler.qm31_digits at h
  obtain ⟨rank1, _, hloop1⟩ := ok_of_bind_ok_l h
  refine qm31_digits_loop1_canon (rank1, Array.repeat 4#usize 0#u32, 0#usize) d hloop1 ?_
  intro x hx
  rw [Array.repeat_val, List.mem_replicate] at hx
  rw [hx.2]; unfold PVQM31.CanonM31; decide

theorem cm31_new_lift (a b : U32) (ha : PVQM31.CanonM31 a) (hb : PVQM31.CanonM31 b) :
    LiftOk (ProverAspis.aspis_core.field.CM31.new a b)
           (AspisX1.aspis_core.field.CM31.new a b) := by
  unfold ProverAspis.aspis_core.field.CM31.new AspisX1.aspis_core.field.CM31.new
  exact LiftOkWith.ok (a := (⟨a, b⟩ : ProverAspis.aspis_core.field.CM31)) ⟨ha, hb⟩

theorem sampler_qm31_sample_lift (block : Array U8 32#usize) :
    LiftOk (ProverAspis.sampler.qm31_sample block)
           (AspisX1.aspis_r1_cost_probe.sampler.qm31_sample block) := by
  unfold ProverAspis.sampler.qm31_sample AspisX1.aspis_r1_cost_probe.sampler.qm31_sample
  apply LiftOkWith.bind (tr1 := id) (P := fun d => ∀ x ∈ d.val, PVQM31.CanonM31 x)
  · intro d hd
    rw [sampler_qm31_digits_eq, hd]
    exact ⟨rfl, qm31_digits_canon block d hd⟩
  intro digits hdigits
  have hidx : ∀ idx : Usize, LiftOkWith id PVQM31.CanonM31
      (Array.index_usize digits idx) (Array.index_usize digits idx) := by
    intro idx x hx
    unfold Array.index_usize at hx
    cases hget : digits.val[idx.val]? with
    | none =>
      have h1 : digits[idx]? = none := hget
      rw [h1] at hx; exact absurd hx (fail_ne_ok_l _ _)
    | some y =>
      have h1 : digits[idx]? = some y := hget
      rw [h1] at hx
      have hxy : y = x := ok_inj_l hx
      subst hxy
      refine ⟨by unfold Array.index_usize; rw [h1]; rfl, hdigits y (List.mem_of_getElem? hget)⟩
  apply LiftOkWith.bind (hidx 0#usize); intro i0 hi0
  apply LiftOkWith.bind (hidx 1#usize); intro i1 hi1
  apply LiftOkWith.bind (cm31_new_lift i0 i1 hi0 hi1); intro c0 hc0
  apply LiftOkWith.bind (hidx 2#usize); intro i2 hi2
  apply LiftOkWith.bind (hidx 3#usize); intro i3 hi3
  apply LiftOkWith.bind (cm31_new_lift i2 i3 hi2 hi3); intro c1 hc1
  exact LiftOkWith.ok (a := (⟨c0, c1⟩ : ProverAspis.aspis_core.field.QM31)) ⟨hc0, hc1⟩

theorem transcript_scalar_k_lift {H1 H2 : Type _}
    (d1 : ProverAspis.aspis_core.digest.Digest32 H1)
    (d2 : AspisX1.aspis_core.digest.Digest32 H2)
    (h1 : H1) (h2 : H2) (hd : DigestAgree d1 d2 h1 h2)
    (t : ProverAspis.transcript.Transcript H1) (ht : t.hash = h1)
    (row : U8) (payload : Slice U8) :
    LiftOkWith (fun p => (trQM31 p.1, trTranscript h2 p.2))
      (fun p => PVQM31.CanonQM31 p.1 ∧ p.2.hash = h1)
      (ProverAspis.transcript.Transcript.scalar_k d1 t row payload)
      (AspisX1.aspis_r1_cost_probe.transcript.Transcript.scalar_k d2 (trTranscript h2 t) row payload) := by
  unfold ProverAspis.transcript.Transcript.scalar_k
    AspisX1.aspis_r1_cost_probe.transcript.Transcript.scalar_k
  apply LiftOkWith.bind (transcript_block_lift d1 d2 h1 h2 hd t ht row payload)
  intro ⟨blk, t1⟩ ht1
  apply LiftOkWith.bind (sampler_qm31_sample_lift blk)
  intro out hout
  simp only [Aeneas.Std.lift, bind_ok]
  apply LiftOkWith.bind (wide_from_qm31_lift out hout)
  intro we _
  unfold ProverAspis.trace.value AspisX1.aspis_r1_cost_probe.trace.value
  simp only [bind_ok]
  exact LiftOkWith.ok (a := (out, t1)) ⟨hout, ht1⟩

theorem claims_bytes_lift (claim rhs2 : ProverAspis.aspis_core.field.wide_exact.WideExact) :
    LiftOkWith id (fun _ => True)
      (ProverAspis.verifier.candidate.one_tx.claims_bytes claim rhs2)
      (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.claims_bytes
        (trWideExact claim) (trWideExact rhs2)) := by
  intro a ha
  rw [← CpLink.pa_claims_bytes_eq_x1 claim rhs2, ha]
  exact ⟨rfl, trivial⟩

#print axioms LiftOkWith.loop
#print axioms wide_mul_lift
#print axioms transcript_scalar_k_lift

end CpLink.VerifyBridge
