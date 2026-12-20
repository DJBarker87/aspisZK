import Checks

noncomputable section
namespace V2.Redirect
open PMF V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK V2.ZK.Hybrid V2.ZK.Hybrid.Lazy
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Deferred
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
local notation "E" => V2.Cost2.v2EquivF_comp


variable {a m : ℕ} (h : CacheAt a) (g : Program Bytes radix m)

private theorem past (t : ℕ) (x y : Labels m radix)
    (eq : ∀ i : Fin m, i.val < t → x i = y i) :
    Lazy.run h g x t = Lazy.run h g y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Lazy.run, Lazy.run, ih (fun i hi => eq i (by omega))]
    split
    · unfold Lazy.step
      simp only [eq ⟨t, by assumption⟩ (Nat.lt_succ_self t)]
    · rfl

/-- For any background function some private tape leaves the whole
    function unchanged, even with repeated internal requests. -/
theorem preserve (t : ℕ) :
    ∃ w, ∀ k, ((Lazy.run h g w t).2 k).getD (h.base k) = h.base k := by
  induction t with
  | zero =>
    refine ⟨fun _ => 0, fun k => ?_⟩
    simp only [Lazy.run, Lazy.initial]
    split <;> rfl
  | succ t ih =>
    obtain ⟨w, hw⟩ := ih
    by_cases ht : t < m
    · let i : Fin m := ⟨t, ht⟩
      cases key : g.input i (Lazy.run h g w t).1 with
      | none =>
        refine ⟨w, fun k => ?_⟩
        rw [Lazy.run, dite_eq_left ht, Lazy.step, key]
        exact hw k
      | some u =>
        let y := Function.update w i (h.base u)
        have eq := past h g t y w (fun j hj =>
          Function.update_of_ne (ne_of_lt (show j < i from hj)) _ _)
        refine ⟨y, fun k => ?_⟩
        rw [Lazy.run, dite_eq_left ht, eq, Lazy.step, key]
        have val : y ⟨t,ht⟩ = h.base u := Function.update_self ..
        by_cases same : k = u
        · subst k
          simp only [val, hw, Function.update_self, Option.getD_some]
        · simp only [Function.update_apply, ite_eq_right same, hw]
    · exact ⟨w, fun k => by rw [Lazy.run, dite_eq_right ht]; exact hw k⟩

variable {A : Type} {n r : ℕ}
theorem allSupport {B : Type} [Fintype B] [Nonempty B] (b : B) :
    b ∈ (uniformOfFintype B).support := by
  rw [mem_support_iff, uniformOfFintype_apply]
  simp

private def holds (t : Game A n r) (y : A) := y ∈ (Secret.real [] t h).support

private theorem driveSupport (c : Request) (w : Coins) (y : A)
    (cont : V2.ZK.Campaign.Seeded.Online.Log → Game A n r)
    (ok : ∀ b (f : CacheAt b), f.base = h.base → ∀ l, y ∈ (Secret.real [] (cont l) f).support)
    (j : ℕ) (p : Fin j → Event) (l : V2.ZK.Campaign.Seeded.Online.Log) :
    holds h (drive E c w cont j p l) y := by
  unfold holds
  induction j generalizing a l with
  | zero => exact ok _ h rfl _
  | succ j ih =>
    rw [drive, Secret.real]
    apply ih
    exact ok

private theorem castReal {j : ℕ} (eq : r = j) (t : Game A n j) :
    Secret.real [] ((congrArg (Game A n) eq).mpr t) h = Secret.real [] t h := by
  subst j; rfl

theorem askSupport (u : Bytes) (t : Digest → Calls A n r) :
    Secret.real [] (compile E (.ask u t)) h =
      Secret.real [] (compile E (t (h.base u))) (add h u) := by
  rw [compile]
  exact castReal h (show Campaign.Seeded.Online.charge n (r+1) = Campaign.Seeded.Online.charge n r + 1 by unfold Campaign.Seeded.Online.charge; omega)
    (.ask u fun z => compile E (t z))

private theorem batchSupport (d : Secret.Batch Bytes Coins radix internal Group)
    (sim : PMF Coins) (law : Close ((uniformOfFintype AllWords).map d.emit) sim Campaign.Seeded.Strict.loss)
    (t : Coins → Game A n r) (y : A)
    (ok : ∀ b (f : CacheAt b), f.base = h.base → ∀ o,
      holds f (t o) y) :
    holds h (Secret.Play.pay d sim law t) y := by
  unfold holds
  rw [Secret.real, experiment, mem_support_bind_iff]
  obtain ⟨w, hw⟩ := preserve h d.toProgram internal
  exact ⟨w, allSupport w, ok _ (Secret.resume [] h d w) (funext hw) _⟩

private theorem askHolds (u : Bytes) (t : Digest → Game A n r) (y : A) :
    holds h (.ask u t) y = holds (add h u) (t (h.base u)) y := rfl

private theorem castHolds {j : ℕ} (eq : r = j) (t : Game A n j) (y : A) :
    holds h ((congrArg (Game A n) eq).mpr t) y = holds h t y := by
  subst j; rfl

private theorem issueSupport (c : Request) (t : Outcome → Game A n r) (y : A)
    (ok : ∀ b (f : CacheAt b), f.base = h.base → ∀ o,
      y ∈ (Secret.real [] (t o) f).support) (z : Coins) :
    holds h (Campaign.Seeded.Online.issue E z c t) y := by
  unfold Campaign.Seeded.Online.issue
  exact driveSupport h c z y (fun l => t (finish E z l))
    (fun b f eq l => ok b f eq _) (8*widthAttempt) order.symm (fun _ => none)

theorem paySupport (c : Request) (t : Outcome → Calls A n r) (y : A)
    (ok : ∀ b (f : CacheAt b), f.base = h.base → ∀ o,
      y ∈ (Secret.real [] (compile E (t o)) f).support) :
    y ∈ (Secret.real [] (compile E (.pay c t)) h).support := by
  change holds h (compile E (.pay c t)) y
  rw [compile, castHolds h (single n r), askHolds]
  let u := List.ofFn c.publicInput.bytes
  apply batchSupport
  intro b f eq z
  exact issueSupport f c (fun o => compile E (t o)) y
    (fun b' f' eq' l => ok b' f' (eq'.trans eq) l) z

#print axioms preserve
#print axioms paySupport
end V2.Redirect
