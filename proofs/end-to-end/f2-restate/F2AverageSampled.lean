import F2AverageRoute

/-! A source-order reference experiment at the native word interface.
At each reached loop the environment can suppress any subset of words,
including a failure determined by the whole tape. A suppressed fill
returns none, never a replacement word. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler
open IdealKeyRecovery F2Morning
open R0P (poseidonPermutation)
open M31RetryOutputFiber (Value)

def maskFills : Raw → (Nat → Bool) → Raw
  | [], _ => []
  | w::t, ok => (if ok 0 then w else none)::maskFills t (fun i => ok (i+1))

theorem reads_mask (t : Raw) (ok : Nat → Bool) (xs : List Value) (r : Raw)
    (h : reads (maskFills t ok) xs r) : ∃ u, reads t xs u := by
  induction t generalizing ok xs with
  | nil => exact ⟨r,h⟩
  | cons w t ih =>
    cases xs with
    | nil => exact ⟨_,rfl⟩
    | cons v vs =>
      rw [maskFills,reads] at h
      cases he : ok 0 with
      | false => simp [he,nativeWordDecode] at h
      | true =>
        simp only [he,ite_true] at h
        cases hw : nativeWordDecode w <;> rw [hw] at h
        · exact h.elim
        · obtain ⟨u,hu⟩ := ih _ _ h
          exact ⟨u,by rw [reads,hw]; exact hu⟩
        · obtain ⟨u,hu⟩ := ih _ _ h.2
          exact ⟨u,by rw [reads,hw]; exact ⟨h.1,hu⟩⟩

def sampledExit (a : Tuple) (k : Nat) {fuel : Nat} (t : Fills fuel) (ok : Nat → Bool) :=
  run poseidonPermutation (slot a k (maskFills (List.ofFn t) ok))

theorem sampled_trigger (k : Nat) (a : Tuple) {fuel : Nat}
    (ok : Fills fuel → Nat → Bool) (t : Fills fuel) :
    (sampledExit a k t (ok t)).1 = .triggered ↔
      fired k a (fun x => (sampledExit a k x (ok x)).1 = .triggered) t := by
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  have hs := (slot_iff a k (maskFills (List.ofFn t) (ok t)) (sampledExit a k t (ok t)).2).mp
    (Prod.ext h rfl)
  obtain ⟨v,hv,hc⟩ := (saltPrefix_iff _ _ _ _).mp hs
  obtain ⟨u,hu⟩ := reads_mask _ _ _ _ ((readWords_iff _ _ _).mp hv)
  exact ⟨u,(saltPrefix_iff _ _ _ _).mpr ⟨v,(readWords_iff _ _ _).mpr hu,hc⟩⟩

variable {S I : Type}

structure Sampler (S I : Type) where
  stop : S → Law I
  ask : S → Option Tuple
  fuel : S → Nat
  available : (s : S) → Fills (fuel s) → Nat → Bool
  finish : S → Exit × Raw → Law I
  advance : S → Exit × Raw → Law S

/-- After the first trigger, finish can retain the entire suffix law.
Errors and finite observation exhaustion use separate Exit constructors.
Only selection advances to the next adaptive loop. -/
def sampledLaw (p : Sampler S I) (k : Nat) : Nat → S → Law (Record I)
  | 0,s => push (p.stop s) (fun i => (i,none))
  | m+1,s =>
    match p.ask s with
    | none => push (p.stop s) (fun i => (i,none))
    | some a => bind (tapeLaw referenceFill (p.fuel s)) (fun t =>
      let y := sampledExit a k t (p.available s t)
      if y.1 = .triggered then push (p.finish s y) (fun i => (i,some a))
      else match y.1 with
        | .selected _ _ => bind (p.advance s y) (sampledLaw p k m)
        | _ => push (p.finish s y) (fun i => (i,none)))

theorem sampled_generated (p : Sampler S I) (k m : Nat) (s : S) :
    Generated k m (sampledLaw p k m s) := by
  induction m generalizing s with
  | zero => exact Generated.done _ _
  | succ m ih =>
    rw [sampledLaw]
    cases p.ask s with
    | none => exact Generated.done _ _
    | some a =>
      let y := fun t => sampledExit a k t (p.available s t)
      let ok := fun t => (y t).1 = .triggered
      let next := fun t => match (y t).1 with
        | .selected _ _ => bind (p.advance s (y t)) (sampledLaw p k m)
        | _ => push (p.finish s (y t)) (fun i => (i,none))
      have g : ∀ t, ¬ fired k a ok t → Generated k m (next t) := by
        intro t _
        unfold next
        split
        · exact Generated.mix m _ _ ih
        · exact Generated.done _ _
      have q := Generated.slot m (p.fuel s) a ok (fun t => p.finish s (y t)) next g
      convert q using 1
      apply congrArg (bind _)
      funext t
      have he : ok t ↔ fired k a ok t := sampled_trigger k a (p.available s) t
      by_cases e : ok t
      · rw [ite_eq_left (he.mp e)]
        exact ite_eq_left e
      · rw [ite_eq_right (mt he.mpr e)]
        exact ite_eq_right e

#print axioms reads_mask
#print axioms sampled_trigger
#print axioms sampled_generated
end AspisE2E.F2Average
