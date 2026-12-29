import nkwallet.join.StoppingNK
import nkwallet.mask.GuardSZNK
import nkwallet.mask.B12P14AttemptedNK

noncomputable section
namespace V2.Coupling.NK.R3.Stop12
open Aeneas Aeneas.Std AspisV2Prover
open Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online
open V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.AttemptedNK
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 550000

private theorem stopAt {n : ℕ} (x : Fin n → U8 × Retry5.NK.Trial)
    (i : Fin n) (past : List U8) (y : Retry5.NK.Output)
    (pre : ∀ j < i, (x j).2 = .ok (.Err .Rejected))
    (last : Retry5.NK.classify (x i) = .inr (some y)) :
    stop Retry5.NK.classify Retry5.NK.finish n x past = PMF.pure y := by
  induction n generalizing past with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rw [stop, last]; rfl
    | succ i =>
      have h : Retry5.NK.classify (x 0) = .inl (x 0).1 := by
        simp only [Retry5.NK.classify, pre 0 (Fin.succ_pos i), Result.match.ok]
      rw [stop, h]
      exact ih (Fin.tail x) i _ (fun j lt => pre j.succ (Fin.succ_lt_succ_iff.mpr lt)) last

private theorem stopAll {n : ℕ} (x : Fin n → U8 × Retry5.NK.Trial) (past : List U8)
    (pre : ∀ j, (x j).2 = .ok (.Err .Rejected)) :
    stop Retry5.NK.classify Retry5.NK.finish n x past = PMF.pure (.ok (.Err .AttemptsExhausted)) := by
  induction n generalizing past with
  | zero => rw [stop]; rfl
  | succ n ih =>
    have h : Retry5.NK.classify (x 0) = .inl (x 0).1 := by
      simp only [Retry5.NK.classify, pre 0, Result.match.ok]
    rw [stop, h]
    exact ih (Fin.tail x) _ (fun j => pre j.succ)

variable (e : Fin orderF ≃ Sound.F) (w : Coins) (l : Log) (t : Fin 8 → Retry5.NK.Trial)

open Honest
def verdict12 (i : Fin 8) :=
  check12NK e V2.ZK5.Honest.Trial.Domain.node (challenges (replies l i))

def live12 (i : Fin 8) :=
  (w.ok i = true) ∧ ∀ j < i, w.ok j = true ∧ (verdict12 e l j).isLeft

def finish12 : Outcome :=
  if ok : ∃ i, live12 e w l i ∧ verdict12 e l i = .inr (some (challenges (replies l i))) then
    conclude l ok.choose
  else if ∃ i, live12 e w l i ∧ verdict12 e l i = .inr none then .failedScan
  else if ∀ i, w.ok i = true then .exhausted else .failedSeed

/-- Only attempts reached with good private draws have obligations. -/
structure AtLive12 : Prop where
  reject : ∀ i, live12 e w l i → (verdict12 e l i).isLeft → t i = .ok (.Err .Rejected)
  scan : ∀ i, live12 e w l i → verdict12 e l i = .inr none → t i = .ok (.Err .Transcript)
  emit : ∀ i, live12 e w l i → verdict12 e l i = .inr (some (challenges (replies l i))) →
    ∀ q, chooseSet (challenges (replies l i)).1.2 = some q →
    ∃ v ranks, t i = .ok (.Ok (v, ranks)) ∧ ProverRefine2.bytes v.val = Wire.encode (release l i q) i

attribute [local irreducible] Wire.encode

theorem stopped (a : AtLive12 e w l t) (out : Retry5.NK.Output)
    (eq : PMF.pure out = stop Retry5.NK.classify Retry5.NK.finish 8 (fun i => (idx i, t i)) []) :
    Matches (Wire.serialise (finish12 e w l)) out := by
  have pre (i : Fin 8) (good : live12 e w l i) (j : Fin 8) (lt : j < i) :
      t j = .ok (.Err .Rejected) :=
    a.reject j ⟨(good.2 j lt).1, fun k hk => good.2 k (hk.trans lt)⟩ (good.2 j lt).2
  have ext (y : Retry5.NK.Output) (hy : PMF.pure out = PMF.pure y) : out = y :=
    (PMF.mem_support_pure_iff _ _).mp (by rw [← hy]; simp)
  rw [finish12]
  split
  next win =>
    let i := win.choose
    obtain ⟨hl, hv⟩ := win.choose_spec
    have ok : chooseSet (challenges (replies l win.choose)).1.2 ≠ none :=
      ((publishes12NK e V2.ZK5.Honest.Trial.Domain.node _ _).mp hv).1.2.1
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp ok
    obtain ⟨v, r, ht, hb⟩ := a.emit i hl hv q hq
    rw [conclude, hq, Wire.serialise]
    refine ⟨v, r, ext _ (eq.trans (stopAt _ i [] _ (pre i hl) ?_)), hb⟩
    simp only [Retry5.NK.classify, ht, Result.match.ok]
    rfl
  next noWin =>
    split
    next scan =>
      obtain ⟨i, hl, hv⟩ := scan
      apply ext (.ok (.Err .Transcript))
      refine eq.trans (stopAt _ i [] _ (pre i hl) ?_)
      simp only [Retry5.NK.classify, a.scan i hl hv, Result.match.ok]
    next noScan =>
      split
      next ok =>
        have all (i : Fin 8) : (verdict12 e l i).isLeft := by
          induction i using WellFounded.induction (wellFounded_lt (α := Fin 8)) with
          | h i ih =>
            have hl : live12 e w l i := ⟨ok i, fun j hj => ⟨ok j, ih j hj⟩⟩
            cases hv : verdict12 e l i with
            | inl => rfl
            | inr r =>
              cases r with
              | none => exact False.elim (noScan ⟨i, hl, hv⟩)
              | some z =>
                have hz := ((publishes12NK e V2.ZK5.Honest.Trial.Domain.node _ _).mp hv).2.2.2
                exact False.elim (noWin ⟨i, hl, hz.symm ▸ hv⟩)
        exact ext _ (eq.trans (stopAll _ [] fun i =>
          a.reject i ⟨ok i, fun j _ => ⟨ok j, all j⟩⟩ (all i)))
      · trivial

#print axioms stopped
end V2.Coupling.NK.R3.Stop12
