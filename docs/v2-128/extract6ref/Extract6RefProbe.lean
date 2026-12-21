import extract6.Joint
import extract5.Checks

/-!
# Independent adversarial referee probe for `EXTRACT6.md`

Checks the remaining gaps and structural properties across `extract6/Views.lean`,
`extract6/Gap.lean`, `extract6/AnyScan.lean`, `extract6/Joint.lean`, and the
retained `b3replay/LinkedExtract.lean` interface against V2-PIN-5:

1. `Example.game`, `Example.send`, and `Example.logs` in `extract6/Gap.lean`
   inherit the zero-change withdrawal `Build.request (x 0)` (rejected by PIN-5
   change guards), fix all submissions to `B3Replay.offers`, fix the replay log
   to the constant `Example.trace`, discard the `projected` ideal-reader term
   via `route.guess = fun _ _ _ _ => none`, and give constant `answers`.
2. `Example.law` (uniform on all ten limbs) puts positive mass on the all-zero
   key rejected by `V2Model.B3.GoodKey`.
3. `Example.trace` is the concatenation of the two 1,762-entry slices, not an
   18,937,114-call recording.
4. `Joint3Wired.replayEntry` returns the caller-supplied `unused` default on
   every rejected slot.
5. `Joint3Wired.operational` remains `Pin3.runBatch`'s `OpCost.total` (excluding
   memory writes and `publicBytes` serialisation from `CostM`).
6. `extract6.AnyScan.coherent` is non-vacuous: two fibres passing `good` with
   mutually inconsistent rows refute `coherent`.
-/

noncomputable section
namespace Extract6RefProbe
open V2Model V2Model.B3 V2Model.B3.Hist V2Model.B3.Joint3
open V2Model.B3Replay V2Model.B3Replay.Joint3Wired V2Model.Redirect3 V2Model.FG
open V2Model.Extract6 V2Model.B3Witness.ChainFixture
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.Geom
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Run
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2 V2.Cost3
open V2.Eliminate V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- 1. `extract6.Example` fixes both initial and adaptive submissions to
`B3Replay.offers`, fixes the solver trace to `Example.trace` independently of
`x` and `t`, inherits zero-change `Build.request (x 0)` (rejected by PIN-5
change guards), makes zero guesses in `route`, and gives constant `answers`. -/
theorem probe_gap_example_is_nonadaptive
    (x x' : Keys 1) (t t' : Live.Tape 2 2)
    (v : View (Fin 2)) (i : Fin 2)
    (iv : V2.ZK3.Campaign.Seeded.Online.Wire.PublicPayment ×
      V2.ZK3.Campaign.Seeded.Online.Wire.PublicPayment)
    (ds : List V2Model.Redirect3.Disclosure)
    (y : B3Witness.Chain.CoupleOut) :
    Example.game.wallet x i = Build.request (x 0) ∧
    ¬ Build.passesChange (Build.wTraceLog (x 0)) ∧
    Example.game.submit iv v ds = B3Replay.offers ∧
    Example.send iv v ds y = B3Replay.offers ∧
    Example.logs.trace (plan (Hist.extended Example.game Example.send) x) t =
      Example.logs.trace (plan (Hist.extended Example.game Example.send) x') t' ∧
    answers (Hist.extended Example.game Example.send)
      (recovery (Hist.extended Example.game Example.send)
        (batch (Hist.extended Example.game Example.send) Example.logs
          (validateOf Example.game rfl))) (x, t) = Example.fixed ∧
    Example.route.guess = (fun _ _ _ _ => none) :=
  ⟨rfl, Build.rejected (x 0), rfl, rfl, rfl, rfl, rfl⟩

/-- 2. `Example.law` (uniform on all ten limbs) puts positive mass on the
all-zero key rejected by `V2Model.B3.GoodKey`, so `GoodKey` fails on its
support (with abort probability `≤ 1 / p^10` by `B3.delta_uniform`). -/
theorem probe_gap_law_contains_bad_key :
    let zeroKey : Keys 1 := fun _ => zeroDigest24
    ¬ V2Model.B3.GoodKey zeroKey ∧
    zeroKey ∈ Example.law.support := by
  refine ⟨?_, V2.ZK.mem_support_uniformOfFintype _⟩
  intro hg
  exact hg ⟨0, by decide⟩ rfl

/-- 3. `Example.trace` is the concatenation of the two 1,762-entry slices
rather than an 18,937,114-call recording. -/
theorem probe_gap_example_trace_def :
    Example.trace = Extract6.Withdrawal.log ++ Extract6.Transfer.log := rfl

/-- 4. `replayEntry` returns the caller's `unused` value on every rejected slot. -/
theorem probe_replayEntry_returns_unused_on_reject
    {I V : Type} {h n r : ℕ}
    (g : Game d1 I V h n r 2) (send : Submit g)
    (hacc : g.accept = acceptsB3 2517)
    (menu : Menu g v2Geometry) (P : ReplayLog (I × Option V) V n r 2)
    (unused : SpendEntryB3) (z : Sample h n r) (i : Fin 2)
    (hrej : ¬ (Hist.extended g send).accept
      (view (Hist.extended g send)
        (recovery (Hist.extended g send)
          (batch (Hist.extended g send) P (validateOf g hacc))) z).1
      (offered (Hist.extended g send)
        (recovery (Hist.extended g send)
          (batch (Hist.extended g send) P (validateOf g hacc))) z i)) :
    replayEntry g send hacc menu P unused z i = unused := by
  simp [replayEntry, hrej]

/-- 5. `operational` remains `Pin3.runBatch`'s `OpCost.total` (excluding
memory writes and `publicBytes` serialisation from `CostM`). -/
theorem probe_operational_still_opcost
    {I V : Type} {h n r k : ℕ}
    (g : Redirect3.Game d1 I V h n r k) (P : ReplayLog I V n r k)
    (z : V2Model.Redirect3.Sample h n r) :
    operational g P z =
      (V2.Campaign.Pin3.runBatch (P.trace (plan g z.1) z.2)
        ((plan g z.1).submit (P.observe (plan g z.1) z.2))).cost.total := rfl

/-- 6. `coherent` is non-vacuous: if two fibres passing `good` yield
conflicting right-hand sides on some channel for every candidate `w`, then
`coherent` is false. -/
theorem probe_coherent_refuted_by_conflict (inp : V2.Cost.ConcreteInput)
    (u₁ u₂ : V2.Sound.Line₁) (h₁ : good inp u₁ = true) (h₂ : good inp u₂ = true)
    (hno : ∀ w : V2.Sound.IOP.Witness M, ∃ j : V2.Dense.Channel,
      V2.Eliminate.action (Extract6.channel w j)
        (assembleRowM2 v2TableA v2TableB inp.baseWord u₁).val ≠
        (assembleRowM2 v2TableA v2TableB inp.baseWord u₁).val (.inr j) ∨
      V2.Eliminate.action (Extract6.channel w j)
        (assembleRowM2 v2TableA v2TableB inp.baseWord u₂).val ≠
        (assembleRowM2 v2TableA v2TableB inp.baseWord u₂).val (.inr j)) :
    ¬ coherent inp := by
  rintro ⟨w, hw⟩
  obtain ⟨j, hc | hc⟩ := hno w
  · exact hc (hw u₁ h₁ j)
  · exact hc (hw u₂ h₂ j)

#print axioms probe_gap_example_is_nonadaptive
#print axioms probe_gap_law_contains_bad_key
#print axioms probe_gap_example_trace_def
#print axioms probe_replayEntry_returns_unused_on_reject
#print axioms probe_operational_still_opcost
#print axioms probe_coherent_refuted_by_conflict
end Extract6RefProbe
