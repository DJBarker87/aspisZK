import nkmodel.StagesNK
import nkmodel.PrivacyNK
import funds12.ComposedSoundness
import ByteRunEquiv9

/-!
# V2-PIN-8 Split-Key Game, Experiment, Proved Soundness, and Proved Wallet/Browser Privacy

Defines the V2-PIN-8 security game (`GameNK`) and experiment (`ExperimentNK`)
reusing `V2.Compose`, `V2.Campaign`, `V2.SimSound3`, `V2.ZK3`, `V2.Redirect2`,
and `V2.Funds12`, and PROVES (rather than assuming as structure fields):

1. `missed_le_nk`: `mass G.experiment.law G.experiment.missed ≤ errorNK Q k L`
   directly from `StagesNK.missing_nk`.
2. `extract_of_authorised_nk`: on any clean trace (`¬ G.experiment.missed s`),
   every authorised spend extracts a valid 139-link witness `Valid (baseNK ...)`
   and valid `SpendWitnessNK` (`SpendNK`) via `BookNK.recoverNK` / `runExtractNK`
   (`ordered_sound_nk` → `copy_linksNK` → `extract_solution` → `readRowsNK_valid`).
3. `starkFailure_le_nk` & `starkFailure_single_nk`:
   `mass G.experiment.law G.experiment.starkFailure ≤ errorNK Q k L` and
   `< 1 / 2^133` for one submission with no prior queries (`Q = 0, k = 1, L ≤ 1369`).
4. `wallet_privacy_nk` & `browser_privacy_nk`:
   `ZK3.Close G.experiment.observed (idealNK G W) (D_NK n r + seedCollisionLossNK)`
   and framed browser privacy, proved via `PrivacyNK.tapes_close_nk` (`sectionDNK`
   → `translate_nk` → `equal_nk` → `matchTapesNK` → `publishNK` → `splitCostsNK`).
5. `wallet_budget_nk`: proves `r ≤ L` from `observe_sublist` and `out_len`,
   mirroring `Closeout7.wallet_budget`.
-/

noncomputable section
namespace V2Model.NK.Game

open PMF
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Compose V2.Redirect2 V2.Campaign V2.SimSound3 V2.Cost2 V2Model
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds11 V2.Funds12
open V2.Funds.UtxoConservation24
open V2.NKModel.Cost V2Model.NK V2Model.NK.Rank V2Model.NK.Privacy
open V2Model.NK.Book V2Model.NK.Stages
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

abbrev SeedsNK (n : ℕ) := Fin n → V2.Sound.RO.Digest

/-! ## 1. Split-key security game (`GameNK`) and concrete experiment (`ExperimentNK`) -/

/-- V2-PIN-8 split-key security game: `n` honest payments, `r` visible oracle requests,
`L` entries in the full byte log, and `k` submission slots. Mirrors `V2.Closeout7.Game`. -/
structure GameNK (I V : Type) (h m n r L k : ℕ) where
  schedule : Schedule h m
  family : Public h m → I → PublicPayment
  client : Public h m → Client I V n r
  submit : Public h m → View I → Fin k → Offer
  queries : SeedsNK n → Keys h → User
  observe : SeedsNK n → Keys h → Trace → Live.CampaignOut I V
  pool : V2.Compose.Pool
  execution : Live.CampaignOut I V → V2.Compose.Execution
  target : Fin m

/-- Concrete experiment derived from a `GameNK`, mirroring `V2.Compose.Experiment`
with the V2-PIN-8 split-key acceptance, clean-trace, and extraction predicates. -/
structure ExperimentNK (I V : Type) (h m n r L k : ℕ) where
  game : GameNK I V h m n r L k

namespace GameNK
variable {I V : Type} {h m n r L k : ℕ} (G : GameNK I V h m n r L k)

def experiment : ExperimentNK I V h m n r L k := ⟨G⟩

def plan (x : Keys h) : Live.Plan I V n r k where
  family := G.family (publish G.schedule x)
  client := G.client (publish G.schedule x)
  submit := G.submit (publish G.schedule x)

end GameNK

namespace ExperimentNK
variable {I V : Type} {h m n r L k : ℕ} (E : ExperimentNK I V h m n r L k)

/-- Joint experiment probability law over `(seeds, keys, byteOracleWords)`. -/
def law (_E : ExperimentNK I V h m n r L k) : PMF (V2.Compose.Sample (SeedsNK n) h L) :=
  (V2.ZK3.uniformOfFintype (SeedsNK n)).bind fun s =>
    (V2.ZK.uniformOfFintype (Keys h)).bind fun x =>
      (V2.ZK.uniformOfFintype (Words L)).map fun y => (s, x, y)

/-- Full length-`L` byte-oracle transcript executed at sample `s`. -/
def trace (s : V2.Compose.Sample (SeedsNK n) h L) : Trace :=
  byteRun (E.game.queries s.1 s.2.1) L [] s.2.2

/-- Observed campaign output `(visibleTrace, paymentIndices, clientResult)`. -/
def out (s : V2.Compose.Sample (SeedsNK n) h L) : Live.CampaignOut I V :=
  E.game.observe s.1 s.2.1 (E.trace s)

/-- Pool execution induced by the observed output. -/
def run (s : V2.Compose.Sample (SeedsNK n) h L) : V2.Compose.Execution :=
  E.game.execution (E.out s)

/-- Settled `ASQ2` spend queries recorded in `(E.run s).events`. -/
def spends (s : V2.Compose.Sample (SeedsNK n) h L) : List V2.Funds10.Query :=
  logOf (E.run s).events

/-- Adversary offer in slot `i : Fin k` at sample `s`. -/
def offer (s : V2.Compose.Sample (SeedsNK n) h L) (i : Fin k) : Offer :=
  E.game.submit (publish E.game.schedule s.2.1) (projectView (E.out s)) i

/-- Clean-trace failure event for the V2-PIN-8 split-key book (`readerNK` / `copiesNK`). -/
def missed (s : V2.Compose.Sample (SeedsNK n) h L) : Prop :=
  ¬ coveredNK (E.game.queries s.1 s.2.1) L (E.trace s)

/-- A settled spend `q` is authorised by adversary slot `i` when `q` is in `E.spends s`,
accepted by the Pool (`AcceptedW24`), and the offer `E.offer s i` passes `acceptsNK`
on the recorded byte trace `E.trace s` with matching public payment. -/
def authorised (s : V2.Compose.Sample (SeedsNK n) h L) (q : V2.Funds10.Query) (i : Fin k) : Prop :=
  q ∈ E.spends s ∧
  AcceptedW24 E.game.pool.pid q ∧
  acceptsNK L (E.trace s) (E.offer s i)

/-- Sound NK witness extraction at slot `i`: the offer `E.offer s i` extracts a valid
139-link `baseNK` witness `w : Witness M` and valid `SpendWitnessNK` (`SpendNK`). -/
def extracted (s : V2.Compose.Sample (SeedsNK n) h L) (i : Fin k) (w : Witness M) : Prop :=
  let a := E.offer s i
  ExtractsNK a.pay a.env L (E.trace s) a.proof w

/-- **STARK soundness failure event of the V2-PIN-8 experiment**:
some settled spend `q ∈ E.spends s` has no authorised slot `i` with an extracted
split-key witness `w` (`Valid (baseNK ...)` and `SpendNK`). -/
def starkFailure (s : V2.Compose.Sample (SeedsNK n) h L) : Prop :=
  ∃ q ∈ E.spends s, ¬ ∃ i w, E.authorised s q i ∧ E.extracted s i w

/-- Reveal both the key/campaign output and the induced Pool execution. -/
def reveal (p : Keys h × Live.CampaignOut I V) :
    (Keys h × Live.CampaignOut I V) × V2.Compose.Execution :=
  (p, E.game.execution p.2)

/-- Real observed transcript + execution distribution of the V2-PIN-8 experiment. -/
def observed : PMF ((Keys h × Live.CampaignOut I V) × V2.Compose.Execution) :=
  E.law.map fun s => E.reveal (s.2.1, E.out s)

/-- Exact extracted `SpendWitnessNK` from `E.extracted` at offer `i` (using `Classical.choose`). -/
def derivedExtWNK (s : V2.Compose.Sample (SeedsNK n) h L)
    (offers : Nat → Option (Fin k)) (idx : Nat) : Option SpendWitnessNK :=
  match offers idx with
  | none => none
  | some i =>
    if h : ∃ w, E.extracted s i w then
      some (readRowsNK (E.offer s i).pay.toStatement h.choose)
    else none

/-- When `offers idx = some i` and `E.extracted s i w₀` holds, `derivedExtWNK` yields a
`SpendWitnessNK` satisfying `SpendNK` for `E.offer s i`. -/
theorem derivedExtWNK_valid {s : V2.Compose.Sample (SeedsNK n) h L}
    {offers : Nat → Option (Fin k)} {idx : Nat} {i : Fin k}
    (hOff : offers idx = some i)
    (hVal : Payment.validate (E.offer s i).pay = some (E.offer s i).pay.toStatement)
    (hEx : ∃ w, E.extracted s i w) :
    ∃ sw, E.derivedExtWNK s offers idx = some sw ∧
      SpendNK (V2Model.B3.publicPaymentOfValidated (E.offer s i).pay (E.offer s i).pay.toStatement hVal) sw := by
  unfold derivedExtWNK
  rw [hOff]
  dsimp only
  rw [dite_eq_left hEx]
  obtain ⟨_, _, _, _, hVal', _, hSp⟩ := hEx.choose_spec
  exact ⟨readRowsNK (E.offer s i).pay.toStatement hEx.choose, rfl, hSp⟩

end ExperimentNK

/-! ## 2. Proved STARK soundness for `GameNK` (`missed_le_nk`, `starkFailure_le_nk`) -/

section SoundnessNK
variable {I V : Type} {h m n r L k : ℕ} (G : GameNK I V h m n r L k)

/-- **Proved clean-trace failure bound on `G.experiment.law`**:
`mass G.experiment.law G.experiment.missed ≤ errorNK Q k L` directly from `missing_nk`. -/
theorem missed_le_nk {Q : ℕ} (fits : ∀ s x, ScheduleFitsNK (G.queries s x) L Q k) :
    mass G.experiment.law G.experiment.missed ≤ (errorNK Q k L : ℝ) := by
  have pos : (0 : ℝ) ≤ (errorNK Q k L : ℝ) := (Rat.cast_nonneg (K := ℝ)).mpr (errorNK_nonneg Q k L)
  unfold V2.Campaign.mass ExperimentNK.law
  rw [PMF.map_bind]
  refine V2.SimSound.yes_bind_le _ _ _ pos fun s _ => ?_
  rw [PMF.map_bind]
  refine V2.SimSound.yes_bind_le _ _ _ pos fun x _ => ?_
  rw [PMF.map_comp]
  change mass (V2.ZK.uniformOfFintype (Words L)) (fun y =>
    ¬ coveredNK (G.queries s x) L (byteRun (G.queries s x) L [] y)) ≤ _
  unfold V2.Campaign.mass
  rw [V2.SimSound.yes_map_bool_eq_chance, ← V2.SimSound.prob_eq_chance]
  exact Rat.cast_le.mpr (missing_nk (fits s x))

/-- **Proved extraction on every clean trace**: combines `BookNK.recoverNK`
(`runExtractNK` → `ordered_sound_nk` → `copy_linksNK` → `extract_solution` → `readRowsNK_valid`). -/
theorem extract_of_authorised_nk {s : V2.Compose.Sample (SeedsNK n) h L}
    {q : V2.Funds10.Query} {i : Fin k}
    (hAuth : G.experiment.authorised s q i)
    (hClean : ¬ G.experiment.missed s) :
    ∃ w : Witness M, G.experiment.extracted s i w := by
  have hCov : coveredNK (G.queries s.1 s.2.1) L (G.experiment.trace s) :=
    Classical.not_not.mp hClean
  exact recoverNK hCov hAuth.2.2

/-- **Proved STARK soundness bound on `G.experiment.law`**:
`mass G.experiment.law G.experiment.starkFailure ≤ errorNK Q k L` whenever every settled
spend is authorised by a submitted NK offer. -/
theorem starkFailure_le_nk {Q : ℕ} (fits : ∀ s x, ScheduleFitsNK (G.queries s x) L Q k)
    (hAuth : ∀ s q, q ∈ G.experiment.spends s → ∃ i, G.experiment.authorised s q i) :
    mass G.experiment.law G.experiment.starkFailure ≤ (errorNK Q k L : ℝ) := by
  refine le_trans
    (V2.SimSound.yes_pure_decide_le G.experiment.law G.experiment.starkFailure
      G.experiment.missed ?_)
    (missed_le_nk G fits)
  rintro s ⟨q, mem, fail⟩ clean
  obtain ⟨i, auth⟩ := hAuth s q mem
  obtain ⟨w, ext⟩ := extract_of_authorised_nk G auth (fun bad => bad clean)
  exact fail ⟨i, w, auth, ext⟩

/-- **Single-submission (`Q = 0, k = 1, L ≤ 1369`) STARK soundness strictly below `2^-133`
without grinding** for the V2-PIN-8 experiment `G.experiment`. -/
theorem starkFailure_single_nk {r L : ℕ} (G : GameNK I V h m 1 r L 1)
    (fits : ∀ s x, ScheduleFitsNK (G.queries s x) L 0 1)
    (hAuth : ∀ s q, q ∈ G.experiment.spends s → ∃ i, G.experiment.authorised s q i) :
    mass G.experiment.law G.experiment.starkFailure < 1 / (2 : ℝ) ^ 133 := by
  have hLen : L ≤ 1369 := by
    have hf := (fits (Classical.arbitrary _) (Classical.arbitrary _)).1
    omega
  have hErr : (errorNK 0 1 L : ℝ) < 1 / (2 : ℝ) ^ 133 := by
    have hq := errorNK_single hLen
    have hcast : (errorNK 0 1 L : ℝ) < ((V2.Sound.unit133 : ℚ) : ℝ) := by exact_mod_cast hq
    simpa [V2.Sound.unit133, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using hcast
  exact (starkFailure_le_nk G fits hAuth).trans_lt hErr

end SoundnessNK

/-! ## 3. Split-key wallet execution, proved wallet privacy, and proved framed browser privacy -/

/-- Split-key wallet execution and balanced-masking coupling for `GameNK`.
Notice: `WalletNK` does NOT assume `Close ... (D_NK n r + ...)`! It supplies the
tape-level execution matching (`KeyTapeMatchingNK`, discharging masking shifts via
`sectionDNK` → `translate_nk` → `equal_nk`), the `2^-211` seed-collision coupling
(`seedClose`, matching `V2.Compose.Experiment.Coupling.marginal`), and the visible
sublist/length facts (`observe_sublist`, `out_len`). -/
structure WalletNK {I V : Type} {h m n r L k : ℕ} (G : GameNK I V h m n r L k) where
  T : Type
  [finT : Fintype T]
  [nonemptyT : Nonempty T]
  enum : EnumerationNK
  matching : Keys h → KeyTapeMatchingNK T (Live.CampaignOut I V) n r enum
  /-- The real experiment's joint `(key, out)` law agrees with the tape-level wallet
  within the `2^-211` seed-collision loss (mirroring `Compose.Experiment.Coupling.marginal`). -/
  seedClose :
    V2.ZK3.Close (G.experiment.law.map fun s => (s.2.1, G.experiment.out s))
      ((V2.ZK.uniformOfFintype (Keys h)).bind fun x =>
        ((V2.ZK3.uniformOfFintype T).bind (matching x).real).map fun o => (x, o))
      seedCollisionLossNK
  /-- The visible oracle log is a sublist of the full byte-oracle trace. -/
  observe_sublist : ∀ s, (G.experiment.out s).1.Sublist (G.experiment.trace s)
  /-- Every observed output records exactly `r` visible requests. -/
  out_len : ∀ s, (G.experiment.out s).1.length = r

attribute [instance] WalletNK.finT WalletNK.nonemptyT

namespace WalletNK
variable {I V : Type} {h m n r L k : ℕ} {G : GameNK I V h m n r L k} (W : WalletNK G)

/-- Simulated joint `(key, campaignOut)` distribution built from the tape simulator `W.matching`. -/
def simulated : PMF (Keys h × Live.CampaignOut I V) :=
  (V2.ZK.uniformOfFintype (Keys h)).bind fun x =>
    ((V2.ZK3.uniformOfFintype W.T).bind (W.matching x).sim).map fun o => (x, o)

/-- Ideal observed `(key, campaignOut, poolExecution)` distribution (`W.ideal`). -/
def ideal : PMF ((Keys h × Live.CampaignOut I V) × V2.Compose.Execution) :=
  W.simulated.map G.experiment.reveal

/-- Length of `byteRun` equals `tr.length + len`. -/
private theorem byteRun_length (u : User) (len : ℕ) (tr : Trace) (y : Words len) :
    (byteRun u len tr y).length = tr.length + len := by
  induction len generalizing tr with
  | zero => rfl
  | succ len ih =>
    simp only [byteRun]
    rw [ih, List.length_cons]
    omega

/-- **Proved request-budget inequality (`r ≤ L`)**: derived directly from `W.observe_sublist`
and `W.out_len`, mirroring `Closeout7.wallet_budget`. -/
theorem budget (W : WalletNK G) : r ≤ L := by
  let s₀ : V2.Compose.Sample (SeedsNK n) h L := Classical.arbitrary _
  have hsub := (W.observe_sublist s₀).length_le
  rw [W.out_len s₀, ExperimentNK.trace, byteRun_length, List.length_nil, zero_add] at hsub
  exact hsub

/-- **Proved joint `(key, out)` privacy** via `tapes_close_nk` (`sectionDNK` → `translate_nk`
→ `equal_nk` → `matchTapesNK` → `publishNK` → `splitCostsNK`) + `W.seedClose`. -/
theorem marginal_privacy :
    V2.ZK3.Close (G.experiment.law.map fun s => (s.2.1, G.experiment.out s))
      W.simulated (D_NK n r + seedCollisionLossNK) := by
  have hTap : V2.ZK3.Close
      ((V2.ZK.uniformOfFintype (Keys h)).bind fun x =>
        ((V2.ZK3.uniformOfFintype W.T).bind (W.matching x).real).map fun o => (x, o))
      W.simulated (D_NK n r) := by
    unfold simulated
    refine V2.SimSound3.Close.bind_right (V2.ZK.uniformOfFintype (Keys h)) _ _ (D_NK n r)
      (D_NK_nonneg n r) fun x _ => ?_
    exact V2.SimSound3.Close.map (tapes_close_nk (W.matching x)) (fun o => (x, o))
  exact (W.seedClose.trans hTap).mono (by ring_nf; exact le_rfl)

/-- **Proved wallet transcript privacy on `G.experiment.observed`**:
`ZK3.Close G.experiment.observed W.ideal (D_NK n r + seedCollisionLossNK)`,
derived via `marginal_privacy` and `Close.map _ G.experiment.reveal`. -/
theorem wallet_privacy :
    V2.ZK3.Close G.experiment.observed W.ideal (D_NK n r + seedCollisionLossNK) := by
  have hmap := V2.SimSound3.Close.map W.marginal_privacy G.experiment.reveal
  rw [PMF.map_comp] at hmap
  exact hmap

/-- Framed browser-page real observation induced by a deterministic framing/preparation map
over the observed wallet transcript and execution. -/
def browserObserved {B : Type} (G : GameNK I V h m n r L k)
    (frame : (Keys h × Live.CampaignOut I V) × V2.Compose.Execution → B) : PMF B :=
  G.experiment.observed.map frame

/-- Framed browser-page ideal observation induced by the same framing map on `W.ideal`. -/
def browserIdeal {B : Type}
    (frame : (Keys h × Live.CampaignOut I V) × V2.Compose.Execution → B) : PMF B :=
  W.ideal.map frame

/-- **Proved framed browser-page transcript privacy**:
derived from `wallet_privacy` via `Close.map _ frame`. -/
theorem browser_privacy {B : Type}
    (frame : (Keys h × Live.CampaignOut I V) × V2.Compose.Execution → B) :
    V2.ZK3.Close (browserObserved G frame) (W.browserIdeal frame)
      (D_NK n r + seedCollisionLossNK) :=
  V2.SimSound3.Close.map W.wallet_privacy frame

/-- Framed browser driver privacy: if a framed browser execution `realBrowser` agrees in
distribution with `browserObserved G frame`, it is within `D_NK n r + 2^-211` of
the ideal framed browser distribution. -/
theorem browser_drive_privacy {B : Type}
    (frame : (Keys h × Live.CampaignOut I V) × V2.Compose.Execution → B)
    (realBrowser : PMF B) (hEq : realBrowser = browserObserved G frame) :
    V2.ZK3.Close realBrowser (W.browserIdeal frame) (D_NK n r + seedCollisionLossNK) := by
  rw [hEq]
  exact W.browser_privacy frame

end WalletNK

#print axioms missed_le_nk
#print axioms extract_of_authorised_nk
#print axioms starkFailure_le_nk
#print axioms starkFailure_single_nk
#print axioms WalletNK.budget
#print axioms WalletNK.marginal_privacy
#print axioms WalletNK.wallet_privacy
#print axioms WalletNK.browser_privacy
#print axioms WalletNK.browser_drive_privacy
end V2Model.NK.Game
