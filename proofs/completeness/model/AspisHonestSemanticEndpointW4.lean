import AspisHonestMaskedWideW4
import R3SemanticRemainingJoins

/-! W4, part 3: A_semantic (`EquationEndpoint`) for wallet-honest masked withdrawals and
transfers at QM31 challenges, from W1 to W3 and one named transcript identification (W5).

`R3SemanticRemainingJoins.EquationEndpoint pub rs data` says: for every opening view, claim and
ten round polynomials the verifier reads from the transcript rows `rs`, the ten-round equations
`R3SemanticEquationCore.Equations claim (terminal pub view data) alpha polys` hold, with alpha read
from rows 15..24.

1. `chain_of_accept` / `equations_of_accept`: the recursive sumcheck acceptance `accept d (n+1)`
   (R0P.Sumcheck) gives the round chain; at n + 1 = 10 the chain is `Equations` with the terminal
   `G alpha`. Proved by induction on the number of rounds; nothing is evaluated.
2. `equationEndpoint_of_identification`: if for every read the polynomials, the claim and the
   verifier's terminal are `P alpha`, `c` and `G alpha` (`TranscriptIdentifies`), and
   `accept 27 10 G c (P alpha) alpha` holds for every alpha, then `EquationEndpoint` holds.
3. `A_semantic_withdrawal` / `A_semantic_transfer`: item 2 at
   `G = virtualPolyZ (maskClaimsR0 B) pi (pubE x) B t preE eta`, `c = maskTotal (maskClaimsR0 B) pi t`,
   `P = HonestSemanticSumcheck.polys B pi (pubE x) t preE eta`, where `t` is the masked committed
   trace with the helper (AspisHonestMaskedWideW4); acceptance for every alpha is
   `semantic_accept_withdrawal_masked` / `_transfer_masked`.

The one premise not discharged here is `TranscriptIdentifies x rs data G c P` at those values. It
is W5's deliverable (identification of the transcript's round polynomials, claim and terminal). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticEndpointW4
open Polynomial R0P.Sumcheck

section Generic
variable {K : Type} [Field K]

/-- The round chain of an `(n+1)`-round sumcheck with claim `c` and terminal `t`. -/
def Chain (n : Nat) (c t : K) (alpha : Fin (n + 1) → K) (polys : Fin (n + 1) → K[X]) : Prop :=
  (polys 0).eval 0 + (polys 0).eval 1 = c ∧
  (∀ j : Fin n, (polys j.succ).eval 0 + (polys j.succ).eval 1 =
    (polys j.castSucc).eval (alpha j.castSucc)) ∧
  (polys (Fin.last n)).eval (alpha (Fin.last n)) = t

theorem chain_of_accept (d : Nat) : ∀ (n : Nat) (G : (Fin (n + 1) → K) → K) (c : K)
    (polys : Fin (n + 1) → K[X]) (alpha : Fin (n + 1) → K),
    accept d (n + 1) G c polys alpha → Chain n c (G alpha) alpha polys
  | 0, G, c, polys, alpha, h => by
      obtain ⟨_, h0, h1⟩ := h
      have h1' : G (Fin.cons (alpha 0) (fun i : Fin 0 => i.elim0)) = (polys 0).eval (alpha 0) := h1
      have e : (fun i : Fin 0 => (i.elim0 : K)) = Fin.tail alpha := funext fun i => i.elim0
      rw [e, Fin.cons_self_tail] at h1'
      exact ⟨h0, fun j => j.elim0, h1'.symm⟩
  | n + 1, G, c, polys, alpha, h => by
      obtain ⟨_, h0, hrest⟩ := h
      obtain ⟨i0, imid, ilast⟩ :=
        chain_of_accept d n (fun v => G (Fin.cons (alpha 0) v)) ((polys 0).eval (alpha 0))
          (Fin.tail polys) (Fin.tail alpha) hrest
      refine ⟨h0, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · rw [Fin.castSucc_zero]
          exact i0
        · rw [← Fin.succ_castSucc]
          exact imid k
      · rw [← Fin.succ_last]
        calc (polys (Fin.last n).succ).eval (alpha (Fin.last n).succ)
            = G (Fin.cons (alpha 0) (Fin.tail alpha)) := ilast
          _ = G alpha := by rw [Fin.cons_self_tail]

/-- Ten-round acceptance is the ten-round equations, with the terminal `G alpha`. -/
theorem equations_of_accept (G : (Fin 10 → K) → K) (c : K) (polys : Fin 10 → K[X])
    (alpha : Fin 10 → K) (h : accept 27 10 G c polys alpha) :
    AspisR1.R3SemanticEquationCore.Equations c (G alpha) alpha polys := by
  obtain ⟨h0, hmid, hlast⟩ := chain_of_accept 27 9 G c polys alpha h
  exact ⟨h0, hmid, hlast⟩

#print axioms chain_of_accept
#print axioms equations_of_accept
end Generic

section Concrete
open AspisR1 AspisR1.R3SemanticRemainingJoins LiteralAcceptanceTerminal R0P.Mask
open R0C.SemStatement R3SemanticEquationCore R0P.SemSource
open AspisV8R15.ExactTowerBase AspisWideTower

/-- The challenge vector rows 15..24 of a read view (as in `EquationEndpoint`). -/
def readAlpha (view : LiteralOpeningView.View) : Fin 10 → WideExact :=
  fun j => (view.semantic.map Prod.snd).getD (15 + j.val) 0

/-- W5's deliverable, stated as one proposition: on every read of the transcript rows `rs`, the
ten round polynomials are `P` at the read alpha, the claim is `c`, and the verifier's terminal is
`G` at the read alpha. -/
def TranscriptIdentifies (pub : R0P.Public SemanticPublicWire.M31) (rs : TranscriptRounds)
    (data : MatchingSupport.Data WideExact) (G : (Fin 10 → WideExact) → WideExact) (c : WideExact)
    (P : (Fin 10 → WideExact) → Fin 10 → Polynomial WideExact) : Prop :=
  ∀ (view : LiteralOpeningView.View) (claim : WideExact) (polynomials : Fin 10 → Polynomial WideExact),
    LiteralOpeningView.read rs = some view →
    claimOf (SelectedSemanticPrefixFacts.lift view.semantic) = some claim →
    semPolysZ (SelectedSemanticPrefixFacts.lift view.semantic) = some polynomials →
    polynomials = P (readAlpha view) ∧ claim = c ∧ terminal pub view data = G (readAlpha view)

theorem equationEndpoint_of_identification (pub : R0P.Public SemanticPublicWire.M31)
    (rs : TranscriptRounds) (data : MatchingSupport.Data WideExact)
    (G : (Fin 10 → WideExact) → WideExact) (c : WideExact)
    (P : (Fin 10 → WideExact) → Fin 10 → Polynomial WideExact)
    (hacc : ∀ alpha, accept 27 10 G c (P alpha) alpha)
    (hid : TranscriptIdentifies pub rs data G c P) :
    EquationEndpoint pub rs data := by
  intro view claim polys hopen hclaim hpolys
  obtain ⟨hp, hc, ht⟩ := hid view claim polys hopen hclaim hpolys
  rw [hp, hc, ht]
  exact equations_of_accept G c _ _ (hacc _)

/-- A_semantic for a wallet-honest masked withdrawal at QM31 challenges, given W5. -/
theorem A_semantic_withdrawal (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .withdrawal)
    (pi : Fin 1024 ≃ Fin 1024) (pre : Fin 14 → QM31Exact) (eta : WideExact)
    (pad : Fin 1024 → WideExact) (hp : AspisRefine.HonestHelperW2.ProverPad pad)
    (C : R0P.Trace HonestSpend.M31) (g d : Fin 1024 → QM31Exact)
    (hM : AspisRefine.HonestMaskReads.Agree C (AspisRefine.HonestCopyHelper.traceOf x w h.1 hv))
    (hpole : AspisRefine.HonestCopyHelper.OffPole (pre 0) (pre 1)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ (AspisRefine.HonestCopyHelper.traceOf x w h.1 hv)))
    (rs : TranscriptRounds) (data : MatchingSupport.Data WideExact)
    (W5 : let B := ConcretePackBasis.basis
      let preE : Fin 14 → WideExact := fun i => AspisRefine.WideW1X.liftQ (pre i)
      let t := AspisRefine.HonestCopyHelper.withHelper (AspisRefine.WideW1X.pubE x) (preE 0)
        (preE 1) pad (AspisRefine.MaskedWideW4.committed C g d)
      TranscriptIdentifies x rs data
        (virtualPolyZ (maskClaimsR0 B) pi (AspisRefine.WideW1X.pubE x) B t preE eta)
        (maskTotal (maskClaimsR0 B) pi t)
        (AspisRefine.HonestSemanticSumcheck.polys B pi (AspisRefine.WideW1X.pubE x) t preE eta)) :
    EquationEndpoint x rs data :=
  equationEndpoint_of_identification x rs data _ _ _
    (fun alpha => AspisRefine.MaskedWideW4.semantic_accept_withdrawal_masked x w h hv pi pre eta
      alpha pad hp C g d hM hpole) W5

/-- A_semantic for a wallet-honest masked private transfer at QM31 challenges, given W5. -/
theorem A_semantic_transfer (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer)
    (pi : Fin 1024 ≃ Fin 1024) (pre : Fin 14 → QM31Exact) (eta : WideExact)
    (pad : Fin 1024 → WideExact) (hp : AspisRefine.HonestHelperW2.ProverPad pad)
    (C : R0P.Trace HonestSpend.M31) (g d : Fin 1024 → QM31Exact)
    (hM : AspisRefine.HonestMaskReads.Agree C (AspisRefine.HonestCopyHelper.traceOfT x w h hv))
    (hpole : AspisRefine.HonestCopyHelper.OffPole (pre 0) (pre 1)
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ (AspisRefine.HonestCopyHelper.traceOfT x w h hv)))
    (rs : TranscriptRounds) (data : MatchingSupport.Data WideExact)
    (W5 : let B := ConcretePackBasis.basis
      let preE : Fin 14 → WideExact := fun i => AspisRefine.WideW1X.liftQ (pre i)
      let t := AspisRefine.HonestCopyHelper.withHelper (AspisRefine.WideW1X.pubE x) (preE 0)
        (preE 1) pad (AspisRefine.MaskedWideW4.committed C g d)
      TranscriptIdentifies x rs data
        (virtualPolyZ (maskClaimsR0 B) pi (AspisRefine.WideW1X.pubE x) B t preE eta)
        (maskTotal (maskClaimsR0 B) pi t)
        (AspisRefine.HonestSemanticSumcheck.polys B pi (AspisRefine.WideW1X.pubE x) t preE eta)) :
    EquationEndpoint x rs data :=
  equationEndpoint_of_identification x rs data _ _ _
    (fun alpha => AspisRefine.MaskedWideW4.semantic_accept_transfer_masked x w h hv pi pre eta
      alpha pad hp C g d hM hpole) W5

theorem A_semantic_withdrawal_total (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .withdrawal)
    (pi : Fin 1024 ≃ Fin 1024) (pre : Fin 14 → QM31Exact) (eta : WideExact)
    (pad : Fin 1024 → WideExact) (hp : AspisRefine.HonestHelperW2.ProverPad pad)
    (C : R0P.Trace HonestSpend.M31) (g d : Fin 1024 → QM31Exact)
    (hM : AspisRefine.HonestMaskReads.Agree C (AspisRefine.HonestCopyHelper.traceOf x w h.1 hv))
    (rs : TranscriptRounds) (data : MatchingSupport.Data WideExact)
    (W5 : let B := ConcretePackBasis.basis
      let preE : Fin 14 → WideExact := fun i => AspisRefine.WideW1X.liftQ (pre i)
      let t := AspisRefine.HonestCopyHelper.withHelper (AspisRefine.WideW1X.pubE x) (preE 0)
        (preE 1) pad (AspisRefine.MaskedWideW4.committed C g d)
      TranscriptIdentifies x rs data
        (virtualPolyZ (maskClaimsR0 B) pi (AspisRefine.WideW1X.pubE x) B t preE eta)
        (maskTotal (maskClaimsR0 B) pi t)
        (AspisRefine.HonestSemanticSumcheck.polys B pi (AspisRefine.WideW1X.pubE x) t preE eta)) :
    EquationEndpoint x rs data :=
  equationEndpoint_of_identification x rs data _ _ _
    (fun alpha => AspisRefine.MaskedWideW4.semantic_accept_withdrawal_masked_total x w h hv pi pre eta
      alpha pad hp C g d hM) W5

theorem A_semantic_transfer_total (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer)
    (pi : Fin 1024 ≃ Fin 1024) (pre : Fin 14 → QM31Exact) (eta : WideExact)
    (pad : Fin 1024 → WideExact) (hp : AspisRefine.HonestHelperW2.ProverPad pad)
    (C : R0P.Trace HonestSpend.M31) (g d : Fin 1024 → QM31Exact)
    (hM : AspisRefine.HonestMaskReads.Agree C (AspisRefine.HonestCopyHelper.traceOfT x w h hv))
    (rs : TranscriptRounds) (data : MatchingSupport.Data WideExact)
    (W5 : let B := ConcretePackBasis.basis
      let preE : Fin 14 → WideExact := fun i => AspisRefine.WideW1X.liftQ (pre i)
      let t := AspisRefine.HonestCopyHelper.withHelper (AspisRefine.WideW1X.pubE x) (preE 0)
        (preE 1) pad (AspisRefine.MaskedWideW4.committed C g d)
      TranscriptIdentifies x rs data
        (virtualPolyZ (maskClaimsR0 B) pi (AspisRefine.WideW1X.pubE x) B t preE eta)
        (maskTotal (maskClaimsR0 B) pi t)
        (AspisRefine.HonestSemanticSumcheck.polys B pi (AspisRefine.WideW1X.pubE x) t preE eta)) :
    EquationEndpoint x rs data :=
  equationEndpoint_of_identification x rs data _ _ _
    (fun alpha => AspisRefine.MaskedWideW4.semantic_accept_transfer_masked_total x w h hv pi pre eta
      alpha pad hp C g d hM) W5

#print axioms equationEndpoint_of_identification
#print axioms A_semantic_withdrawal
#print axioms A_semantic_transfer
#print axioms A_semantic_withdrawal_total
#print axioms A_semantic_transfer_total
end Concrete
end AspisRefine.SemanticEndpointW4
