import F2MorningReplayDrawTree
import F2MorningSelectedProviderDriver

/-! Make the actual driver's simulator randomness explicit, retaining the
same ordered journal and both the public and KDF interactions. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2
open AspisRR.RealWitnessGame AspisRR.RealCoupling AspisRR.RealSimSplit AspisRR.RealSwap
open AspisE2E.F2Count AspisE2E.F2Reduction AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open ManySpend ManySpend.Multi
open PTOP.AspisPrivacyCertificate50P (PC50)
open PVSim.Causal
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)

namespace DrawTree
variable {m : Nat} {Coin R S : Type} {T : Fin m → Type}

/-- For a fixed tape the resulting computation is an ordinary counted
KDF program with the original refusal ordinal advances. -/
def resolve (t : Nat → CoinRow Coin T) : DrawTree Coin T R → Nat → KQ R
  | .done r, _ => .ret r
  | .skip q, i => resolve t q (i+1)
  | .call j k, i => resolve t (k (t i).1 ((t i).2 j)) (i+1)
  | .kdf q k, i => .query q fun y => resolve t (k y) i

theorem resolve_map (t : Nat → CoinRow Coin T) (p : DrawTree Coin T R) (i : Nat) (f : R → S) :
    resolve t (p.map f) i = (resolve t p i).map f := by
  induction p generalizing i with
  | done => rfl
  | skip _ ih => exact ih (i+1)
  | call j _ ih => exact ih (t i).1 ((t i).2 j) (i+1)
  | kdf _ _ ih => simp only [map, resolve, QProg.map, QProg.bind, ih]
theorem fits_map (F : Point → WitnessHardnessN1.Key) (p : DrawTree Coin T R) (n : Nat) (f : R → S) :
    (p.map f).Fits F n ↔ p.Fits F n := by
  induction p generalizing n with
  | done => rfl
  | skip _ ih | call _ _ ih | kdf _ _ ih => simp only [map, Fits, ih]

private theorem tapeTail {i n : Nat} (t : Nat → CoinRow Coin T) (xs : Fin (n+1) → CoinRow Coin T)
    (h : ∀ k : Fin (n+1), t (i+k.val) = xs k) (k : Fin n) :
    t (i+1+k.val) = Fin.tail xs k := by
  have ha : i+1+k.val = i+k.succ.val := by simp only [Fin.val_succ]; omega
  rw [ha]
  exact h k.succ

theorem eager_resolve (F : Point → WitnessHardnessN1.Key) (fallback : CoinRow Coin T)
    (p : DrawTree Coin T R) (t : Nat → CoinRow Coin T) (i n : Nat)
    (xs : Fin n → CoinRow Coin T) (h : ∀ k : Fin n, t (i+k.val) = xs k) (hf : p.Fits F n) :
    eager F fallback p n xs = (run F (resolve t p i), qs F (resolve t p i)) := by
  induction p generalizing n i with
  | done => rfl
  | skip q ih =>
    cases n with
    | zero => exact (Nat.lt_irrefl _ hf.1).elim
    | succ n => exact ih (i+1) n (Fin.tail xs) (tapeTail t xs h) hf.2
  | call j k ih =>
    cases n with
    | zero => exact (Nat.lt_irrefl _ hf.1).elim
    | succ n =>
      have h0 : t i = xs 0 := by simpa only [Fin.val_zero, Nat.add_zero] using h 0
      simp only [eager, resolve, h0]
      exact ih (xs 0).1 ((xs 0).2 j) (i+1) n (Fin.tail xs) (tapeTail t xs h) (hf.2 _ _)
  | kdf q k ih =>
    simp only [eager, resolve, run, qs, ih (F q) i n xs h hf]

end DrawTree

variable {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E] {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Row pivot K E) (entry : Nat → Fin m) (serialize : Serializer8)
private abbrev Pub := ManySpend2.AspisPublication.Publication
private abbrev Script (K : Type) := Explicit AspisRR.Public (ManySpend.Witness K) Request Pub Bytes State Unit
private abbrev Receipt := PRun AspisRR.Public Request Pub Bytes State Unit (Bool × WalletStore × WalletStore)
private abbrev ReplayResult := Receipt × List AspisRR.Public

variable (RP : ProgProvider Unit AspisRR.Public (ManySpend.Witness K) Request Pub Bytes State Unit
  WalletStore WalletStore (MultiTable.Seed rows) PC50 (MultiTable.SimSample rows))
variable (env : Environment AspisRR.Public (ManySpend.Witness K) Pub Bytes State Unit (MultiTable.Seed rows))
variable (v : WView Bytes State (MultiTable.Seed rows)) (x0 : AspisRR.Public)
variable (O : Unit × Request → Option AspisRR.Public)

/-- The old explicit replay with its public answers resolved and its
row coins moved into typed draw nodes. -/
def compileDraw (sha : Bytes → State) (own : Nat → MultiTable.Seed rows) : Script K → WalletStore → WalletStore → Nat → Nat → Nat → OracleState Bytes State →
    DrawTree PC50 (Multi.TapeFor (MultiTable.protocols rows)) ReplayResult
  | .stop b, st, ss, _, _, _, s => .done (⟨(b, st, ss), [], s⟩, [])
  | .ask q next, st, ss, i, j, o, s =>
    let a := effective s.patches sha q
    (compileDraw sha own (next a) (RP.base.observeRead q a st) (RP.base.simObserveRead q a ss) i j o
      {s with reads := (q, .requester) :: s.reads}).map fun z =>
        (⟨z.1.result, .inl (.read .requester q a) :: (hitList s.patches .requester q ++ z.1.journal), z.1.final⟩, z.2)
  | .call r deliver next, st, ss, i, j, o, s =>
    if @decide (RP.base.allowed () r) (RP.base.allowedDecidable () r) then
      let ans := O ((),r)
      let x := ans.getD x0
      let k := entry r.note
      let row := rows k
      .call k fun pc tape =>
        let t := (selectedCall row.protocol row.ready serialize i x ss pc tape).runFrom sha s
        (compileDraw sha own (next (if deliver then some t.result.1 else none)) st t.result.2 (i+1) j o t.final).map
          fun z => (⟨z.1.result, .inl (.event (.request i r x)) :: .inl (.event (.checked i x true)) ::
            (t.journal ++ (.inl (.event (.replyReturned i t.result.1 deliver)) :: z.1.journal)), z.1.final⟩,
            ans.toList ++ z.2)
    else
      .skip ((compileDraw sha own (next (if deliver then some none else none)) st ss (i+1) j o s).map
        fun z => (⟨z.1.result, .inl (.event (.request i r x0)) :: .inl (.event (.checked i x0 false)) ::
          .inl (.event (.replyReturned i none deliver)) :: z.1.journal, z.1.final⟩, z.2))
  | .prove x w next, st, ss, i, j, o, s =>
    let t := (embed (external RP.base (.ownProver o)
      (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
        then env.ownProve () x w (own o) else .done none) st ss)).runFrom sha s
    (compileDraw sha own (next t.result.1) t.result.2.1 t.result.2.2 i j (o+1) t.final).map fun z =>
      (⟨z.1.result, t.journal ++ (.inl (.event (.ownReply x t.result.1)) :: z.1.journal), z.1.final⟩, z.2)
  | .submit code next, st, ss, i, j, o, s =>
    let t := (embed (external RP.base .requester code st ss)).runFrom sha s
    let u := (embed (external RP.base (.verifier j) (env.verify t.result.1) t.result.2.1 t.result.2.2)).runFrom
      sha t.final
    (compileDraw sha own (next u.result.1) u.result.2.1 u.result.2.2 i (j+1) o u.final).map fun z =>
      (⟨z.1.result, t.journal ++ (u.journal ++
        (.inl (.event (.submitted j t.result.1 u.result.1)) :: z.1.journal)), z.1.final⟩, z.2)
  | .advance proposed next, st, ss, i, j, o, s =>
    (compileDraw sha own next st ss i j o s).map fun z =>
      (⟨z.1.result, .inl (.event (.contextChanged (env.contextStep () proposed))) :: z.1.journal, z.1.final⟩, z.2)
  | .kdf q next, st, ss, i, j, o, s => .kdf q fun y => compileDraw sha own (next y) st ss i j o s

private theorem kq_map_comp {R S T : Type} (p : KQ R) (f : R → S) (g : S → T) :
    (p.map f).map g = p.map (fun z => g (f z)) := by
  induction p with
  | ret => rfl
  | query _ _ ih =>
    simp only [QProg.map,QProg.bind]
    congr 1
    funext y
    exact ih y

theorem resolve_compileDraw
    (p : Script K) (st ss : WalletStore) (i j o : Nat) (s : OracleState Bytes State) :
    DrawTree.resolve (fun k => replayCoin (MultiTable.protocols rows) (v.simSamplerCoins k))
      (compileDraw rows entry serialize RP env x0 O v.oracle v.ownCoins p st ss i j o s) i =
      (compileJ (selectedProvider rows entry serialize RP) env v x0 p () st ss i j o s).toKQ O := by
  have hb : (selectedProvider rows entry serialize RP).base = RP.base := rfl
  induction p generalizing st ss i j o s with
  | stop => rfl
  | call r d next ih =>
    have hc (x : AspisRR.Public) :
        simPhaseCall (selectedProvider rows entry serialize RP) i () r x ss (v.simSamplerCoins i) (v.simCodeCoins i) =
          selectedCall (rows (entry r.note)).protocol (rows (entry r.note)).ready serialize i x ss
            (v.simSamplerCoins i).simCoins ((v.simSamplerCoins i).tapes (entry r.note)) := rfl
    simp only [compileDraw, compileJ]
    split
    · rename_i h
      have hd : @decide _ ((selectedProvider rows entry serialize RP).base.allowedDecidable () r) = true := h
      rw [ite_eq_left hd]
      simp only [Inter.toKQ, DrawTree.resolve, DrawTree.resolve_map, hc, ih, toKQ_push]
      simp only [replayCoin]
      erw [kq_map_comp]
    · rename_i h
      have hd : ¬ @decide _ ((selectedProvider rows entry serialize RP).base.allowedDecidable () r) = true := h
      rw [ite_eq_right hd]
      simp only [DrawTree.resolve, DrawTree.resolve_map, toKQ_push, ih]
  | prove x w _ ih =>
    have hd : @decide _ ((selectedProvider rows entry serialize RP).base.relationDecidable x w) =
        @decide _ (RP.base.relationDecidable x w) := rfl
    simp only [compileDraw, compileJ, hb, hd, DrawTree.resolve_map, toKQ_push, ih]
  | ask _ _ ih | submit _ _ ih | advance _ _ ih =>
    simp only [compileDraw, compileJ, hb, DrawTree.resolve_map, toKQ_push, ih]
  | kdf _ _ ih =>
    simp only [compileDraw, compileJ, DrawTree.resolve, Inter.toKQ, ih]

theorem compileDraw_fits (F : Point → WitnessHardnessN1.Key) (p : Script K)
    (st ss : WalletStore) (i j o cap : Nat) (s : OracleState Bytes State)
    (h : CallsOK (fun k => k < cap) (forget F p) i) :
    (compileDraw rows entry serialize RP env x0 O v.oracle v.ownCoins p st ss i j o s).Fits F (cap-i) := by
  induction p generalizing st ss i j o s with
  | stop => exact trivial
  | call r d next ih =>
    simp only [forget, CallsOK] at h
    simp only [compileDraw]
    split
    · simp only [DrawTree.Fits, DrawTree.fits_map]
      refine ⟨by omega, fun c t => ?_⟩
      rw [← show cap - (i+1) = cap-i-1 by omega]
      exact ih _ _ _ _ _ _ _ (h.2 _)
    · simp only [DrawTree.Fits, DrawTree.fits_map]
      refine ⟨by omega, ?_⟩
      rw [← show cap - (i+1) = cap-i-1 by omega]
      exact ih _ _ _ _ _ _ _ (h.2 _)
  | ask _ _ ih | prove _ _ _ ih | submit _ _ ih =>
    simp only [forget, CallsOK] at h
    rw [compileDraw, DrawTree.fits_map]
    exact ih _ _ _ _ _ _ _ (h _)
  | advance _ _ ih =>
    simp only [forget, CallsOK] at h
    rw [compileDraw, DrawTree.fits_map]
    exact ih _ _ _ _ _ _ h
  | kdf q _ ih =>
    exact ih (F q) _ _ _ _ _ _ h

#print axioms DrawTree.eager_resolve
#print axioms resolve_compileDraw
#print axioms compileDraw_fits
end AspisE2E.F2Morning.Probe
