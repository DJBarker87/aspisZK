import AspisRR219First
import AspisRR218Hit

/-! Round 219, item 3 (reshaped): the data of the forged hit.

Round 33's `HitInPrefix40` goes from a hit of the transcript classifier on the forged proof's
rounds to `hitsChain3` on the charged trace.  `hitsChain3` forgets WHICH decoded start carries the
hit.  Here the same proof is run to its data: the forged proof's own row `n` has a first-cell
address `a` (`firstCell (chainR33 ..) n = some a`), `a` is read in the charged trace, the decoder
decodes a chain at `a`, and that chain ends in the classifier's bad event for the forged prefix.

* `forged_start_data`: the generic form (a copy of `StartChargeHit.hit_implies_chain` with the
  existential kept).
* `forged_start_data40`: the Aspis form (a copy of `AspisR33.CleanRun.hit_implies_chain`).
* `forged_start_charged`: the round-33 premises (`hit_in_prefix40`) give that data on the charged
  trace.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.Round219
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisR1.AllAddressFiatShamir AspisR1.AcceptedAdaptiveFiatShamir AspisR1.GenericNoHit
open AspisR1.StartChargeHit
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33.CleanRun

section Generic
variable {X M C W Pf I A Y : Type}
variable [DecidableEq I] [Inhabited A] [Fintype A]

theorem forged_start_data
    (pr : FS2.Protocol X M C W Pf I A)
    (bad : Prefix X M C → M → C → Prop)
    (dec : R0C.V3.Dec X M C I A Y)
    (H : I → A) (v : View I A ((X × Pf) × Bool))
    (hreads : ∀ n a, n < pr.r → firstCell (pr.chain H v.2.1.1 v.2.1.2 n) = some a →
      a ∈ v.1.map Prod.fst)
    (hne : ChainsRead pr)
    (hdecodes : ∀ n a, n < pr.r → firstCell (pr.chain H v.2.1.1 v.2.1.2 n) = some a →
      ∃ own pend g, dec a (tableBefore emptyTable v.1 a) = some (own,pend,g) ∧
        bfollow g (traceFrom v.1 a) own pend (tableBefore emptyTable v.1 a) =
          some (pr.transcript H v.2.1.1 v.2.1.2 n, pr.msg v.2.1.2 n,
            pr.chal H v.2.1.1 v.2.1.2 n))
    (hhit : hitFrom bad v.2.1.1 [] (pr.transcript H v.2.1.1 v.2.1.2 pr.r).rounds) :
    ∃ n, n < pr.r ∧ ∃ a, firstCell (pr.chain H v.2.1.1 v.2.1.2 n) = some a ∧
      a ∈ v.1.map Prod.fst ∧
      ∃ own pend g P m c, dec a (tableBefore emptyTable v.1 a) = some (own, pend, g) ∧
        bfollow g (traceFrom v.1 a) own pend (tableBefore emptyTable v.1 a) = some (P, m, c) ∧
        bad P m c := by
  classical
  let x := v.2.1.1
  let π := v.2.1.2
  have hpre : ∀ k, k ≤ pr.r → (pr.transcript H x π k).rounds =
      ((pr.transcript H x π pr.r).rounds).take k := by
    intro k hk
    have e1 : (pr.transcript H x π k).rounds =
        (List.range k).map (fun j => (pr.msg π j, pr.chal H x π j)) := by
      clear hk
      induction k with
      | zero => rfl
      | succ n ih =>
        change (pr.transcript H x π n).rounds ++ [(pr.msg π n, pr.chal H x π n)] = _
        rw [ih, List.range_succ, List.map_append, List.map_singleton]
    have e2 : (pr.transcript H x π pr.r).rounds =
        (List.range pr.r).map (fun j => (pr.msg π j, pr.chal H x π j)) := by
      generalize pr.r = m
      induction m with
      | zero => rfl
      | succ n ih =>
        change (pr.transcript H x π n).rounds ++ [(pr.msg π n, pr.chal H x π n)] = _
        rw [ih, List.range_succ, List.map_append, List.map_singleton]
    rw [e1, e2, ← List.map_take, List.take_range]
    simp [Nat.min_eq_left hk]
  obtain ⟨i, hbad⟩ := hitFrom_exists_bad bad x []
    (pr.transcript H x π pr.r).rounds hhit
  have hrows : ∀ n, (pr.transcript H x π n).rounds =
      (List.range n).map (fun j => (pr.msg π j, pr.chal H x π j)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change (pr.transcript H x π n).rounds ++ [(pr.msg π n, pr.chal H x π n)] = _
      rw [ih, List.range_succ, List.map_append, List.map_singleton]
  have hstat : ∀ n, (pr.transcript H x π n).statement = x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [FS2.Protocol.transcript, Prefix.ext, ih]
  have hi : i.val < pr.r := by
    simpa only [hrows, List.length_map, List.length_range] using i.isLt
  have hprefix : (pr.transcript H x π i.val).rounds =
      ((pr.transcript H x π pr.r).rounds).take i.val := hpre i.val (Nat.le_of_lt hi)
  have hindex : (pr.transcript H x π pr.r).rounds[i.val]'(by simpa [hrows] using hi) =
      (pr.msg π i.val, pr.chal H x π i.val) := by
    have hidx : ((List.range pr.r).map (fun j => (pr.msg π j, pr.chal H x π j)))[i.val]'(by simpa using hi) =
        (pr.msg π i.val, pr.chal H x π i.val) := by simp [hi]
    simpa only [hrows, List.getElem_map] using hidx
  have hp_bad : bad (pr.transcript H x π i.val) (pr.msg π i.val) (pr.chal H x π i.val) := by
    have hb := hbad
    simp only [List.nil_append] at hb
    rw [hindex] at hb
    have hP : pr.transcript H x π i.val =
        ⟨x, ((pr.transcript H x π pr.r).rounds).take i.val⟩ := by
      cases hq : pr.transcript H x π i.val with
      | mk s rs =>
        simp only [Prefix.mk.injEq]
        constructor
        · simpa [hq] using hstat i.val
        · simpa [hq] using hprefix
    rw [hP]
    exact hb
  have hne' := hne i.val (pr.transcript H x π i.val) (pr.msg π i.val) hi
  obtain ⟨a, ha⟩ : ∃ a, firstCell (pr.chain H x π i.val) = some a := by
    cases h : firstCell (pr.chain H x π i.val) with
    | none => exact absurd h hne'
    | some a => exact ⟨a, rfl⟩
  obtain ⟨own, pend, g, hdecode, hfollow⟩ := hdecodes i.val a hi ha
  exact ⟨i.val, hi, a, ha, hreads i.val a hi ha, own, pend, g, _, _, _, hdecode, hfollow, hp_bad⟩

end Generic

open AspisR33 in
attribute [local irreducible] R0C.V3.hitsChain3 GenericNoHit.hitFrom AspisAcceptance.bad
  AspisRows40.Protocol.protocol transcriptR33 effectiveProof LiteralByteProtocol.protocol

open AspisR33 in
/-- The Aspis form of `forged_start_data`: a copy of `AspisR33.CleanRun.hit_implies_chain` that
keeps the start. -/
theorem forged_start_data40 (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (v : RawCutProverCompiler.RunView)
    (reads : ∀ n a, n < 40 → firstCell (chainR33 (pr D) s H v.2.1.1 v.2.1.2 n) = some a →
      a ∈ v.1.map Prod.fst)
    (hd : Decodes40 D s H v)
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS) v.2.1.1 []
      (transcriptR33 (pr D) s H v.2.1.1 v.2.1.2 40).rounds) :
    ∃ n, n < 40 ∧ ∃ a, firstCell (chainR33 (pr D) s H v.2.1.1 v.2.1.2 n) = some a ∧
      a ∈ v.1.map Prod.fst ∧
      ∃ own pend g P m c,
        AspisRows40.FinalStarts.decFinal a (tableBefore emptyTable v.1 a) = some (own, pend, g) ∧
        bfollow g (traceFrom v.1 a) own pend (tableBefore emptyTable v.1 a) = some (P, m, c) ∧
        AspisAcceptance.bad AspisOneTx.decodePairS P m c := by
  let e : RawCutProverCompiler.RunView := (v.1, ((v.2.1.1, effectiveProof D s H v.2.1.1 v.2.1.2), true))
  rw [transcript_effective] at hit
  obtain ⟨n, hn, a, hf, hmem, rest⟩ := forged_start_data (AspisRows40.Protocol.protocol D)
    (AspisAcceptance.bad AspisOneTx.decodePairS) AspisRows40.FinalStarts.decFinal H e
    (by
      intro n a hn hf
      exact reads n a (by simpa only [AspisRows40.Protocol.protocol_r] using hn)
        (by rw [chain_effective]; exact hf))
    (AspisRec40.CleanRun.chains_read D)
    (by
      intro n a hn hf
      have h := hd n a (by simpa only [AspisRows40.Protocol.protocol_r] using hn)
        (by rw [chain_effective]; exact hf)
      rw [transcript_effective, effectiveMessage_eq, chain_effective] at h
      simpa only [e, AspisRows40.Protocol.protocol_msg, LiteralByteProtocol.protocol,
        FS2.Protocol.chal] using h)
    (by simpa only [AspisRows40.Protocol.protocol_r] using hit)
  refine ⟨n, by simpa only [AspisRows40.Protocol.protocol_r] using hn, a, ?_, hmem, ?_⟩
  · rw [chain_effective]
    exact hf
  · obtain ⟨own, pend, g, P, m, c, h1, h2, h3⟩ := rest
    refine ⟨own, pend, g, P, m, c, h1, ?_, h3⟩
    simpa only [e] using h2

#print axioms forged_start_data40

#print axioms forged_start_data
end AspisRR.Round219
end
