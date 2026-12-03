import AspisRRRealAssemble
import AspisRRRealKSBridge

/-! The single generic end-to-end theorem (RR-REAL-ASSEMBLE-RECORD.md):
the repaired generic chain (AspisRRRealAssemble.lean, R1-R3) combined with the
KS bridge (`ksbridge_count`, AspisRRRealKSBridge.lean), for ONE campaign and ONE
law, with the model verifier `verifyI D` as the environment's verifier and the
lane extractor `extF D c` with its coins averaged.

Also: the guard of the bridge is jointly satisfiable with `OracleResample` for
EVERY campaign (`guard_law_exists`): the product of any law on family and coins
with the uniform law on the union of the (finitely many) carriers of the mapped
coupled programs.

No existing file is edited. Not a security result. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RealAssembleFinal
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R19.OracleResampling (mean)
open AspisV8R19.CausalFirstHitUnionBound (indicator)

abbrev Pub := AspisR1.RawCutProverCompiler.Public

theorem cmean_eq_mean {X : Type} [Fintype X] (f : X → ℚ) : cmean f = mean f := rfl

instance coins_nonempty : Nonempty Coins :=
  ⟨fun _ => (fun _ _ => ⟨0, by positivity⟩, fun _ _ => ⟨0, by positivity⟩)⟩

/-! ## 1. The guard for one campaign: a finite union of carriers -/

/-- The union of the carriers (all addresses over all answers) of the lane
campaigns of finitely many coupled programs. -/
def carrierOf (D : Decoder) (pad : Input) (k : Nat) : List (CProg Input Bytes State) → Finset Bytes
  | [] => ∅
  | P :: ps => addrs (AspisRR.RoundKS2.camp D dsep (advOf pad P) k [] []) ∪ carrierOf D pad k ps

theorem sub_carrierOf (D : Decoder) (pad : Input) (k : Nat) :
    ∀ (ps : List (CProg Input Bytes State)) (P : CProg Input Bytes State),
      P ∈ ps → addrs (AspisRR.RoundKS2.camp D dsep (advOf pad P) k [] []) ⊆ carrierOf D pad k ps
  | [], P, h => by simp at h
  | P' :: ps, P, h => by
    rcases List.mem_cons.mp h with rfl | h
    · intro x hx; exact Finset.mem_union_left _ hx
    · intro x hx; exact Finset.mem_union_right _ (sub_carrierOf D pad k ps P h hx)

/-- A carrier law realises lazy sampling on every program whose carrier it covers. -/
theorem realizesLazyFor_sub (Cr : Finset Bytes) {O : Type} (p : LProgram Bytes State O) (h : addrs p ⊆ Cr) :
    RealizesLazyFor (carrierLaw Cr) p := by
  intro ev
  rw [carrier_mass]
  exact carrier_law Cr p (fun _ => none) (fun v => indicator (ev v)) h

/-- R2 satisfiability. For ANY campaign `C` and ANY law `claw` on family and coins,
the product of `claw` with the carrier law of `C`'s mapped coupled programs
satisfies `OracleResample` and the guard at every support draw. The oracle law
depends on the campaign (not on the draw). -/
theorem guard_law_exists {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (ctx : Ctx)
    (C : Campaign Pub Witness Request Input Bytes State Ctx) (D : Decoder) (pad : Input) (k : Nat)
    (claw : HonestCall.Law (Draw Secrets Bytes State Seed)) :
    ∃ olaw : HonestCall.Law (Bytes → State),
      OracleResample (prodLaw claw olaw) olaw ∧
      ∀ d ∈ (prodLaw claw olaw).weights.map Prod.fst, ∃ pad' : Input,
        RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad' (coupledOf RP E ctx C d)) k [] []) := by
  refine ⟨carrierLaw (carrierOf D pad k (claw.weights.map fun z => coupledOf RP E ctx C z.1)),
    prodLaw_resample _ _, ?_⟩
  intro d hd
  obtain ⟨z, hz, H, rfl⟩ := mem_prodLaw claw _ d hd
  refine ⟨pad, realizesLazyFor_sub _ _ (sub_carrierOf D pad k _ _ ?_)⟩
  rw [coupledOf_oracle]
  exact List.mem_map.mpr ⟨z, hz, rfl⟩

/-! ## 2. The final generic theorem -/

/-- THE SINGLE GENERIC END-TO-END THEOREM, for ONE campaign `C` and ONE law, with
the model verifier as the environment's verifier and the lane extractor with
coins averaged. Every premise is visible. -/
theorem rr_delivered_generic_final
    {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (C : Campaign Pub Witness Request Input Bytes State Ctx)
    (eps0 B2 B3 : ℚ) (Qh S I k : Nat)
    (hver : E.verify = verifyI D)
    (hstmt : RP.base.publicationStatement = Input.statement)
    (hT : VisibleTransportFor RP E ctx law C eps0)
    (hA : SimDeliveredAlignedFor RP E V ctx law C)
    (hI : OracleResample law olaw)
    (hG : ∀ d ∈ law.weights.map Prod.fst, ∃ pad : Input,
      RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad (coupledOf RP E ctx C d)) k [] []))
    (hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C { d with oracle := H })) ≤ k)
    (h2 : mean (fun c : Coins => law.mass (fun d =>
      ShownReuseFailureC RP V RelS (extF D c) (simJournal RP E ctx C d))) ≤ B2)
    (h3 : mean (fun c : Coins => law.mass (fun d =>
      HiddenPatchFailureC RP V RelS (extF D c) (simJournal RP E ctx C d))) ≤ B3) :
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Kcount (Qh + S + I) k + B2 + B3 + eps0 +
        mean (fun c : Coins => witnessAdvantageAnyX RP.base V RelS law (witnessAdversaryC RP E V ctx x0 C (extF D c))) := by
  have hK : ∀ d ∈ law.weights.map Prod.fst, cmean (fun c : Coins => olaw.mass (fun H =>
      CFail RP.base.publicationStatement RelS (extF D c) ((coupledOf RP E ctx C d).run E.verify H))) ≤
      Kcount (Qh + S + I) k := by
    intro d hd
    obtain ⟨pad, hR⟩ := hG d hd
    have hbP : ∀ H, segCount .caller ((coupledOf RP E ctx C d).run (verifyI D) H) +
        segCount .sim ((coupledOf RP E ctx C d).run (verifyI D) H) ≤ Qh + S ∧
        segCount .iv ((coupledOf RP E ctx C d).run (verifyI D) H) ≤ I ∧
        subCount ((coupledOf RP E ctx C d).run (verifyI D) H) ≤ k := by
      intro H
      obtain ⟨r1, r2, r3, _, r5⟩ := coupled_reads_le RP E ctx C { d with oracle := H }
      obtain ⟨b1, b2, b3, b4⟩ := hb d hd H
      rw [coupledOf_oracle, hver] at r1 r2 r3 r5
      dsimp only at r1 r2 r3 r5
      exact ⟨by omega, by omega, by omega⟩
    rw [hstmt, hver, cmean_eq_mean]
    exact ksbridge_count D olaw pad (coupledOf RP E ctx C d) (Qh + S) I k hR hbP
  exact rr_delivered_avg RP E V ctx RelS law (extF D) x0 olaw C eps0 _ B2 B3 hT hA hI hK h2 h3

/-- The same with the product carrier law of `guard_law_exists`: `OracleResample`
and the guard are discharged; transport, alignment, budgets, B2, B3 remain, now
stated for that law. -/
theorem rr_delivered_generic_final_carrier
    {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (x0 : Pub) (pad : Input)
    (claw : HonestCall.Law (Draw Secrets Bytes State Seed))
    (C : Campaign Pub Witness Request Input Bytes State Ctx)
    (eps0 B2 B3 : ℚ) (Qh S I k : Nat)
    (hver : E.verify = verifyI D)
    (hstmt : RP.base.publicationStatement = Input.statement) :
    let olaw := carrierLaw (carrierOf D pad k (claw.weights.map fun z => coupledOf RP E ctx C z.1))
    let law := prodLaw claw olaw
    VisibleTransportFor RP E ctx law C eps0 →
    SimDeliveredAlignedFor RP E V ctx law C →
    (∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C { d with oracle := H })) ≤ k) →
    mean (fun c : Coins => law.mass (fun d =>
      ShownReuseFailureC RP V RelS (extF D c) (simJournal RP E ctx C d))) ≤ B2 →
    mean (fun c : Coins => law.mass (fun d =>
      HiddenPatchFailureC RP V RelS (extF D c) (simJournal RP E ctx C d))) ≤ B3 →
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Kcount (Qh + S + I) k + B2 + B3 + eps0 +
        mean (fun c : Coins => witnessAdvantageAnyX RP.base V RelS law (witnessAdversaryC RP E V ctx x0 C (extF D c))) := by
  intro olaw law hT hA hb h2 h3
  refine rr_delivered_generic_final RP E V ctx D x0 law olaw C eps0 B2 B3 Qh S I k hver hstmt hT hA
    (prodLaw_resample _ _) ?_ hb h2 h3
  intro d hd
  obtain ⟨z, hz, H, rfl⟩ := mem_prodLaw claw olaw d hd
  refine ⟨pad, realizesLazyFor_sub _ _ (sub_carrierOf D pad k _ _ ?_)⟩
  rw [coupledOf_oracle]
  exact List.mem_map.mpr ⟨z, hz, rfl⟩

end AspisRR.RealAssembleFinal

#check @AspisRR.RealAssembleFinal.rr_delivered_generic_final
#check @AspisRR.RealAssembleFinal.guard_law_exists
#print axioms AspisRR.RealAssembleFinal.cmean_eq_mean
#print axioms AspisRR.RealAssembleFinal.realizesLazyFor_sub
#print axioms AspisRR.RealAssembleFinal.guard_law_exists
#print axioms AspisRR.RealAssembleFinal.rr_delivered_generic_final
#print axioms AspisRR.RealAssembleFinal.rr_delivered_generic_final_carrier
end
