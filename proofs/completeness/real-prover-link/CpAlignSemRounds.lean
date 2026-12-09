import PlatformWord
import CpAlignSemMask
import CpAlignSemInterp

/-!
# CpAlign Stage 15b: Semantic Sumcheck Oracle & Rounds (`CpAlignSemRounds`)

Pure model-to-model alignment for **Stage 15b** (Rows `15..24`):
1. `semChalOfPre`: maps G32's first 14 semantic challenges to PVSim's `SemanticChallenges22`.
2. `rustSem_oracle_eq_oracle23`: G32's `RustSem.oracle` equals PVSim's `oracle23` (parametric in
   `hterm`, discharged in `CpAlignStage24` via `CpVerifTerminal`).
3. `rustSem_round_eq_interpolate23`: coefficient-for-coefficient equality of all 10 semantic
   sumcheck round polynomials (Rows `15..24`), combining `rustSem_oracle_eq_oracle23` with
   `CpAlignSemInterp.{sampleSum_eq_cube, interp_eq_interpolate23}`.
-/

set_option autoImplicit false

noncomputable section
namespace CpAlign

open scoped BigOperators
open Polynomial
open AspisV8R15.ExactTowerBase
open AspisRefine AspisRefine.NonVacuityW12 AspisRefine.IdentifyW6
open PVSim PVSim.Prelude PVSim.Semantic PVSim.Causal
open PTOP.R2L PTOP.R2L.Glue PTOP.R2L.Repair PTOP.Quick
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ProtocolRecords
open PTOP.TraceModelP PTOP.TracePhysP PTOP.ComposeArithmetic23P
open PTOP.Satisfier PTOP.Satisfier.Native
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick V1Close

attribute [local instance high] FieldInstance54.m31PrimeFact
  FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal pvG Native.domain
  NonVacuityW12.honestTrace honestReg extraCoefficients

/-- Semantic challenges record built from `pre : Fin 14 → QM31Exact`. -/
def semChalOfPre (pre : Fin 14 → QM31Exact) : PTOP.ComposeArithmetic22P.SemanticChallenges22 MF where
  lambda := qm31Equiv.symm (pre 0)
  chi := qm31Equiv.symm (pre 1)
  theta := qm31Equiv.symm (pre 2)
  zc := fun i => qm31Equiv.symm (pre ⟨3 + i.val, by omega⟩)
  mu := qm31Equiv.symm (pre 13)

/-- **Stage 15b (Semantic Sumcheck Oracle)**:
G32's `r.oracle` equals PVSim's `oracle23` on every point `pt : Fin 10 → QM31Exact`! -/
theorem rustSem_oracle_eq_oracle23
    (c : CompiledPayment) (r : RustSem)
    (hm : r.maskFn = honestMaskFn)
    (hc : r.claimsFn = PointClaimsW7.claimsRust r)
    (C_pv : Columns MF 10)
    (hcols : ∀ (l : Fin 29) (b : Fin 1024),
      qm31Equiv.symm (r.cols l b) = C_pv l (PTOP.TracePhysP.physEquiv b))
    (sem21 : PVSim.Causal.Semantic21)
    (hsem_chal : PTOP.ComposeArithmetic22P.semanticChallenges22 MRep sem21 = semChalOfPre (fun i => r.chQ ⟨i.val, by omega⟩))
    (heta : MRep (sem21.later.getD 12 PVSim.Semantic.zero) = qm31Equiv.symm (r.chQ 14))
    (hterm : ∀ (claims : Fin 3 → Fin 29 → QM31Exact) (pt : Fin 10 → QM31Exact),
      qm31Equiv.symm (r.termFn claims pt) =
        CompileB.sourceTerminal c.payment c.compiled
          (fun p l => qm31Equiv.symm (claims p (uLane l)))
          (List.ofFn (fun i => qm31Equiv.symm (pt i)))
          (semChalOfPre (fun i => r.chQ ⟨i.val, by omega⟩)))
    (pt : Fin 10 → QM31Exact) :
    qm31Equiv.symm (r.oracle pt) =
      oracle23 pvG MRep (CompileB.sourceTerminal c.payment c.compiled) (C_pv, sem21)
        (List.ofFn (fun i => qm31Equiv.symm (pt i))) := by
  unfold RustSem.oracle oracle23 PTOP.EarlyRows.oracle
  dsimp only
  rw [map_add, map_add, map_mul, hm, hc, hsem_chal, heta]
  refine congrArg₂ HAdd.hAdd (congrArg₂ HAdd.hAdd ?_ (congrArg (qm31Equiv.symm (r.chQ 14) * ·) ?_)) ?_
  · change qm31Equiv.symm
      (honestMaskFn (fun c => PointClaimsW7.claimsRust r pt 0 ⟨c.val, by omega⟩)
        (fun c => PointClaimsW7.claimsRust r pt 0 ⟨16 + c.val, by omega⟩)
        (PointClaimsW7.claimsRust r pt 0 27) pt) = _
    rw [honestMaskFn_eq_pvG_w (fun l => PointClaimsW7.claimsRust r pt 0 l) pt]
    unfold PTOP.EarlyRows.mask
    apply Finset.sum_congr rfl
    intro l _
    exact congrArg (pvG.w l (List.ofFn (fun i => qm31Equiv.symm (pt i))) * ·)
      (mleRust_eq_mle pt (r.cols l) (C_pv l) (hcols l))
  · rw [hterm]
    exact congrArg (fun f => CompileB.sourceTerminal c.payment c.compiled f
      (List.ofFn (fun i => qm31Equiv.symm (pt i)))
      (semChalOfPre (fun i => r.chQ ⟨i.val, by omega⟩)))
      (funext fun p => funext fun l => by
        have hcl := claimsRust_eq_row25 r C_pv hcols pt p (uLane l)
        unfold PTOP.EarlyRows.row25 at hcl
        exact hcl)
  · rw [show (10 - 2 : Nat) = 8 from rfl, show (10 - 1 : Nat) = 9 from rfl]
    change qm31Equiv.symm (LibraW6.extraRust (LibraW6.dcOf (r.cols 28)) (pt 8) (pt 9)) = _
    rw [extraRust_eq_extraL (r.cols 28) (C_pv 28) (hcols 28)]
    have h8 : qm31Equiv.symm (pt 8) = (List.ofFn (fun i : Fin 10 => qm31Equiv.symm (pt i))).getD 8 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos (by decide)]; rfl
    have h9 : qm31Equiv.symm (pt 9) = (List.ofFn (fun i : Fin 10 => qm31Equiv.symm (pt i))).getD 9 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos (by decide)]; rfl
    rw [← h8, ← h9]

attribute [local irreducible] oracle23

/-- **Stage 15b (Round Polynomial Equality, Rows `15..24`)**:
Every coefficient `k : Fin 28` of G32's semantic sumcheck round polynomial `r.round j` equals
PVSim's `interpolate23` applied to `cube (9 - j)` over `oracle23`! -/
theorem rustSem_round_eq_interpolate23
    (c : CompiledPayment) (r : RustSem)
    (hm : r.maskFn = honestMaskFn)
    (hc : r.claimsFn = PointClaimsW7.claimsRust r)
    (C_pv : Columns MF 10)
    (hcols : ∀ (l : Fin 29) (b : Fin 1024),
      qm31Equiv.symm (r.cols l b) = C_pv l (PTOP.TracePhysP.physEquiv b))
    (sem21 : PVSim.Causal.Semantic21)
    (hsem_chal : PTOP.ComposeArithmetic22P.semanticChallenges22 MRep sem21 = semChalOfPre (fun i => r.chQ ⟨i.val, by omega⟩))
    (heta : MRep (sem21.later.getD 12 PVSim.Semantic.zero) = qm31Equiv.symm (r.chQ 14))
    (hterm : ∀ (claims : Fin 3 → Fin 29 → QM31Exact) (pt : Fin 10 → QM31Exact),
      qm31Equiv.symm (r.termFn claims pt) =
        CompileB.sourceTerminal c.payment c.compiled
          (fun p l => qm31Equiv.symm (claims p (uLane l)))
          (List.ofFn (fun i => qm31Equiv.symm (pt i)))
          (semChalOfPre (fun i => r.chQ ⟨i.val, by omega⟩)))
    (j : Fin 10) (k : Fin 28) :
    qm31Equiv.symm ((r.round j).coeff k.val) =
      MRep (interpolate23 pvG MRep
        (fun s : Fin 28 => MRep.symm (cube (9 - j.val) (fun suf =>
          oracle23 pvG MRep (CompileB.sourceTerminal c.payment c.compiled) (C_pv, sem21)
            ((List.ofFn (fun i : Fin j.val => qm31Equiv.symm (r.alpha ⟨i.val, by omega⟩))) ++
              pvG.nodes s :: suf)))) k) := by
  have hn : Function.Injective (RustSumcheckW6.node (K := QM31Exact)) := by
    intro a b hab
    apply Fin.ext
    have hre : (a.val : ZMod AspisCircleGroupOrder.P) = (b.val : ZMod AspisCircleGroupOrder.P) := by
      have h1 := congrArg (fun z : QM31Exact => z.re.re) hab
      simpa [RustSumcheckW6.node] using h1
    have hv := congrArg ZMod.val hre
    simp only [ZMod.val_natCast,
      Nat.mod_eq_of_lt (show a.val < AspisCircleGroupOrder.P by have := a.isLt; unfold AspisCircleGroupOrder.P; omega),
      Nat.mod_eq_of_lt (show b.val < AspisCircleGroupOrder.P by have := b.isLt; unfold AspisCircleGroupOrder.P; omega)] at hv
    exact hv
  refine round_eq_interpolate23_of_poly (r.round j) r.oracle
    (oracle23 pvG MRep (CompileB.sourceTerminal c.payment c.compiled) (C_pv, sem21))
    (rustSem_oracle_eq_oracle23 c r hm hc C_pv hcols sem21 hsem_chal heta hterm)
    r.alpha j ?_ ?_ k
  · unfold RustSem.round
    exact @RustSumcheckW6.interp_natDegree QM31Exact _ _
  · intro s
    unfold RustSem.round
    exact @RustSumcheckW6.interp_eval QM31Exact _ hn _ s

end CpAlign
end
