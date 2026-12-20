import Forward
import Coupling
import Fresh
noncomputable section
namespace V2.Redirect
open V2.Campaign V2.SimSound V2.Cost2 V2.Sound.Geom
open PMF V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Honest V2.ZK.Campaign.Seeded.Online
open V2.ZK.Campaign.Seeded.Online.Wire V2.ZK.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
local notation "E" => v2EquivF_comp

open V2.Refine V2.Refine.Fwd8 V2.Refine.OnlineProof V2.Sound.GeomDec
open AspisV2.aspis_r1_cost_probe f5w24_one_tx
open V2.Cost2.Referee
open Aeneas Aeneas.Std AspisV2
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule

/-- A finite derivation from the public input or a Merkle key. Each
    transcript successor cites a recorded parent with the right digest. -/
inductive Linked (z : Exchange.Trace) (pub : Bytes) : Bytes → Prop where
  | initial (root : Bytes) (len : root.length = 32) :
      Linked z pub (header ++ pub ++ root)
  | merkle {x} (h : Exchange.leaf x ∨ ∃ l r, x = Exchange.branch l r) : Linked z pub x
  | child {x y d} (prev : Linked z pub x) (read : (x,d) ∈ z)
      (short : y.length ≠ header.length + 2037 + 32)
      (parent : Exchange.digest y (if y.length = 66 then 34 else 0) = d) : Linked z pub y

variable {I V : Type} {n Q k : ℕ} (family : I → PublicPayment) (client : Client I V n Q)
local notation "T" => Q + 1124*n

theorem unprogrammed {r : SimExec I} (inv : SimTraceInv family n Q r)
    (avoid : ¬ TxDigestHit r.toSimState) {p : Payment.Public} {env : Envelope}
    (fr : ∀ i ∈ r.qs, publicBytes p env ≠ publicBytes (family i).data (family i).envelope)
    {x : Bytes} (chain : Linked r.tr_ask (publicBytes p env) x) :
    r.P_tx x = none := by
  induction chain with
  | initial root len =>
    by_contra ne
    obtain ⟨_, _, _, h, _⟩ := inv.txOnly _ (Option.isSome_iff_ne_none.mpr ne)
    have size : (header ++ publicBytes p env ++ root).length = header.length + 2037 + 32 := by
      rw [List.length_append, List.length_append, (sizes p env).2, len]
    rcases h with ⟨i,hi,_,hs⟩ | ⟨h66,_⟩ | ⟨_,hne,_⟩
    · rw [slice_header_publicBytes] at hs
      exact fr i hi hs
    · omega
    · exact hne size
  | merkle h =>
    by_contra ne
    obtain ⟨nl, nb, _⟩ := inv.txOnly _ (Option.isSome_iff_ne_none.mpr ne)
    exact h.elim nl (by rintro ⟨l,r,e⟩; exact nb l r e)
  | @child x y d _ read short parent ih =>
    have mem := traceEmbed_merkle_mem inv.embed ih read
    by_contra ne
    obtain ⟨_,_,_,h,_⟩ := inv.txOnly _ (Option.isSome_iff_ne_none.mpr ne)
    apply avoid
    refine ⟨(x,d), mem, ?_⟩
    change d ∈ r.txParents
    rw [← parent]
    rcases h with ⟨_,_,size,_⟩ | ⟨size,hd⟩ | ⟨size,_,hd⟩
    · exact (short size).elim
    · rwa [ite_eq_left size]
    · rwa [ite_eq_right size]

def linkedCall (z : Exchange.Trace) (c : Call) :=
  ∀ ps, LogsWith (completion z) (Explicit.verify_unobserved_with_slices c.pub c.slices c.proof c.digest)
      ps (.ok (.Ok ())) → ∀ x ∈ ps.map keyBytes, Linked z (publicBytes c.pay c.env) x

def selected (v : V2.Campaign.View I) (c : Call) :=
  returned v.1 c ∧ linkedCall v.1 c ∧
  ∀ i ∈ v.2, publicBytes c.pay c.env ≠ publicBytes (family i).data (family i).envelope

theorem transferCall (res : ExactReservations) (sw : Tape n Q)
    (avoid : ¬ TxDigestHit (sim family client sw).toSimState)
    {u : User} (clean : covered u T (sim family client sw).tr_pure_final)
    (c : Call) (hc : selected family (seen family client sw) c) :
    ∃ a, sameInput c a ∧ accepts T (sim family client sw).tr_pure_final a := by
  let r := sim family client sw
  have inv : SimTraceInv family n Q r := execSim_invariants E family client sw.1 sw.2
  obtain ⟨⟨val, inputs, stmt, ret⟩, links, fr⟩ := hc
  obtain ⟨ps, run, sub⟩ := recorded_acceptance ret
  let H := completion r.tr_ask
  have pure : TraceContains r.tr_pure_final (value ∘ H) (ps.map keyBytes) := by
    intro x hx
    have free := unprogrammed family inv avoid fr (links ps run x hx)
    have mid := traceEmbed_merkle_mem inv.embed free (sub x hx)
    rw [← inv.final_drop] at mid
    exact List.mem_of_mem_drop mid
  obtain ⟨g, ⟨v⟩, hg⟩ := clean
  have lift : ∃ l, Nonempty (Lift v2EquivFDec u T r.tr_pure_final l) ∧ Clean (fun _ _ _ => False) l := by
    rw [← (show E = v2EquivFDec from Equiv.ext v2EquivF_comp_eq_v2EquivFDec)]
    exact ⟨g, ⟨v⟩, RO.unmarked hg⟩
  obtain ⟨l, ⟨vl⟩, ol⟩ := lift
  rw [← param_explicit H, Fwd8Param.V2.Refine.Explicit.exact_verify_unobserved_with_slices] at run
  have exec := (Fwd8Param.V2.Refine.Fwd8.executes_iff_logsWith H (param_sha H)).mpr run
  obtain ⟨accept,_,eq⟩ := (Fwd8Param.V2.Refine.verifier_execution H H (param_sha H)
    c.pub c.slices c.proof c.digest (ps.map keyBytes) _).mp ⟨ps,exec,rfl⟩
  rw [← eq] at pure
  obtain ⟨_,vals,_,_,_,src,_,lt,rec,st,_,_,_,succ,leaves,_,_,_,acc⟩ :=
    Fwd8Param.V2.Refine.Fwd8.emitted_accepts_v8_library4 H (param_sha H)
      c.pay c.env inputs stmt res vl ol pure accept
  refine ⟨⟨c.pay,c.env,bytes c.proof.val,vals.claims,vals.lines,st⟩,
    ⟨rfl,rfl,rfl,(Fwd8Param.V2.Refine.OnlineProof.source_geometry H src).2⟩, ?_⟩
  rw [accepts_dec]
  exact ⟨val,lt,rec,succ,leaves,acc⟩

def explainedCalls (k : ℕ) (v : V2.Campaign.View I) :=
  ∃ sw ∈ (simWorldLaw E n Q).support, seen family client sw = v ∧ batchOK family client k sw ∧
    ∀ j ≤ k, ∀ cs : Fin j → Call, (∀ i, selected family v (cs i)) →
      ∃ b : Fin j → Offer, (∀ i, sameInput (cs i) (b i)) ∧
        recovered T (sim family client sw).tr_pure_final b

theorem interleaved (res : ExactReservations) (k : ℕ) (w : HonestData family)
    (active : I → ActiveFn) (honest : RealWitnesses E family w active) :
    mass (realView family client w) (fun v => ¬ explainedCalls family client k v) ≤
      min 1 (overhead n Q) := by
  refine le_min (yes_le_one _) ?_
  refine (coupled family client w active honest _).trans ?_
  apply add_le_of_nonpos_left
  apply le_of_eq
  have zero : ∀ {A : Type} (law : PMF A) (P : A → Prop),
      (∀ x ∈ law.support, ¬ P x) → mass law P = 0 := by
    intro A law P h
    unfold V2.Campaign.mass yes
    rw [PMF.map_apply]
    rw [← ENNReal.toReal_zero, ← tsum_zero (α := ENNReal) (β := A)]
    apply congrArg ENNReal.toReal
    apply tsum_congr
    intro x
    by_cases hx : law x = 0
    · simp [hx]
    · simp [h x hx]
  apply zero
  rintro sw hs ⟨no, avoid, complete⟩
  apply no
  refine ⟨sw, hs, rfl, allBatches family client k sw avoid complete, ?_⟩
  intro j _ cs selectedCalls
  have clean : covered (simUser E family client sw.1) T (sim family client sw).tr_pure_final := by
    have eq : (sim family client sw).tr_pure_final =
        byteRun (simUser E family client sw.1) T [] sw.2 :=
      execSim_tr_pure_eq_byteRun E family client sw.1 sw.2
    rw [eq]
    exact Classical.byContradiction complete
  choose b same acc using fun i =>
    transferCall family client res sw avoid clean (cs i) (selectedCalls i)
  exact ⟨b, same, recoverBatch clean b acc⟩

#print axioms unprogrammed
#print axioms transferCall
#print axioms interleaved
end V2.Redirect
