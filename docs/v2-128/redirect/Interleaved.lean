import Forward
import Coupling
import Fresh
import model.Bridge.Simulation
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

/-- A finite derivation from the PIN-3 public input or a Merkle key. Each
    transcript successor cites a recorded parent with the right digest. -/
inductive Linked (z : Exchange.Trace) (pub : Bytes) : Bytes → Prop where
  | initial (root : Bytes) (len : root.length = 32) :
      Linked z pub (Pin3Wire.pin3Header ++ pub ++ root)
  | merkle {x} (h : Exchange.leaf x ∨ ∃ l r, x = Exchange.branch l r) : Linked z pub x
  | child {x y d} (prev : Linked z pub x) (read : (x,d) ∈ z)
      (short : y.length ≠ Pin3Wire.pin3Header.length + 2037 + 32)
      (short2 : y.length ≠ header.length + 2037 + 32)
      (parent : Exchange.digest y (if y.length = 66 then 34 else 0) = d) : Linked z pub y

variable {I V : Type} {n Q k : ℕ} (family : I → PublicPayment) (client : Client I V n Q)
local notation "T" => Q + 1124*n

private theorem combineStore_empty_start_pin3 :
    combineStore (traceStore []) start = start := by
  funext k
  unfold combineStore traceStore start
  simp [List.lookup]

theorem coupled_pin3 (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (active : I → ActiveFn) (honest : RealWitnesses E family w active) (P : View I → Prop) :
    mass (realView family client w) P ≤
      mass (simWorldLaw E n Q) (fun sw => P (seen family client sw) ∧
        (¬ TxDigestHit (sim family client sw).toSimState ∧ ¬ Pin3.missing family client sw)) +
      overhead n Q := by
  have priv := Close.map (campaignPrivacy E family w active (record client [] []) Q 0 0
    (by omega) honest) projectView
  have disj : DisjointDom (traceStore []) start := fun _ h => by
    unfold traceStore at h; simp [List.lookup] at h
  have tx0 : TxOnly family start [] [] := fun _ h => by unfold start at h; simp at h
  have cp := Close_interact_coupled E family client [] start [] [] [] disj tx0
  rw [combineStore_empty_start_pin3] at cp
  let μ := simWorldLaw E n Q
  have eq : coupledInteract E family client [] start [] [] [] =
      μ.map (fun sw => (sim family client sw).toSimState) := by
    rw [coupledInteract_eq_simTape_exec]
    unfold μ simWorldLaw
    rw [PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext ω
    rw [PMF.map_comp]; rfl
  have h1 : mass (realView family client w) P ≤ mass μ (fun sw => P (seen family client sw)) +
      (Joint.campaignBound n Q 0 0 + 1124 * (n : ℝ) * ((Q : ℝ) + 1124 * (n : ℝ)) / (radix : ℝ)) := by
    have h := priv.trans cp (PMF.pure ∘ fun v => decide (P v))
    rw [eq, PMF.map_comp] at h
    rw [add_comm]
    apply sub_le_iff_le_add.mp
    change |mass (realView family client w) P -
      mass (μ.map ((fun st => (st.tr_ask, st.qs)) ∘ fun sw => (sim family client sw).toSimState)) P| ≤ _ at h
    unfold V2.Campaign.mass at h
    rw [PMF.map_comp, PMF.map_comp] at h
    unfold V2.Campaign.mass realView
    rw [PMF.map_comp]
    simpa only [List.length_nil, Nat.cast_zero, zero_add, Function.comp_def, Campaign.seen] using! (abs_sub_le_iff.mp h).1
  have tx := prob_txDigestHit_le E family client
  rw [eq, PMF.map_comp] at tx
  have h2 := splitMass μ (fun sw => P (seen family client sw))
    (fun sw => P (seen family client sw) ∧
      (¬ TxDigestHit (sim family client sw).toSimState ∧ ¬ Pin3.missing family client sw))
    (fun sw => TxDigestHit (sim family client sw).toSimState ∨ Pin3.missing family client sw)
    (fun sw hp => or_iff_not_imp_right.mpr fun hn =>
      ⟨hp, ⟨fun h => hn (.inl h), fun h => hn (.inr h)⟩⟩)
  have h3 := (splitMass μ _ (fun sw => TxDigestHit (sim family client sw).toSimState)
      (Pin3.missing family client) (fun _ h => h)).trans (add_le_add tx (Pin3.missingMass family client))
  unfold overhead
  refine h1.trans ((add_le_add_left (h2.trans (add_le_add_right h3 _)) _).trans_eq ?_)
  unfold μ V2.Campaign.mass
  ring

private theorem swapHeader_merkle {x : Bytes} (h : Exchange.leaf x ∨ ∃ l r, x = Exchange.branch l r) :
    Pin3Wire.swapHeader x = x := by
  rcases h with hleaf | ⟨l, r, rfl⟩
  · unfold Exchange.leaf at hleaf
    rcases hleaf with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      exact Pin3Wire.swapHeader_of_len_ne (by omega) (by omega)
  · apply Pin3Wire.swapHeader_of_len_ne
    · simp [Exchange.branch, octets]
    · simp [Exchange.branch, octets]

theorem unprogrammed {r : SimExec I} (inv : SimTraceInv family n Q r)
    (avoid : ¬ TxDigestHit r.toSimState) {p : Payment.Public} {env : Envelope}
    (fr : ∀ i ∈ r.qs, publicBytes p env ≠ publicBytes (family i).data (family i).envelope)
    {x : Bytes} (chain : Linked (Pin3Wire.mapTrace r.tr_ask) (publicBytes p env) x) :
    r.P_tx (Pin3Wire.swapHeader x) = none := by
  induction chain with
  | initial root len =>
    have hsw : Pin3Wire.swapHeader (Pin3Wire.pin3Header ++ publicBytes p env ++ root) =
        header ++ publicBytes p env ++ root :=
      Pin3Wire.swapHeader_pin3Initial (publicBytes p env) root (sizes p env).2 len
    rw [hsw]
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
    rw [swapHeader_merkle h]
    by_contra ne
    obtain ⟨nl, nb, _⟩ := inv.txOnly _ (Option.isSome_iff_ne_none.mpr ne)
    exact h.elim nl (by rintro ⟨l,r,e⟩; exact nb l r e)
  | @child x y d _ read short short2 parent ih =>
    have hfixy : Pin3Wire.swapHeader y = y :=
      Pin3Wire.swapHeader_of_len_ne (by rw [Pin3Wire.pin3Header_length] at short; omega)
        (by rw [Pin3Wire.header_length] at short2; omega)
    rw [hfixy]
    have read' : (Pin3Wire.swapHeader x, d) ∈ r.tr_ask := by
      have h1 := List.mem_map_of_mem (f := fun p : Bytes × Digest => (Pin3Wire.swapHeader p.1, p.2)) read
      change (Pin3Wire.swapHeader x, d) ∈ Pin3Wire.mapTrace (Pin3Wire.mapTrace r.tr_ask) at h1
      rwa [Pin3Wire.mapTrace_involutive] at h1
    have mem := traceEmbed_merkle_mem inv.embed ih read'
    by_contra ne
    obtain ⟨_,_,_,h,_⟩ := inv.txOnly _ (Option.isSome_iff_ne_none.mpr ne)
    apply avoid
    refine ⟨(Pin3Wire.swapHeader x, d), mem, ?_⟩
    change d ∈ r.txParents
    rw [← parent]
    rcases h with ⟨_,_,size,_⟩ | ⟨size,hd⟩ | ⟨size,_,hd⟩
    · exact (short2 size).elim
    · rwa [ite_eq_left size]
    · rwa [ite_eq_right size]

def linkedCall (z : Exchange.Trace) (c : Call) :=
  ∀ ps, LogsWith (completion z) (Explicit.verify_unobserved_with_slices c.pub c.slices c.proof c.digest)
      ps (.ok (.Ok ())) → ∀ x ∈ ps.map keyBytes, Linked z (publicBytes c.pay c.env) x

def selected (v : V2.Campaign.View I) (c : Call) :=
  returned (Pin3Wire.mapTrace v.1) c ∧ linkedCall (Pin3Wire.mapTrace v.1) c ∧
  ∀ i ∈ v.2, publicBytes c.pay c.env ≠ publicBytes (family i).data (family i).envelope

theorem transferCall (res : ExactReservations) (sw : Tape n Q)
    (avoid : ¬ TxDigestHit (sim family client sw).toSimState)
    {u : User} (clean : Pin3.covered u T (sim family client sw).tr_pure_final)
    (c : Call) (hc : selected family (seen family client sw) c) :
    ∃ a, sameInput c a ∧ Pin3.accepts T (sim family client sw).tr_pure_final a := by
  let r := sim family client sw
  have inv : SimTraceInv family n Q r := execSim_invariants E family client sw.1 sw.2
  obtain ⟨⟨val, inputs, stmt, ret⟩, links, fr⟩ := hc
  obtain ⟨ps, run, sub⟩ := recorded_acceptance ret
  let H := completion (Pin3Wire.mapTrace r.tr_ask)
  have pure : TraceContains (Pin3Wire.mapTrace r.tr_pure_final) (value ∘ H) (ps.map keyBytes) := by
    intro x hx
    have free := unprogrammed family inv avoid fr (links ps run x hx)
    have hmem_ask : (Pin3Wire.swapHeader x, value (H x)) ∈ r.tr_ask := by
      have h1 := List.mem_map_of_mem (f := fun p : Bytes × Digest => (Pin3Wire.swapHeader p.1, p.2)) (sub x hx)
      change (Pin3Wire.swapHeader x, value (H x)) ∈ Pin3Wire.mapTrace (Pin3Wire.mapTrace r.tr_ask) at h1
      rwa [Pin3Wire.mapTrace_involutive] at h1
    have mid := traceEmbed_merkle_mem inv.embed free hmem_ask
    rw [← inv.final_drop] at mid
    have hmem_pf := List.mem_of_mem_drop mid
    have h2 := List.mem_map_of_mem (f := fun p : Bytes × Digest => (Pin3Wire.swapHeader p.1, p.2)) hmem_pf
    rwa [Pin3Wire.swapHeader_involutive] at h2
  obtain ⟨g, ⟨v⟩, hg⟩ := clean
  have lift : ∃ l, Nonempty (Lift v2EquivFDec u T (Pin3Wire.mapTrace (Pin3Wire.mapTrace r.tr_pure_final)) l) ∧
      Clean (fun _ _ _ => False) l := by
    rw [Pin3Wire.mapTrace_involutive, ← (show E = v2EquivFDec from Equiv.ext v2EquivF_comp_eq_v2EquivFDec)]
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
  have hsent := nonEmptySentinels_of_source stmt src
  refine ⟨⟨c.pay,c.env,Pin3Wire.swapMagic (bytes c.proof.val),vals.claims,vals.lines,st⟩,
    ⟨rfl,rfl,rfl,hints_swapMagic_fwd (Fwd8Param.V2.Refine.OnlineProof.source_geometry H src).2⟩, ?_⟩
  refine ⟨?_, hsent.1, hsent.2⟩
  rw [pin3_acceptedAt_dec]
  change Pin3.acceptedAt v2EquivFDec v2Geometry v2PackingDec v2ScaledLayout
    c.pay c.env (Pin3Wire.swapMagic (bytes c.proof.val)) vals.claims vals.lines st T r.tr_pure_final
  rw [← Pin3Wire.mapTrace_involutive r.tr_pure_final]
  exact ⟨val,lt,rec,succ,leaves,acc⟩

def explainedCalls (k : ℕ) (v : V2.Campaign.View I) :=
  ∃ sw ∈ (simWorldLaw E n Q).support, seen family client sw = v ∧ Pin3.batchOK family client k sw ∧
    ∀ j ≤ k, ∀ cs : Fin j → Call, (∀ i, selected family v (cs i)) →
      ∃ b : Fin j → Offer, (∀ i, sameInput (cs i) (b i)) ∧
        Pin3.recovered T (sim family client sw).tr_pure_final b

theorem interleaved (res : ExactReservations) (k : ℕ) (w : HonestData family)
    (active : I → ActiveFn) (honest : RealWitnesses E family w active) :
    mass (realView family client w) (fun v => ¬ explainedCalls family client k v) ≤
      min 1 (overhead n Q) := by
  refine le_min (yes_le_one _) ?_
  refine (coupled_pin3 family client w active honest _).trans ?_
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
  refine ⟨sw, hs, rfl, Pin3.allBatches family client k sw avoid complete, ?_⟩
  intro j _ cs selectedCalls
  have clean : Pin3.covered (simUser E family client sw.1) T (sim family client sw).tr_pure_final := by
    have eq : (sim family client sw).tr_pure_final =
        byteRun (simUser E family client sw.1) T [] sw.2 :=
      execSim_tr_pure_eq_byteRun E family client sw.1 sw.2
    rw [eq]
    exact Classical.byContradiction complete
  choose b same acc using fun i =>
    transferCall family client res sw avoid clean (cs i) (selectedCalls i)
  exact ⟨b, same, Pin3.recoverBatch clean b acc⟩

#print axioms unprogrammed
#print axioms transferCall
#print axioms interleaved
end V2.Redirect
