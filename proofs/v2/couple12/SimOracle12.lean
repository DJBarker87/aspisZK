import B12P16SimTape
import B12P16SimSound
import B12Simulation

/-!
# COUPLE12: the simulator coupling over the balanced simulator `Wire.interact12`

`Close_interact12_coupled` is `V2.SimSound3.Close_interact_coupled` with the simulator core law
`simCoreLaw` (retry on `StrictRank.check`) replaced by `simCoreLaw12` (retry on
`StrictRank.check12`, the guard of `Online.generate12`), so that the left interpreter is
`Wire.interact12` (which calls `Online.simulate12`).  The declarations below are generated
verbatim from the pinned sources by `gen_simoracle12.py` with one fixed renaming; the proof bodies
use the core law only as an opaque `PMF SimCore` that is bound over.
-/

noncomputable section
namespace V2.SimSound3
open PMF V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local notation "node" => V2.ZK3.Honest.Trial.Domain.node
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
local instance : NeZero N := ⟨by decide⟩
local instance : NeZero (2 * N - 1) := ⟨by decide⟩

attribute [local irreducible] Wire.nodes stops replies Wire.contents
  V2.ZK3.Campaign.Seeded.Online.root txParentsOf decode

/-! ### Core law of the balanced simulator -/

def simCoreLaw12 (e : Fin orderF ≃ F) : PMF SimCore :=
  ZK3.retry (uniformOfFintype Trial.Pool) (V2.ZK3.StrictRank.check12 e node)
    (simulated (publicData (Trial.model e node))
      (fun rs z b v => PMF.pure (.inl (rs, z, b, v)))
      (fun _ isScan => PMF.pure (.inr isScan))) 8 []

theorem generate12_eq_map_simCore12 (e : Fin orderF ≃ F) (render : Renderer) (u : Schedule.Rest) :
    generate12 e render u = (simCoreLaw12 e).map (evalSimCore render u) := by
  unfold generate12 simCoreLaw12
  rw [retry_map_pure]
  rfl

theorem simulate12_eq_bind_simCore12 (e : Fin orderF ≃ F) (render : Renderer) :
    V2.ZK3.Campaign.Seeded.Online.simulate12 e render = (simCoreLaw12 e).bind fun core =>
      (uniformOfFintype Schedule.Rest).map fun u => evalSimCore render u core := by
  unfold V2.ZK3.Campaign.Seeded.Online.simulate12
  rw [show generate12 e render = fun u => (simCoreLaw12 e).map (evalSimCore render u) from
    funext (generate12_eq_map_simCore12 e render)]
  change (uniformOfFintype Schedule.Rest).bind
    (fun u => (simCoreLaw12 e).bind fun core => PMF.pure (evalSimCore render u core)) =
    (simCoreLaw12 e).bind
    (fun core => (uniformOfFintype Schedule.Rest).bind fun u => PMF.pure (evalSimCore render u core))
  exact PMF.bind_comm _ _ _

/-! ### Copied declarations (renamed) -/

def coupledInteract12 {I V : Type} (e : Fin orderF ≃ F) (family : I → PublicPayment) :
    {n r : ℕ} → Client I V n r →
    Exchange.Trace → Store → Exchange.Trace → List I → List Digest → PMF (SimState I)
  | _, _, .done _, tr_pure, P_tx, tr_ask, qs, txParents =>
    PMF.pure ⟨tr_ask, qs, tr_pure, P_tx, txParents⟩
  | _, _, .ask b k, tr_pure, P_tx, tr_ask, qs, txParents =>
    match P_tx b with
    | some d => coupledInteract12 e family (k d) tr_pure P_tx ((b, d) :: tr_ask) qs txParents
    | none => (uniformOfFintype Digest).bind fun d_fresh =>
        let y := (tr_pure.lookup b).getD d_fresh
        coupledInteract12 e family (k y) ((b, y) :: tr_pure) P_tx ((b, y) :: tr_ask) qs txParents
  | _, _, .pay i k, tr_pure, P_tx, tr_ask, qs, txParents =>
    (simCoreLaw12 e).bind fun core =>
      (uniformOfFintype Schedule.Rest).bind fun u =>
        match core with
        | .inr isScan =>
          coupledInteract12 e family (k (serialise (failed [] isScan)))
            tr_pure P_tx tr_ask (i :: qs) txParents
        | .inl (rs, z, b, y) =>
          let att := Fin.ofNat 8 rs.length
          match sampleOfZ e z with
          | none =>
            coupledInteract12 e family (k .failedScan)
              tr_pure P_tx tr_ask (i :: qs) txParents
          | some s =>
            let x₀ := tape u z
            let val := decode e (replies (Wire.nodes x₀) att) (statement (family i)) z b y
            evalMerklePMF val att (disclosedVerts s) x₀ tr_pure fun x_fin tr_fin =>
              let o := Outcome.published att s
                (release (publicLog x_fin val e (statement (family i))) att s)
              let P_tx' := publishTx (traceStore tr_fin) P_tx o
              let txParents' := txParentsOf e x_fin att ++ txParents
              coupledInteract12 e family (k (serialise o))
                tr_fin P_tx' tr_ask (i :: qs) txParents'

/-- Main Merkle-in-RO coupling theorem between `Wire.interact12` and `coupledInteract12`. -/
theorem Close_interact12_coupled {I V : Type} (e : Fin orderF ≃ F) (family : I → PublicPayment)
    {n r : ℕ} (t : Client I V n r)
    (tr_pure : Exchange.Trace) (P_tx : Store) (tr_ask : Exchange.Trace)
    (qs : List I) (txParents : List Digest)
    (hdisj : DisjointDom (traceStore tr_pure) P_tx)
    (htx : TxOnly family P_tx qs txParents) :
    Close ((Wire.interact12 e family (record t tr_ask qs)
              (combineStore (traceStore tr_pure) P_tx)).map projectView)
          ((coupledInteract12 e family t tr_pure P_tx tr_ask qs txParents).map
              (fun st => (st.tr_ask, st.qs)))
          (1124 * (n : ℝ) * ((tr_pure.length : ℝ) + (r : ℝ) + 1124 * (n : ℝ)) / (radix : ℝ)) := by
  have hrad : (0 : ℝ) ≤ radix := Nat.cast_nonneg _
  induction t generalizing tr_pure P_tx tr_ask qs txParents with
  | done v =>
    simp only [record, Wire.interact12, coupledInteract12, PMF.map_comp, Nat.cast_zero, mul_zero,
      zero_mul, zero_div]
    have hconst : (v.map (projectView ∘ fun x => (tr_ask, qs, x))) = PMF.pure (tr_ask, qs) :=
      PMF.map_const v (tr_ask, qs)
    have hmp : (PMF.pure (⟨tr_ask, qs, tr_pure, P_tx, txParents⟩ : SimState I)).map
        (fun st => (st.tr_ask, st.qs)) = PMF.pure (tr_ask, qs) := by
      simp [PMF.map, PMF.pure_bind]
    rw [hconst, hmp]
    exact Close.same _
  | ask b k ih =>
    simp only [record, Wire.interact12, coupledInteract12]
    cases hp : P_tx b with
    | some d =>
      have htr_none : traceStore tr_pure b = none := by
        by_contra hne
        have h1 := hdisj b (Option.isSome_iff_ne_none.mpr hne)
        rw [hp] at h1; cases h1
      have hcomb : combineStore (traceStore tr_pure) P_tx b = some d := by
        unfold combineStore; simp [htr_none, hp]
      have hupd : Function.update (combineStore (traceStore tr_pure) P_tx) b (some d) =
          combineStore (traceStore tr_pure) P_tx := by
        funext k'
        by_cases hk : k' = b
        · subst hk; rw [Function.update_self, hcomb]
        · exact Function.update_of_ne hk _ _
      simp only [hcomb, Option.getD_some, hupd, PMF.bind_const]
      apply (ih d tr_pure P_tx ((b, d) :: tr_ask) qs txParents hdisj htx).mono
      apply div_le_div_of_nonneg_right _ hrad
      push_cast; nlinarith
    | none =>
      have hcomb : combineStore (traceStore tr_pure) P_tx b = tr_pure.lookup b := by
        unfold combineStore traceStore
        cases h : tr_pure.lookup b with
        | none => simp [hp]
        | some _ => simp
      rw [PMF.map_bind, PMF.map_bind]
      apply Close.bind_right (uniformOfFintype Digest) _ _ _ (by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        have hl0 : (0 : ℝ) ≤ tr_pure.length := Nat.cast_nonneg _
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
        exact div_nonneg (by positivity) hrad)
      intro d_fresh _
      set y := (tr_pure.lookup b).getD d_fresh
      have hcomb_upd : Function.update (combineStore (traceStore tr_pure) P_tx) b (some y) =
          combineStore (traceStore ((b, y) :: tr_pure)) P_tx := by
        funext k'
        by_cases hk : k' = b
        · subst hk
          rw [Function.update_self]
          unfold combineStore
          rw [traceStore_cons_self]
          rfl
        · rw [Function.update_of_ne hk]
          unfold combineStore
          rw [traceStore_cons_ne tr_pure y hk]
      have hdisj' : DisjointDom (traceStore ((b, y) :: tr_pure)) P_tx := by
        intro k' hk'
        by_cases hk : k' = b
        · subst hk; exact hp
        · rw [traceStore_cons_ne tr_pure y hk] at hk'
          exact hdisj k' hk'
      simp only [hcomb]
      rw [hcomb_upd]
      have hrec := ih y ((b, y) :: tr_pure) P_tx ((b, y) :: tr_ask) qs txParents hdisj' htx
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hrec
      exact hrec.mono (le_of_eq (by push_cast; ring))
  | pay i k ih =>
    rename_i n' r'
    simp only [record, Wire.interact12, coupledInteract12]
    rw [simulate12_eq_bind_simCore12, PMF.bind_bind, PMF.map_bind, PMF.map_bind]
    apply Close.bind_right (simCoreLaw12 e) _ _ _ (by
      exact div_nonneg (by positivity) hrad)
    intro core _
    have htx_cons : TxOnly family P_tx (i :: qs) txParents := by
      intro k' hk'
      obtain ⟨h1, h2, h3, h4, h5⟩ := htx k' hk'
      refine ⟨h1, h2, h3, ?_, h5⟩
      rcases h4 with ⟨i', hi', hl, hs⟩ | h | h
      · exact Or.inl ⟨i', List.mem_cons_of_mem _ hi', hl, hs⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    cases core with
    | inr isScan =>
      have hpub : V2.ZK3.Campaign.Seeded.Online.publish (combineStore (traceStore tr_pure) P_tx) (failed [] isScan) =
          combineStore (traceStore tr_pure) P_tx := by
        funext k'
        unfold V2.ZK3.Campaign.Seeded.Online.publish failed released
        cases isScan <;> simp only [Option.isSome] <;>
          cases combineStore (traceStore tr_pure) P_tx k' <;> simp
      simp only [evalSimCore, PMF.bind_map, Function.comp_apply, hpub, PMF.bind_const, PMF.map_bind]
      apply (ih (serialise (failed [] isScan)) tr_pure P_tx tr_ask (i :: qs) txParents hdisj htx_cons).mono
      apply div_le_div_of_nonneg_right _ hrad
      push_cast; nlinarith
    | inl tuple =>
      rcases tuple with ⟨rs, z, b, y⟩
      set att := Fin.ofNat 8 rs.length
      simp only [evalSimCore, PMF.bind_map, Function.comp_apply, renderPayment, assemble, PMF.map_bind]
      cases hs : sampleOfZ e z with
      | none =>
        have hlhs : ∀ u : Schedule.Rest,
            conclude (publicLog (tape u z)
              (decode e (replies (Wire.nodes (tape u z)) att) (statement (family i)) z b y)
              e (statement (family i))) att = .failedScan := by
          intro u
          rw [conclude_publicLog_eq e (statement (family i)) u z _ att (tape u z) (fun _ => rfl), hs]
        have hpub : V2.ZK3.Campaign.Seeded.Online.publish (combineStore (traceStore tr_pure) P_tx) .failedScan =
            combineStore (traceStore tr_pure) P_tx := by
          funext k'; unfold V2.ZK3.Campaign.Seeded.Online.publish released
          cases combineStore (traceStore tr_pure) P_tx k' <;> simp
        have hlhs_bind :
            ((uniformOfFintype Schedule.Rest).bind fun u =>
              let o := conclude (publicLog (tape u z)
                (decode e (replies (Wire.nodes (tape u z)) att) (statement (family i)) z b y)
                e (statement (family i))) att
              (Wire.interact12 e family (record (k (serialise o)) tr_ask (i :: qs))
                (V2.ZK3.Campaign.Seeded.Online.publish (combineStore (traceStore tr_pure) P_tx) o)).map projectView) =
            (Wire.interact12 e family (record (k (serialise .failedScan)) tr_ask (i :: qs))
              (combineStore (traceStore tr_pure) P_tx)).map projectView := by
          trans ((uniformOfFintype Schedule.Rest).bind fun _ =>
            (Wire.interact12 e family (record (k (serialise .failedScan)) tr_ask (i :: qs))
              (combineStore (traceStore tr_pure) P_tx)).map projectView)
          · apply congrArg (PMF.bind _)
            funext u
            dsimp only
            rw [hlhs u, hpub]
          · exact PMF.bind_const _ _
        have hrhs_bind :
            ((uniformOfFintype Schedule.Rest).bind fun _ =>
              (coupledInteract12 e family (k .failedScan) tr_pure P_tx tr_ask (i :: qs) txParents).map
                (fun (st : SimState I) => (st.tr_ask, st.qs))) =
            (coupledInteract12 e family (k (serialise .failedScan)) tr_pure P_tx tr_ask (i :: qs) txParents).map
              (fun (st : SimState I) => (st.tr_ask, st.qs)) :=
          PMF.bind_const _ _
        dsimp only [att] at hlhs_bind
        rw [hlhs_bind, hrhs_bind]
        apply (ih (serialise .failedScan) tr_pure P_tx tr_ask (i :: qs) txParents hdisj htx_cons).mono
        apply div_le_div_of_nonneg_right _ hrad
        push_cast; nlinarith
      | some s =>
        set vs := disclosedVerts s
        have hnd := disclosedVerts_nodup s
        have hvle := disclosedVerts_length_le s
        let f_real : Schedule.Rest → PMF (Exchange.Trace × List I) := fun u' =>
          let x := tape u' z
          let val := decode e (replies (Wire.nodes x) att) (statement (family i)) z b y
          let o := Outcome.published att s (release (publicLog x val e (statement (family i))) att s)
          (Wire.interact12 e family (record (k (serialise o)) tr_ask (i :: qs))
            (V2.ZK3.Campaign.Seeded.Online.publish (combineStore (traceStore tr_pure) P_tx) o)).map projectView
        let f_coup : Schedule.Rest → PMF (Exchange.Trace × List I) := fun u' =>
          let x := tape u' z
          let val := decode e (replies (Wire.nodes x) att) (statement (family i)) z b y
          let ds : Words vs.length := fun idx => u'.2 (disclCoord att vs[idx])
          let res := evalMerkleDet val att vs x tr_pure (List.ofFn ds)
          let o := Outcome.published att s
            (release (publicLog res.1 val e (statement (family i))) att s)
          let P_tx' := publishTx (traceStore res.2.1) P_tx o
          let txParents' := txParentsOf e res.1 att ++ txParents
          (coupledInteract12 e family (k (serialise o)) res.2.1 P_tx' tr_ask (i :: qs) txParents').map
            (fun st => (st.tr_ask, st.qs))
        have hlhs_eq :
            ((uniformOfFintype Schedule.Rest).bind fun u =>
              let o := conclude (publicLog (tape u z)
                (decode e (replies (Wire.nodes (tape u z)) att) (statement (family i)) z b y)
                e (statement (family i))) att
              (Wire.interact12 e family (record (k (serialise o)) tr_ask (i :: qs))
                (V2.ZK3.Campaign.Seeded.Online.publish (combineStore (traceStore tr_pure) P_tx) o)).map projectView) =
            (uniformOfFintype Schedule.Rest).bind f_real := by
          apply congrArg (PMF.bind _)
          funext u
          rw [conclude_publicLog_eq e (statement (family i)) u z _ att (tape u z) (fun _ => rfl), hs]
        have hmap_eval : ∀ (val : Fields) (vs' : List (Fin 3 × Vertex)) (x₀ : AllWords)
            (tr₀ : Exchange.Trace) (cont : AllWords → Exchange.Trace → PMF (SimState I)),
            (evalMerklePMF val att vs' x₀ tr₀ cont).map (fun st => (st.tr_ask, st.qs)) =
            evalMerklePMF val att vs' x₀ tr₀
              (fun x_fin tr_fin => (cont x_fin tr_fin).map (fun st => (st.tr_ask, st.qs))) := by
          intro val vs'
          induction vs' with
          | nil => intro _ _ _; rfl
          | cons p rem ih_m =>
            intro x₀ tr₀ cont
            rcases p with ⟨t', v'⟩
            simp only [evalMerklePMF, PMF.map_bind]
            apply congrArg (PMF.bind _)
            funext d_fresh
            exact ih_m _ _ _
        have hrhs_eq :
            ((uniformOfFintype Schedule.Rest).bind fun u =>
              (match some s with
              | none => coupledInteract12 e family (k .failedScan) tr_pure P_tx tr_ask (i :: qs) txParents
              | some s' =>
                let x₀ := tape u z
                let val := decode e (replies (Wire.nodes x₀) att) (statement (family i)) z b y
                evalMerklePMF val att (disclosedVerts s') x₀ tr_pure fun x_fin tr_fin =>
                  let o := Outcome.published att s'
                    (release (publicLog x_fin val e (statement (family i))) att s')
                  let P_tx' := publishTx (traceStore tr_fin) P_tx o
                  let txParents' := txParentsOf e x_fin att ++ txParents
                  coupledInteract12 e family (k (serialise o)) tr_fin P_tx' tr_ask (i :: qs) txParents').map
                  (fun (st : SimState I) => (st.tr_ask, st.qs))) =
            (uniformOfFintype Schedule.Rest).bind f_coup := by
          rw [← uniform_patchRest att hnd f_coup]
          apply congrArg (PMF.bind _)
          funext u
          rw [hmap_eval, evalMerklePMF_eq_det]
          apply congrArg (PMF.bind _)
          funext ds
          set u' := patchRest att vs u ds
          have hrep : replies (Wire.nodes (tape u' z)) att = replies (Wire.nodes (tape u z)) att :=
            replies_patchRest att vs u ds z
          have hds_eq : (fun idx : Fin vs.length => u'.2 (disclCoord att vs[idx])) = ds := by
            funext idx; exact patchRest_at att hnd u ds idx
          have heval_indep :
              evalMerkleDet (decode e (replies (Wire.nodes (tape u z)) att) (statement (family i)) z b y)
                att vs (tape u z) tr_pure (List.ofFn ds) =
              evalMerkleDet (decode e (replies (Wire.nodes (tape u' z)) att) (statement (family i)) z b y)
                att vs (tape u' z) tr_pure (List.ofFn ds) := by
            rw [hrep]
            exact evalMerkleDet_indep_disclosed s _ att (tape u z) (tape u' z) tr_pure _
              (fun k' hk' => (tape_patchRest_eq_outside att vs u ds z hk').symm)
          dsimp only [f_coup]
          rw [hds_eq, ← heval_indep, hrep]
        rw [hlhs_eq, hrhs_eq]
        set B_rec : ℝ := 1124 * (n' : ℝ) * (((tr_pure.length : ℝ) + 1124) + (r' : ℝ) + 1124 * (n' : ℝ)) / (radix : ℝ)
        let badU : Schedule.Rest → Prop :=
          fun u' => ¬ FreshMerkleKeys e (statement (family i)) (tr_pure.map Prod.fst) rs z b y s u'
        have hdist0 : ∀ u' : Schedule.Rest, ¬ badU u' →
            Close (f_real u') (f_coup u') B_rec := by
          intro u' hb
          have hfresh : FreshMerkleKeys e (statement (family i)) (tr_pure.map Prod.fst) rs z b y s u' :=
            not_not.mp hb
          obtain ⟨hx_fin, _, _, _⟩ :=
            evalMerkleDet_fresh_eq e (statement (family i)) rs z b y s u' tr_pure hfresh
          obtain ⟨hcomb_eq, hdisj_fin, htx_fin⟩ :=
            combineStore_publish_eq family e i rs z b y s u' tr_pure P_tx qs txParents hdisj htx hfresh
          dsimp only [f_real, f_coup]
          dsimp only [att, vs] at hx_fin hcomb_eq ⊢
          rw [hx_fin, ← hcomb_eq]
          apply (ih _ _ _ tr_ask (i :: qs) _ hdisj_fin htx_fin).mono
          have hlen_fin :
              ((evalMerkleDet (decode e (replies (Wire.nodes (tape u' z)) att) (statement (family i)) z b y)
                att vs (tape u' z) tr_pure
                (List.ofFn (fun idx : Fin vs.length => u'.2 (disclCoord att vs[idx])))).2.1.length : ℝ) ≤
              (tr_pure.length : ℝ) + 1124 := by
            rw [(evalMerkleDet_length _ _ _ _ _ _).1]
            exact_mod_cast Nat.add_le_add_left hvle tr_pure.length
          apply div_le_div_of_nonneg_right _ hrad
          have hn'0 : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
          nlinarith
        have hB0 : 0 ≤ B_rec := div_nonneg (by positivity) hrad
        have hbad_le : chance (uniformOfFintype Schedule.Rest) badU ≤
            1124 * ((tr_pure.length : ℝ) + 1124) / (radix : ℝ) := by
          have h := chance_not_FreshMerkleKeys_le e (statement (family i)) (tr_pure.map Prod.fst) rs z b y s
          rwa [List.length_map] at h
        apply (Close.mixture_bad_le f_real f_coup badU B_rec _ hB0 hdist0 hbad_le).mono
        dsimp only [B_rec]
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hrad
        push_cast
        have hr'0 : (0 : ℝ) ≤ r' := Nat.cast_nonneg _
        have hn'0 : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
        nlinarith

theorem prob_txDigestHit12_aux {I V : Type} (e : Fin orderF ≃ F) (family : I → PublicPayment)
    {n r : ℕ} (t : Client I V n r)
    (tr_pure : Exchange.Trace) (P_tx : Store) (tr_ask : Exchange.Trace)
    (qs : List I) (txParents : List Digest) (m_done : ℕ)
    (htx_len : txParents.length ≤ 245 * m_done) :
    yes ((coupledInteract12 e family t tr_pure P_tx tr_ask qs txParents).map
          (fun st => decide (NewTxHit tr_pure txParents st))) ≤
      (245 * (m_done : ℝ) * ((r : ℝ) + 1124 * (n : ℝ)) +
       245 * (n : ℝ) * ((tr_pure.length : ℝ) + (r : ℝ) + 1124 * (n : ℝ))) / (radix : ℝ) := by
  have hrad : (0 : ℝ) ≤ radix := Nat.cast_nonneg _
  induction t generalizing tr_pure P_tx tr_ask qs txParents m_done with
  | done v =>
    have hfalse : ¬ NewTxHit tr_pure txParents ⟨tr_ask, qs, tr_pure, P_tx, txParents⟩ := by
      rintro (⟨kv, hkv, hnot, _⟩ | ⟨d, _, hd, hnot⟩)
      · exact hnot (List.mem_map.mpr ⟨kv, hkv, rfl⟩)
      · exact hnot hd
    have hmap : (coupledInteract12 e family (.done v) tr_pure P_tx tr_ask qs txParents).map
        (fun st => decide (NewTxHit tr_pure txParents st)) = PMF.pure false := by
      simp only [coupledInteract12, PMF.map, PMF.pure_bind, Function.comp_apply, hfalse, decide_false]
    rw [hmap]
    simp only [yes, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero]
    exact div_nonneg (by positivity) hrad
  | ask b k ih =>
    rename_i n' r'
    simp only [coupledInteract12]
    cases hp : P_tx b with
    | some d =>
      apply (ih d tr_pure P_tx ((b, d) :: tr_ask) qs txParents m_done htx_len).trans
      apply div_le_div_of_nonneg_right _ hrad
      push_cast; nlinarith
    | none =>
      rw [PMF.map_bind]
      cases hlu : tr_pure.lookup b with
      | some y₀ =>
        have hy_mem : y₀ ∈ tr_pure.map Prod.snd :=
          List.mem_map.mpr ⟨(b, y₀), mem_of_lookup_eq_some hlu, rfl⟩
        simp only [Option.getD_some, PMF.bind_const]
        have himp : ∀ (st : SimState I), NewTxHit tr_pure txParents st →
            NewTxHit ((b, y₀) :: tr_pure) txParents st := by
          intro st h
          rcases h with ⟨kv, hkv, hnot, htx⟩ | ⟨d, hd, htx, hnot⟩
          · left
            refine ⟨kv, hkv, ?_, htx⟩
            intro hm
            simp only [List.map_cons, List.mem_cons] at hm
            rcases hm with rfl | hm'
            · exact hnot hy_mem
            · exact hnot hm'
          · right
            exact ⟨d, by simp [hd], htx, hnot⟩
        refine (yes_pure_decide_le _ _ _ himp).trans ?_
        apply (ih y₀ ((b, y₀) :: tr_pure) P_tx ((b, y₀) :: tr_ask) qs txParents m_done htx_len).trans
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        apply div_le_div_of_nonneg_right _ hrad
        nlinarith
      | none =>
        have hstep0 : ∀ d_fresh : Digest, d_fresh ∉ txParents →
            yes ((coupledInteract12 e family (k d_fresh) ((b, d_fresh) :: tr_pure) P_tx
                  ((b, d_fresh) :: tr_ask) qs txParents).map
                  (fun st => decide (NewTxHit tr_pure txParents st))) ≤
            (245 * (m_done : ℝ) * ((r' : ℝ) + 1124 * (n' : ℝ)) +
             245 * (n' : ℝ) * (((tr_pure.length + 1 : ℕ) : ℝ) + (r' : ℝ) + 1124 * (n' : ℝ))) / (radix : ℝ) := by
          intro d_fresh hd
          have himp : ∀ (st : SimState I), NewTxHit tr_pure txParents st →
              NewTxHit ((b, d_fresh) :: tr_pure) txParents st := by
            intro st h
            rcases h with ⟨kv, hkv, hnot, htx⟩ | ⟨d, hd', htx, hnot⟩
            · by_cases heq : kv.2 = d_fresh
              · right; exact ⟨d_fresh, by simp, heq ▸ htx, hd⟩
              · left; exact ⟨kv, hkv, by simp [heq, hnot], htx⟩
            · right; exact ⟨d, by simp [hd'], htx, hnot⟩
          refine (yes_pure_decide_le _ _ _ himp).trans ?_
          exact ih d_fresh ((b, d_fresh) :: tr_pure) P_tx ((b, d_fresh) :: tr_ask) qs txParents m_done htx_len
        simp only [Option.getD_none]
        refine (yes_bind_uniform_le_chance_add (fun d : Digest => d ∈ txParents) _ _
          (div_nonneg (by positivity) hrad) hstep0).trans ?_
        have hch_tx : chance (uniformOfFintype Digest) (fun d => d ∈ txParents) ≤
            245 * (m_done : ℝ) / (radix : ℝ) := by
          rw [chance_uniform_eq]
          have hcard : (Finset.univ.filter (fun d : Digest => d ∈ txParents)).card ≤ txParents.length :=
            (Finset.card_le_card (fun d hd => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hd ⊢; exact hd)).trans
              (List.toFinset_card_le txParents)
          have hcardR : ((Finset.univ.filter (fun d : Digest => d ∈ txParents)).card : ℝ) ≤ 245 * (m_done : ℝ) := by
            exact_mod_cast hcard.trans htx_len
          rw [Fintype.card_fin]
          exact div_le_div_of_nonneg_right hcardR hrad
        have hsum_step : 245 * (m_done : ℝ) / (radix : ℝ) +
            (245 * (m_done : ℝ) * ((r' : ℝ) + 1124 * (n' : ℝ)) +
             245 * (n' : ℝ) * (((tr_pure.length + 1 : ℕ) : ℝ) + (r' : ℝ) + 1124 * (n' : ℝ))) / (radix : ℝ) ≤
            (245 * (m_done : ℝ) * (((r' + 1 : ℕ) : ℝ) + 1124 * (n' : ℝ)) +
             245 * (n' : ℝ) * ((tr_pure.length : ℝ) + ((r' + 1 : ℕ) : ℝ) + 1124 * (n' : ℝ))) / (radix : ℝ) := by
          rw [← add_div]
          apply div_le_div_of_nonneg_right _ hrad
          push_cast; linarith
        linarith [hch_tx, hsum_step]
  | pay i k ih =>
    rename_i n' r'
    simp only [coupledInteract12, PMF.map_bind]
    apply yes_bind_le (simCoreLaw12 e) _ _ (div_nonneg (by positivity) hrad)
    intro core _
    cases core with
    | inr isScan =>
      simp only [PMF.bind_const]
      apply (ih (serialise (failed [] isScan)) tr_pure P_tx tr_ask (i :: qs) txParents m_done htx_len).trans
      apply div_le_div_of_nonneg_right _ hrad
      push_cast; nlinarith
    | inl tuple =>
      rcases tuple with ⟨rs, z, b, y⟩
      set att := Fin.ofNat 8 rs.length
      cases hs : sampleOfZ e z with
      | none =>
        simp only [hs, PMF.bind_const]
        apply (ih .failedScan tr_pure P_tx tr_ask (i :: qs) txParents m_done htx_len).trans
        apply div_le_div_of_nonneg_right _ hrad
        push_cast; nlinarith
      | some s =>
        have heval_hit : ∀ (val : Fields) (vs : List (Fin 3 × Vertex)) (x_cur : AllWords)
            (tr_cur : Exchange.Trace) (tx_all : List Digest)
            (htx_all : tx_all.length ≤ 245 * (m_done + 1))
            (cont : AllWords → Exchange.Trace → PMF (SimState I))
            (B_cont : ℝ) (hB0 : 0 ≤ B_cont)
            (hcont : ∀ x_fin tr_fin, tr_fin.length = tr_cur.length + vs.length →
              yes ((cont x_fin tr_fin).map (fun st => decide (NewTxHit tr_fin tx_all st))) ≤ B_cont),
            yes ((evalMerklePMF val att vs x_cur tr_cur cont).map
                  (fun st => decide (NewTxHit tr_cur tx_all st))) ≤
              (vs.length : ℝ) * (245 * ((m_done + 1 : ℕ) : ℝ)) / (radix : ℝ) + B_cont := by
          intro val vs
          induction vs with
          | nil =>
            intro x_cur tr_cur tx_all _ cont B_cont _ hcont
            simp only [evalMerklePMF, List.length_nil, Nat.cast_zero, zero_mul, zero_div, zero_add]
            exact hcont x_cur tr_cur (by simp)
          | cons p rem ih_m =>
            intro x_cur tr_cur tx_all htx_all cont B_cont hB0 hcont
            rcases p with ⟨t', v'⟩
            simp only [evalMerklePMF, PMF.map_bind]
            set km := Wire.tree x_cur val (att, t') v'
            cases hlu : tr_cur.lookup km with
            | some d₀ =>
              have hd_mem : d₀ ∈ tr_cur.map Prod.snd :=
                List.mem_map.mpr ⟨(km, d₀), mem_of_lookup_eq_some hlu, rfl⟩
              simp only [Option.getD_some, PMF.bind_const]
              have himp : ∀ (st : SimState I), NewTxHit tr_cur tx_all st →
                  NewTxHit ((km, d₀) :: tr_cur) tx_all st := by
                intro st h
                rcases h with ⟨kv, hkv, hnot, htx⟩ | ⟨d, hd', htx, hnot⟩
                · left; refine ⟨kv, hkv, ?_, htx⟩
                  intro hm; simp only [List.map_cons, List.mem_cons] at hm
                  rcases hm with rfl | hm'
                  · exact hnot hd_mem
                  · exact hnot hm'
                · right; exact ⟨d, by simp [hd'], htx, hnot⟩
              refine (yes_pure_decide_le _ _ _ himp).trans ?_
              have hrec := ih_m
                (Function.update x_cur (V2.ZK3.Campaign.Seeded.Online.slot (.inl ((att, t'), v'))) d₀)
                ((km, d₀) :: tr_cur) tx_all htx_all cont B_cont hB0
                (fun xf tf hlen => hcont xf tf (by simp [List.length_cons] at hlen ⊢; omega))
              refine hrec.trans ?_
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
              have hnn : (0 : ℝ) ≤ 245 * ((m_done + 1 : ℕ) : ℝ) / (radix : ℝ) :=
                div_nonneg (by positivity) hrad
              have hdist_add : ((rem.length : ℝ) + 1) * (245 * ((m_done + 1 : ℕ) : ℝ)) / (radix : ℝ) =
                  (rem.length : ℝ) * (245 * ((m_done + 1 : ℕ) : ℝ)) / (radix : ℝ) +
                  245 * ((m_done + 1 : ℕ) : ℝ) / (radix : ℝ) := by ring
              push_cast at hnn hdist_add ⊢
              linarith [hnn, hdist_add]
            | none =>
              simp only [Option.getD_none]
              have hstep0 : ∀ d_fresh : Digest, d_fresh ∉ tx_all →
                  yes ((evalMerklePMF val att rem
                        (Function.update x_cur (V2.ZK3.Campaign.Seeded.Online.slot (.inl ((att, t'), v'))) d_fresh)
                        ((km, d_fresh) :: tr_cur) cont).map
                        (fun st => decide (NewTxHit tr_cur tx_all st))) ≤
                  ((rem.length : ℝ) * (245 * ((m_done + 1 : ℕ) : ℝ)) / (radix : ℝ) + B_cont) := by
                intro d_fresh hd
                have himp : ∀ (st : SimState I), NewTxHit tr_cur tx_all st →
                    NewTxHit ((km, d_fresh) :: tr_cur) tx_all st := by
                  intro st h
                  rcases h with ⟨kv, hkv, hnot, htx⟩ | ⟨d, hd', htx, hnot⟩
                  · by_cases heq : kv.2 = d_fresh
                    · right; exact ⟨d_fresh, by simp, heq ▸ htx, hd⟩
                    · left; exact ⟨kv, hkv, by simp [heq, hnot], htx⟩
                  · right; exact ⟨d, by simp [hd'], htx, hnot⟩
                refine (yes_pure_decide_le _ _ _ himp).trans ?_
                exact ih_m _ ((km, d_fresh) :: tr_cur) tx_all htx_all cont B_cont hB0
                  (fun xf tf hlen => hcont xf tf (by simp [List.length_cons] at hlen ⊢; omega))
              refine (yes_bind_uniform_le_chance_add (fun d : Digest => d ∈ tx_all) _ _
                (add_nonneg (div_nonneg (by positivity) hrad) hB0) hstep0).trans ?_
              have hch : chance (uniformOfFintype Digest) (fun d => d ∈ tx_all) ≤
                  245 * ((m_done + 1 : ℕ) : ℝ) / (radix : ℝ) := by
                rw [chance_uniform_eq]
                have hcard : (Finset.univ.filter (fun d : Digest => d ∈ tx_all)).card ≤ tx_all.length :=
                  (Finset.card_le_card (fun d hd => by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hd ⊢; exact hd)).trans
                    (List.toFinset_card_le tx_all)
                have hcardR : ((Finset.univ.filter (fun d : Digest => d ∈ tx_all)).card : ℝ) ≤
                    245 * ((m_done + 1 : ℕ) : ℝ) := by exact_mod_cast hcard.trans htx_all
                rw [Fintype.card_fin]
                exact div_le_div_of_nonneg_right hcardR hrad
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
              have hdist_add : ((rem.length : ℝ) + 1) * (245 * ((m_done + 1 : ℕ) : ℝ)) / (radix : ℝ) =
                  245 * ((m_done + 1 : ℕ) : ℝ) / (radix : ℝ) +
                  (rem.length : ℝ) * (245 * ((m_done + 1 : ℕ) : ℝ)) / (radix : ℝ) := by ring
              push_cast at hch hdist_add ⊢
              linarith [hch, hdist_add]
        simp only [hs]
        set B_next : ℝ :=
          (245 * ((m_done + 1 : ℕ) : ℝ) * ((r' : ℝ) + 1124 * (n' : ℝ)) +
           245 * (n' : ℝ) * (((tr_pure.length + 1124 : ℕ) : ℝ) + (r' : ℝ) + 1124 * (n' : ℝ))) / (radix : ℝ)
        let hitPrior : Schedule.Rest → Prop := fun u =>
          ∃ d ∈ txParentsOf e (tape u z) att, d ∈ tr_pure.map Prod.snd
        have hu_bound0 : ∀ u : Schedule.Rest, ¬ hitPrior u →
            yes ((let x₀ := tape u z
              let val := decode e (replies (Wire.nodes x₀) att) (statement (family i)) z b y
              evalMerklePMF val att (disclosedVerts s) x₀ tr_pure fun x_fin tr_fin =>
                let o := Outcome.published att s
                  (release (publicLog x_fin val e (statement (family i))) att s)
                let P_tx' := publishTx (traceStore tr_fin) P_tx o
                let txParents' := txParentsOf e x_fin att ++ txParents
                coupledInteract12 e family (k (serialise o)) tr_fin P_tx' tr_ask (i :: qs) txParents').map
                (fun st => decide (NewTxHit tr_pure txParents st))) ≤
            (1124 * (245 * ((m_done + 1 : ℕ) : ℝ)) / (radix : ℝ) + B_next) := by
          intro u hp_u
          set x₀ := tape u z
          set val := decode e (replies (Wire.nodes x₀) att) (statement (family i)) z b y
          set tx_new := txParentsOf e x₀ att
          set tx_all := tx_new ++ txParents
          have htx_all_len : tx_all.length ≤ 245 * (m_done + 1) := by
            dsimp only [tx_all, tx_new]
            rw [List.length_append]
            have h1 := txParentsOf_length_le e x₀ att
            omega
          have htx_eq : ∀ (vs' : List (Fin 3 × Vertex)) (x' : AllWords) (tr' : Exchange.Trace)
              (ds' : List Digest),
              (∀ j : Fin 245, x' (hashAt (att, j)) = x₀ (hashAt (att, j))) →
              txParentsOf e (evalMerkleDet val att vs' x' tr' ds').1 att = tx_new := by
            intro vs' x' tr' ds' hhash
            have hrep : replies (Wire.nodes (evalMerkleDet val att vs' x' tr' ds').1) att =
                replies (Wire.nodes x₀) att := by
              rw [replies_nodes_eq, replies_nodes_eq]
              funext j
              rw [evalMerkleDet_hashAt, hhash j]
            dsimp only [tx_new]
            unfold txParentsOf
            simp only [hrep]
          have himp_all : ∀ (st : SimState I), NewTxHit tr_pure txParents st → NewTxHit tr_pure tx_all st := by
            intro st h
            rcases h with h1 | ⟨d, hd, hst, hnot⟩
            · exact Or.inl h1
            · right
              refine ⟨d, hd, hst, ?_⟩
              intro hm
              rcases List.mem_append.mp hm with hm_new | hm_old
              · exact hp_u ⟨d, hm_new, hd⟩
              · exact hnot hm_old
          refine (yes_pure_decide_le _ _ _ himp_all).trans ?_
          have hcont_eq :
              evalMerklePMF val att (disclosedVerts s) x₀ tr_pure (fun x_fin tr_fin =>
                let o := Outcome.published att s
                  (release (publicLog x_fin val e (statement (family i))) att s)
                let P_tx' := publishTx (traceStore tr_fin) P_tx o
                let txParents' := txParentsOf e x_fin att ++ txParents
                coupledInteract12 e family (k (serialise o)) tr_fin P_tx' tr_ask (i :: qs) txParents') =
              evalMerklePMF val att (disclosedVerts s) x₀ tr_pure (fun x_fin tr_fin =>
                let o := Outcome.published att s
                  (release (publicLog x_fin val e (statement (family i))) att s)
                let P_tx' := publishTx (traceStore tr_fin) P_tx o
                coupledInteract12 e family (k (serialise o)) tr_fin P_tx' tr_ask (i :: qs) tx_all) := by
            rw [evalMerklePMF_eq_det, evalMerklePMF_eq_det]
            have hfun : (fun ds : Words (disclosedVerts s).length =>
                let res := evalMerkleDet val att (disclosedVerts s) x₀ tr_pure (List.ofFn ds)
                let o := Outcome.published att s
                  (release (publicLog res.1 val e (statement (family i))) att s)
                let P_tx' := publishTx (traceStore res.2.1) P_tx o
                let txParents' := txParentsOf e res.1 att ++ txParents
                coupledInteract12 e family (k (serialise o)) res.2.1 P_tx' tr_ask (i :: qs) txParents') =
              (fun ds : Words (disclosedVerts s).length =>
                let res := evalMerkleDet val att (disclosedVerts s) x₀ tr_pure (List.ofFn ds)
                let o := Outcome.published att s
                  (release (publicLog res.1 val e (statement (family i))) att s)
                let P_tx' := publishTx (traceStore res.2.1) P_tx o
                coupledInteract12 e family (k (serialise o)) res.2.1 P_tx' tr_ask (i :: qs) tx_all) := by
              funext ds
              have h1 := htx_eq (disclosedVerts s) x₀ tr_pure (List.ofFn ds) (fun _ => rfl)
              dsimp only
              rw [h1]
            rw [hfun]
          rw [hcont_eq]
          have hmain := heval_hit val (disclosedVerts s) x₀ tr_pure tx_all htx_all_len
            (fun x_fin tr_fin =>
              let o := Outcome.published att s
                (release (publicLog x_fin val e (statement (family i))) att s)
              let P_tx' := publishTx (traceStore tr_fin) P_tx o
              coupledInteract12 e family (k (serialise o)) tr_fin P_tx' tr_ask (i :: qs) tx_all)
            B_next (div_nonneg (by positivity) hrad)
            (fun x_fin tr_fin hlen_fin => by
              apply (ih _ tr_fin _ tr_ask (i :: qs) tx_all (m_done + 1) htx_all_len).trans
              dsimp only [B_next]
              apply div_le_div_of_nonneg_right _ hrad
              have hle_vs : (tr_fin.length : ℝ) ≤ (tr_pure.length : ℝ) + 1124 := by
                rw [hlen_fin]
                have := disclosedVerts_length_le s
                exact_mod_cast Nat.add_le_add_left this tr_pure.length
              push_cast
              have hn'0 : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
              nlinarith)
          refine hmain.trans ?_
          have hvs_le : ((disclosedVerts s).length : ℝ) ≤ 1124 := by
            exact_mod_cast disclosedVerts_length_le s
          have hmul : ((disclosedVerts s).length : ℝ) * (245 * ((m_done + 1 : ℕ) : ℝ)) / (radix : ℝ) ≤
              1124 * (245 * ((m_done + 1 : ℕ) : ℝ)) / (radix : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hvs_le (by positivity)) hrad
          linarith
        refine (yes_bind_uniform_le_chance_add hitPrior _ _
          (add_nonneg (div_nonneg (by positivity) hrad) (div_nonneg (by positivity) hrad))
          hu_bound0).trans ?_
        have hch_prior : chance (uniformOfFintype Schedule.Rest) hitPrior ≤
            245 * (tr_pure.length : ℝ) / (radix : ℝ) := by
          have h := chance_txParents_hit_le e z att (tr_pure.map Prod.snd)
          rwa [List.length_map] at h
        have hsum_pay : 245 * (tr_pure.length : ℝ) / (radix : ℝ) +
            (1124 * (245 * ((m_done + 1 : ℕ) : ℝ)) / (radix : ℝ) + B_next) ≤
            (245 * (m_done : ℝ) * ((r' : ℝ) + 1124 * ((n' + 1 : ℕ) : ℝ)) +
             245 * ((n' + 1 : ℕ) : ℝ) * ((tr_pure.length : ℝ) + (r' : ℝ) + 1124 * ((n' + 1 : ℕ) : ℝ))) / (radix : ℝ) := by
          dsimp only [B_next]
          rw [← add_div, ← add_div]
          apply div_le_div_of_nonneg_right _ hrad
          push_cast; linarith
        linarith [hch_prior, hsum_pay]

theorem prob_txDigestHit12_le {I V : Type} (e : Fin orderF ≃ F) (family : I → PublicPayment)
    {n r : ℕ} (t : Client I V n r) :
    yes ((coupledInteract12 e family t [] start [] [] []).map (fun st => decide (TxDigestHit st))) ≤
      245 * (n : ℝ) * ((r : ℝ) + 1124 * (n : ℝ)) / (radix : ℝ) := by
  have h := prob_txDigestHit12_aux e family t [] start [] [] [] 0 (by simp)
  have heq : (fun st : SimState I => decide (NewTxHit [] [] st)) =
      (fun st : SimState I => decide (TxDigestHit st)) := by
    funext st; simp only [NewTxHit_nil_iff]
  rw [heq] at h
  simpa using h

def simStepLaw12 (e : Fin orderF ≃ F) : PMF SimStep :=
  (simCoreLaw12 e).bind fun c => (uniformOfFintype Schedule.Rest).map fun u => (c, u)

def simTapeLaw12 (e : Fin orderF ≃ F) : (n : ℕ) → PMF (Fin n → SimStep)
  | 0 => PMF.pure Fin.elim0
  | n + 1 => (simStepLaw12 e).bind fun hd => (simTapeLaw12 e n).map fun tl => Fin.cons hd tl

theorem coupledInteract12_eq_simTape_exec_aux {I V : Type} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) {n r : ℕ} (t : Client I V n r)
    (Q : ℕ) (hQ : r + 1124 * n ≤ Q)
    (tr_pure : Exchange.Trace) (P_tx : Store) (tr_ask : Exchange.Trace)
    (qs : List I) (txParents : List Digest) :
    coupledInteract12 e family t tr_pure P_tx tr_ask qs txParents =
      (simTapeLaw12 e n).bind fun ω =>
        (uniformOfFintype (Words Q)).map fun w =>
          (execSim e family t ω Q hQ w tr_pure P_tx tr_ask qs txParents).toSimState := by
  induction t generalizing Q tr_pure P_tx tr_ask qs txParents with
  | done _ =>
    simp only [coupledInteract12, simTapeLaw12, execSim, SimExec.toSimState, PMF.pure_bind]
    exact (PMF.map_const (uniformOfFintype (Words Q)) _).symm
  | ask b k ih =>
    simp only [coupledInteract12, execSim]
    cases hp : P_tx b with
    | some d =>
      exact ih d Q (by omega) tr_pure P_tx ((b, d) :: tr_ask) qs txParents
    | none =>
      have hQ1 : 1 ≤ Q := by omega
      have hrew :
          ((simTapeLaw12 e _).bind fun ω =>
            (uniformOfFintype (Words Q)).map fun w =>
              (let tw := tailWords hQ1 w
               let y := (tr_pure.lookup b).getD tw.1
               execSim e family (k y) ω (Q - 1) (by omega) tw.2 ((b, y) :: tr_pure) P_tx ((b, y) :: tr_ask) qs txParents).toSimState) =
          (uniformOfFintype Digest).bind fun d_fresh =>
            let y := (tr_pure.lookup b).getD d_fresh
            (simTapeLaw12 e _).bind fun ω =>
              (uniformOfFintype (Words (Q - 1))).map fun w' =>
                (execSim e family (k y) ω (Q - 1) (by omega) w' ((b, y) :: tr_pure) P_tx ((b, y) :: tr_ask) qs txParents).toSimState := by
        rw [PMF.bind_comm]
        have hstep : ∀ ω,
            ((uniformOfFintype (Words Q)).map fun w =>
              (let tw := tailWords hQ1 w
               let y := (tr_pure.lookup b).getD tw.1
               execSim e family (k y) ω (Q - 1) (by omega) tw.2 ((b, y) :: tr_pure) P_tx ((b, y) :: tr_ask) qs txParents).toSimState) =
            (uniformOfFintype Digest).bind fun d_fresh =>
              let y := (tr_pure.lookup b).getD d_fresh
              (uniformOfFintype (Words (Q - 1))).map fun w' =>
                (execSim e family (k y) ω (Q - 1) (by omega) w' ((b, y) :: tr_pure) P_tx ((b, y) :: tr_ask) qs txParents).toSimState := by
          intro ω
          show ((uniformOfFintype (Words Q)).bind fun w => PMF.pure _) = _
          exact uniform_tailWords hQ1 (fun tw =>
            PMF.pure (let y := (tr_pure.lookup b).getD tw.1
              (execSim e family (k y) ω (Q - 1) (by omega) tw.2 ((b, y) :: tr_pure) P_tx ((b, y) :: tr_ask) qs txParents).toSimState))
        have hfun : (fun ω =>
            (uniformOfFintype (Words Q)).map fun w =>
              (let tw := tailWords hQ1 w
               let y := (tr_pure.lookup b).getD tw.1
               execSim e family (k y) ω (Q - 1) (by omega) tw.2 ((b, y) :: tr_pure) P_tx ((b, y) :: tr_ask) qs txParents).toSimState) =
          (fun ω =>
            (uniformOfFintype Digest).bind fun d_fresh =>
              let y := (tr_pure.lookup b).getD d_fresh
              (uniformOfFintype (Words (Q - 1))).map fun w' =>
                (execSim e family (k y) ω (Q - 1) (by omega) w' ((b, y) :: tr_pure) P_tx ((b, y) :: tr_ask) qs txParents).toSimState) :=
          funext hstep
        rw [hfun, PMF.bind_comm]
      rw [hrew]
      apply congrArg (PMF.bind _)
      funext d_fresh
      exact ih ((tr_pure.lookup b).getD d_fresh) (Q - 1) (by omega)
        ((b, (tr_pure.lookup b).getD d_fresh) :: tr_pure) P_tx
        ((b, (tr_pure.lookup b).getD d_fresh) :: tr_ask) qs txParents
  | pay i k ih =>
    rename_i n' r'
    simp only [coupledInteract12, simTapeLaw12, simStepLaw12, PMF.bind_bind, PMF.bind_map,
      Function.comp_def]
    apply congrArg (PMF.bind _)
    funext core
    cases core with
    | inr isScan =>
      simp only [execSim, Fin.cons_zero, Fin.tail_cons, PMF.bind_const]
      exact ih (serialise (failed [] isScan)) Q (by omega) tr_pure P_tx tr_ask (i :: qs) txParents
    | inl tuple =>
      rcases tuple with ⟨rs, z, b, y⟩
      set att := Fin.ofNat 8 rs.length
      apply congrArg (PMF.bind _)
      funext u
      simp only [execSim, Fin.cons_zero, Fin.tail_cons]
      cases hs : sampleOfZ e z with
      | none =>
        exact ih .failedScan Q (by omega) tr_pure P_tx tr_ask (i :: qs) txParents
      | some s =>
        set x₀ := tape u z
        set val := decode e (replies (Wire.nodes x₀) att) (statement (family i)) z b y
        set vs := disclosedVerts s
        have hvs : vs.length ≤ 1124 := disclosedVerts_length_le s
        have h1 :
            ((simTapeLaw12 e n').bind fun tl =>
              (uniformOfFintype (Words Q)).map fun w =>
                let res := execMerkle val att vs x₀ tr_pure Q (by omega) w
                let o := Outcome.published att s (release (publicLog res.1 val e (statement (family i))) att s)
                let P_tx' := publishTx (traceStore res.2.1) P_tx o
                let txParents' := txParentsOf e res.1 att ++ txParents
                (execSim e family (k (serialise o)) tl (Q - vs.length) (by omega) res.2.2
                  res.2.1 P_tx' tr_ask (i :: qs) txParents').toSimState) =
            (uniformOfFintype (Words Q)).bind fun w =>
              let res := execMerkle val att vs x₀ tr_pure Q (by omega) w
              let o := Outcome.published att s (release (publicLog res.1 val e (statement (family i))) att s)
              let P_tx' := publishTx (traceStore res.2.1) P_tx o
              let txParents' := txParentsOf e res.1 att ++ txParents
              (simTapeLaw12 e n').map fun tl =>
                (execSim e family (k (serialise o)) tl (Q - vs.length) (by omega) res.2.2
                  res.2.1 P_tx' tr_ask (i :: qs) txParents').toSimState := by
          exact PMF.bind_comm _ _ _
        rw [h1]
        have h2 := execMerkle_law val att vs x₀ tr_pure Q (by omega)
          (fun x_fin tr_fin w' =>
            let o := Outcome.published att s (release (publicLog x_fin val e (statement (family i))) att s)
            let P_tx' := publishTx (traceStore tr_fin) P_tx o
            let txParents' := txParentsOf e x_fin att ++ txParents
            (simTapeLaw12 e n').map fun tl =>
              (execSim e family (k (serialise o)) tl (Q - vs.length) (by omega) w'
                tr_fin P_tx' tr_ask (i :: qs) txParents').toSimState)
        rw [h2]
        have hcont : ∀ (x_fin : AllWords) (tr_fin : Exchange.Trace),
            let o := Outcome.published att s (release (publicLog x_fin val e (statement (family i))) att s)
            let P_tx' := publishTx (traceStore tr_fin) P_tx o
            let txParents' := txParentsOf e x_fin att ++ txParents
            coupledInteract12 e family (k (serialise o)) tr_fin P_tx' tr_ask (i :: qs) txParents' =
            (uniformOfFintype (Words (Q - vs.length))).bind fun w' =>
              (simTapeLaw12 e n').map fun tl =>
                (execSim e family (k (serialise o)) tl (Q - vs.length) (by omega) w'
                  tr_fin P_tx' tr_ask (i :: qs) txParents').toSimState := by
          intro x_fin tr_fin
          dsimp only
          rw [ih _ (Q - vs.length) (by omega) tr_fin _ tr_ask (i :: qs) _]
          exact PMF.bind_comm _ _ _
        have hfun : (fun x_fin tr_fin =>
            let o := Outcome.published att s (release (publicLog x_fin val e (statement (family i))) att s)
            let P_tx' := publishTx (traceStore tr_fin) P_tx o
            let txParents' := txParentsOf e x_fin att ++ txParents
            coupledInteract12 e family (k (serialise o)) tr_fin P_tx' tr_ask (i :: qs) txParents') =
          (fun x_fin tr_fin =>
            (uniformOfFintype (Words (Q - vs.length))).bind fun w' =>
              (simTapeLaw12 e n').map fun tl =>
                let o := Outcome.published att s (release (publicLog x_fin val e (statement (family i))) att s)
                let P_tx' := publishTx (traceStore tr_fin) P_tx o
                let txParents' := txParentsOf e x_fin att ++ txParents
                (execSim e family (k (serialise o)) tl (Q - vs.length) (by omega) w'
                  tr_fin P_tx' tr_ask (i :: qs) txParents').toSimState) := by
          funext x_fin tr_fin
          exact hcont x_fin tr_fin
        dsimp only
        exact congrArg (evalMerklePMF val att vs x₀ tr_pure) hfun

theorem coupledInteract12_eq_simTape_exec {I V : Type} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) {n r : ℕ} (t : Client I V n r) :
    coupledInteract12 e family t [] start [] [] [] =
      (simTapeLaw12 e n).bind fun ω =>
        (uniformOfFintype (Words (r + 1124 * n))).map fun w =>
          (execSim e family t ω (r + 1124 * n) le_rfl w [] start [] [] []).toSimState :=
  coupledInteract12_eq_simTape_exec_aux e family t (r + 1124 * n) le_rfl [] start [] [] []

def simWorldLaw12 (e : Fin orderF ≃ F) (n r : ℕ) :
    PMF ((Fin n → SimStep) × Words (r + 1124 * n)) :=
  (simTapeLaw12 e n).bind fun ω => (uniformOfFintype (Words (r + 1124 * n))).map fun w => (ω, w)

#print axioms simulate12_eq_bind_simCore12
#print axioms Close_interact12_coupled
#print axioms prob_txDigestHit12_le
#print axioms coupledInteract12_eq_simTape_exec

end V2.SimSound3
