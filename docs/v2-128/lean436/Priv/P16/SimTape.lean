import Priv.P16.SimOracle

noncomputable section
namespace V2.SimSound
open PMF V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK V2.ZK.Honest V2.ZK.Hybrid V2.ZK.Hybrid.Lazy V2.ZK.Hybrid.Lazy.Forest
open V2.ZK.Hybrid.Lazy.Forest.Derivation
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK.Campaign.Deferred
open V2.ZK.Campaign.Seeded.Online
open V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
local instance : NeZero N := ⟨by decide⟩
local instance : NeZero (2 * N - 1) := ⟨by decide⟩

attribute [local irreducible] Wire.nodes stops replies Wire.contents
  V2.ZK.Campaign.Seeded.Online.root txParentsOf decode

/-! ### Part 1: Word-tape slicing, dummy padding, and simulator randomness tape -/

abbrev SimStep := SimCore × Schedule.Rest

def simStepLaw (e : Fin orderF ≃ F) : PMF SimStep :=
  (simCoreLaw e).bind fun c => (uniformOfFintype Schedule.Rest).map fun u => (c, u)

def simTapeLaw (e : Fin orderF ≃ F) : (n : ℕ) → PMF (Fin n → SimStep)
  | 0 => PMF.pure Fin.elim0
  | n + 1 => (simStepLaw e).bind fun hd => (simTapeLaw e n).map fun tl => Fin.cons hd tl

def castWords {a b : ℕ} (h : a = b) (w : Words a) : Words b :=
  fun j => w ⟨j.val, h ▸ j.isLt⟩

def tailWords {Q : ℕ} (hQ : 1 ≤ Q) (w : Words Q) : Digest × Words (Q - 1) :=
  (w ⟨0, hQ⟩, fun j => w ⟨j.val + 1, by omega⟩)

def consWords {Q : ℕ} (hQ : 1 ≤ Q) (p : Digest × Words (Q - 1)) : Words Q :=
  fun i => if h0 : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩

def tailWordsEquiv {Q : ℕ} (hQ : 1 ≤ Q) : Words Q ≃ Digest × Words (Q - 1) where
  toFun := tailWords hQ
  invFun := consWords hQ
  left_inv w := by
    funext i
    unfold consWords tailWords
    dsimp only
    by_cases h0 : i.val = 0
    · rw [dif_pos h0]; exact congrArg w (Fin.ext h0.symm)
    · rw [dif_neg h0]; exact congrArg w (Fin.ext (by dsimp; omega))
  right_inv p := by
    rcases p with ⟨d, w'⟩
    apply Prod.ext
    · simp [tailWords, consWords]
    · funext j
      simp [tailWords, consWords]

theorem uniform_tailWords {Q : ℕ} {V : Type} (hQ : 1 ≤ Q)
    (f : Digest × Words (Q - 1) → PMF V) :
    (uniformOfFintype (Words Q)).bind (fun w => f (tailWords hQ w)) =
      (uniformOfFintype Digest).bind (fun d =>
        (uniformOfFintype (Words (Q - 1))).bind (fun w' => f (d, w'))) :=
  (bind_uniform_equiv (tailWordsEquiv hQ) f).trans (uniform_prod_bind f).symm

def castWordsEquiv {a b : ℕ} (h : a = b) : Words a ≃ Words b where
  toFun := castWords h
  invFun := castWords h.symm
  left_inv w := by funext i; rfl
  right_inv w := by funext i; rfl

theorem uniform_castWords {a b : ℕ} {V : Type} (h : a = b) (f : Words b → PMF V) :
    (uniformOfFintype (Words a)).bind (fun w => f (castWords h w)) =
      (uniformOfFintype (Words b)).bind f :=
  bind_uniform_equiv (castWordsEquiv h) f

/-- Pad a pure trace with `m` dummy `[]` queries after client termination so `tr_pure_final`
has exact fixed length `r + 1124 * n`. -/
def padDummies : (m : ℕ) → Exchange.Trace → Words m → Exchange.Trace
  | 0, tr, _ => tr
  | m + 1, tr, w =>
    let y := (tr.lookup []).getD (w 0)
    padDummies m (([], y) :: tr) (Fin.tail w)

theorem padDummies_length (m : ℕ) (tr : Exchange.Trace) (w : Words m) :
    (padDummies m tr w).length = m + tr.length := by
  induction m generalizing tr with
  | zero => simp [padDummies]
  | succ m ih =>
    simp only [padDummies, ih, List.length_cons]
    omega

theorem padDummies_drop (m : ℕ) (tr : Exchange.Trace) (w : Words m) :
    (padDummies m tr w).drop m = tr := by
  induction m generalizing tr with
  | zero => simp [padDummies]
  | succ m ih =>
    simp only [padDummies]
    have h1 := ih (([], (tr.lookup []).getD (w 0)) :: tr) (Fin.tail w)
    have h2 : (padDummies m (([], (tr.lookup []).getD (w 0)) :: tr) (Fin.tail w)).drop (m + 1) =
        ((padDummies m (([], (tr.lookup []).getD (w 0)) :: tr) (Fin.tail w)).drop m).drop 1 :=
      (List.drop_drop (i := 1) (j := m)).symm
    rw [h2, h1]
    rfl

theorem padDummies_mem_iff (m : ℕ) (tr : Exchange.Trace) (w : Words m) (kv : Bytes × Digest) :
    kv ∈ padDummies m tr w → kv ∈ tr ∨ kv.1 = [] := by
  induction m generalizing tr with
  | zero => intro h; exact Or.inl h
  | succ m ih =>
    intro h
    rcases ih _ _ h with hmem | hnil
    · rcases List.mem_cons.mp hmem with rfl | hrest
      · exact Or.inr rfl
      · exact Or.inl hrest
    · exact Or.inr hnil

theorem padDummies_eq_byteRun (u : Exchange.User) (m : ℕ) (tr : Exchange.Trace) (w : Words m)
    (h_empty : ∀ (n : ℕ) (extra : Exchange.Trace), u n (extra ++ tr) = []) :
    byteRun u m tr w = padDummies m tr w := by
  induction m generalizing tr with
  | zero => rfl
  | succ m ih =>
    simp only [byteRun, padDummies]
    have hk : u m tr = [] := by simpa using h_empty m []
    rw [hk]
    apply ih
    intro n extra
    have h1 := h_empty n (extra ++ [([], (tr.lookup []).getD (w 0))])
    simpa [List.append_assoc] using h1

/-! ### Part 2: Deterministic Merkle and client execution on `(ω, w)` -/

def execMerkle (val : Fields) (att : Fin 8) :
    (vs : List (Fin 3 × Vertex)) → AllWords → Exchange.Trace →
    (Q : ℕ) → vs.length ≤ Q → Words Q → AllWords × Exchange.Trace × Words (Q - vs.length)
  | [], x, tr, Q, _, w => (x, tr, castWords (Nat.sub_zero Q).symm w)
  | (t', v') :: rem, x, tr, Q, hQ, w =>
    let km := Wire.tree x val (att, t') v'
    let tw := tailWords (by simp at hQ; omega) w
    let y := (tr.lookup km).getD tw.1
    let x' := Function.update x (V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, t'), v'))) y
    let res := execMerkle val att rem x' ((km, y) :: tr) (Q - 1) (by simp at hQ; omega) tw.2
    (res.1, res.2.1, castWords (by simp [List.length_cons, Nat.sub_sub, Nat.add_comm]) res.2.2)

theorem execMerkle_length (val : Fields) (att : Fin 8) (vs : List (Fin 3 × Vertex))
    (x : AllWords) (tr : Exchange.Trace) (Q : ℕ) (hQ : vs.length ≤ Q) (w : Words Q) :
    (execMerkle val att vs x tr Q hQ w).2.1.length = tr.length + vs.length := by
  induction vs generalizing x tr Q with
  | nil => simp [execMerkle]
  | cons p rem ih =>
    rcases p with ⟨t', v'⟩
    simp only [execMerkle]
    rw [ih, List.length_cons, List.length_cons]
    omega

theorem execMerkle_law {W : Type} (val : Fields) (att : Fin 8)
    (vs : List (Fin 3 × Vertex)) (x : AllWords) (tr : Exchange.Trace)
    (Q : ℕ) (hQ : vs.length ≤ Q)
    (cont : AllWords → Exchange.Trace → Words (Q - vs.length) → PMF W) :
    (uniformOfFintype (Words Q)).bind (fun w =>
      let r := execMerkle val att vs x tr Q hQ w
      cont r.1 r.2.1 r.2.2) =
    evalMerklePMF val att vs x tr (fun x_fin tr_fin =>
      (uniformOfFintype (Words (Q - vs.length))).bind (fun w' => cont x_fin tr_fin w')) := by
  induction vs generalizing x tr Q with
  | nil =>
    simp only [execMerkle, evalMerklePMF]
    exact uniform_castWords (Nat.sub_zero Q).symm (fun w' => cont x tr w')
  | cons p rem ih =>
    rcases p with ⟨t', v'⟩
    simp only [execMerkle, evalMerklePMF]
    have hQ1 : 1 ≤ Q := by simp only [List.length_cons] at hQ; omega
    have hsub : Q - 1 - rem.length = Q - ((t', v') :: rem).length := by
      simp [List.length_cons, Nat.sub_sub, Nat.add_comm]
    rw [uniform_tailWords hQ1 (fun tw =>
      let km := Wire.tree x val (att, t') v'
      let y := (tr.lookup km).getD tw.1
      let x' := Function.update x (V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, t'), v'))) y
      let res := execMerkle val att rem x' ((km, y) :: tr) (Q - 1) (by simp at hQ; omega) tw.2
      cont res.1 res.2.1 (castWords hsub res.2.2))]
    apply congrArg (PMF.bind _)
    funext d_fresh
    dsimp only
    rw [ih _ _ (Q - 1) (by simp at hQ; omega)
      (fun xf tf w' => cont xf tf (castWords hsub w'))]
    have hmap : ∀ (x₀ : AllWords) (tr₀ : Exchange.Trace)
        (f g : AllWords → Exchange.Trace → PMF W),
        (∀ xf tf, f xf tf = g xf tf) →
        evalMerklePMF val att rem x₀ tr₀ f = evalMerklePMF val att rem x₀ tr₀ g := by
      intro x₀ tr₀ f g hfg
      have : f = g := by funext xf tf; exact hfg xf tf
      rw [this]
    apply hmap
    intro xf tf
    exact uniform_castWords hsub (fun w' => cont xf tf w')

structure SimExec (I : Type) where
  tr_ask : Exchange.Trace
  qs : List I
  tr_pure_mid : Exchange.Trace
  tr_pure_final : Exchange.Trace
  P_tx : Store
  txParents : List Digest

def SimExec.toSimState {I : Type} (res : SimExec I) : SimState I :=
  ⟨res.tr_ask, res.qs, res.tr_pure_mid, res.P_tx, res.txParents⟩

def execSim {I V : Type} (e : Fin orderF ≃ F) (family : I → PublicPayment) :
    {n r : ℕ} → Client I V n r → (Fin n → SimStep) →
    (Q : ℕ) → r + 1124 * n ≤ Q → Words Q →
    Exchange.Trace → Store → Exchange.Trace → List I → List Digest → SimExec I
  | _, _, .done _, _, Q, _, w, tr_pure, P_tx, tr_ask, qs, txParents =>
    ⟨tr_ask, qs, tr_pure, padDummies Q tr_pure w, P_tx, txParents⟩
  | _, _, .ask b k, ω, Q, hQ, w, tr_pure, P_tx, tr_ask, qs, txParents =>
    match P_tx b with
    | some d =>
      execSim e family (k d) ω Q (by omega) w tr_pure P_tx ((b, d) :: tr_ask) qs txParents
    | none =>
      let tw := tailWords (by omega) w
      let y := (tr_pure.lookup b).getD tw.1
      execSim e family (k y) ω (Q - 1) (by omega) tw.2 ((b, y) :: tr_pure) P_tx ((b, y) :: tr_ask) qs txParents
  | _, _, .pay i k, ω, Q, hQ, w, tr_pure, P_tx, tr_ask, qs, txParents =>
    let step := ω 0
    let ω' := Fin.tail ω
    match step.1 with
    | .inr isScan =>
      execSim e family (k (serialise (failed [] isScan))) ω' Q (by omega) w
        tr_pure P_tx tr_ask (i :: qs) txParents
    | .inl (rs, z, b, y) =>
      let att := Fin.ofNat 8 rs.length
      match sampleOfZ e z with
      | none =>
        execSim e family (k .failedScan) ω' Q (by omega) w
          tr_pure P_tx tr_ask (i :: qs) txParents
      | some s =>
        let x₀ := tape step.2 z
        let val := decode e (replies (Wire.nodes x₀) att) (statement (family i)) z b y
        let vs := disclosedVerts s
        have hvs : vs.length ≤ 1124 := disclosedVerts_length_le s
        let res := execMerkle val att vs x₀ tr_pure Q (by omega) w
        let o := Outcome.published att s (release (publicLog res.1 val e (statement (family i))) att s)
        let P_tx' := publishTx (traceStore res.2.1) P_tx o
        let txParents' := txParentsOf e res.1 att ++ txParents
        execSim e family (k (serialise o)) ω' (Q - vs.length) (by omega) res.2.2
          res.2.1 P_tx' tr_ask (i :: qs) txParents'

theorem coupledInteract_eq_simTape_exec_aux {I V : Type} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) {n r : ℕ} (t : Client I V n r)
    (Q : ℕ) (hQ : r + 1124 * n ≤ Q)
    (tr_pure : Exchange.Trace) (P_tx : Store) (tr_ask : Exchange.Trace)
    (qs : List I) (txParents : List Digest) :
    coupledInteract e family t tr_pure P_tx tr_ask qs txParents =
      (simTapeLaw e n).bind fun ω =>
        (uniformOfFintype (Words Q)).map fun w =>
          (execSim e family t ω Q hQ w tr_pure P_tx tr_ask qs txParents).toSimState := by
  induction t generalizing Q tr_pure P_tx tr_ask qs txParents with
  | done _ =>
    simp only [coupledInteract, simTapeLaw, execSim, SimExec.toSimState, PMF.pure_bind]
    exact (PMF.map_const (uniformOfFintype (Words Q)) _).symm
  | ask b k ih =>
    simp only [coupledInteract, execSim]
    cases hp : P_tx b with
    | some d =>
      exact ih d Q (by omega) tr_pure P_tx ((b, d) :: tr_ask) qs txParents
    | none =>
      have hQ1 : 1 ≤ Q := by omega
      have hrew :
          ((simTapeLaw e _).bind fun ω =>
            (uniformOfFintype (Words Q)).map fun w =>
              (let tw := tailWords hQ1 w
               let y := (tr_pure.lookup b).getD tw.1
               execSim e family (k y) ω (Q - 1) (by omega) tw.2 ((b, y) :: tr_pure) P_tx ((b, y) :: tr_ask) qs txParents).toSimState) =
          (uniformOfFintype Digest).bind fun d_fresh =>
            let y := (tr_pure.lookup b).getD d_fresh
            (simTapeLaw e _).bind fun ω =>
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
    simp only [coupledInteract, simTapeLaw, simStepLaw, PMF.bind_bind, PMF.bind_map,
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
            ((simTapeLaw e n').bind fun tl =>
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
              (simTapeLaw e n').map fun tl =>
                (execSim e family (k (serialise o)) tl (Q - vs.length) (by omega) res.2.2
                  res.2.1 P_tx' tr_ask (i :: qs) txParents').toSimState := by
          exact PMF.bind_comm _ _ _
        rw [h1]
        have h2 := execMerkle_law val att vs x₀ tr_pure Q (by omega)
          (fun x_fin tr_fin w' =>
            let o := Outcome.published att s (release (publicLog x_fin val e (statement (family i))) att s)
            let P_tx' := publishTx (traceStore tr_fin) P_tx o
            let txParents' := txParentsOf e x_fin att ++ txParents
            (simTapeLaw e n').map fun tl =>
              (execSim e family (k (serialise o)) tl (Q - vs.length) (by omega) w'
                tr_fin P_tx' tr_ask (i :: qs) txParents').toSimState)
        rw [h2]
        have hcont : ∀ (x_fin : AllWords) (tr_fin : Exchange.Trace),
            let o := Outcome.published att s (release (publicLog x_fin val e (statement (family i))) att s)
            let P_tx' := publishTx (traceStore tr_fin) P_tx o
            let txParents' := txParentsOf e x_fin att ++ txParents
            coupledInteract e family (k (serialise o)) tr_fin P_tx' tr_ask (i :: qs) txParents' =
            (uniformOfFintype (Words (Q - vs.length))).bind fun w' =>
              (simTapeLaw e n').map fun tl =>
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
            coupledInteract e family (k (serialise o)) tr_fin P_tx' tr_ask (i :: qs) txParents') =
          (fun x_fin tr_fin =>
            (uniformOfFintype (Words (Q - vs.length))).bind fun w' =>
              (simTapeLaw e n').map fun tl =>
                let o := Outcome.published att s (release (publicLog x_fin val e (statement (family i))) att s)
                let P_tx' := publishTx (traceStore tr_fin) P_tx o
                let txParents' := txParentsOf e x_fin att ++ txParents
                (execSim e family (k (serialise o)) tl (Q - vs.length) (by omega) w'
                  tr_fin P_tx' tr_ask (i :: qs) txParents').toSimState) := by
          funext x_fin tr_fin
          exact hcont x_fin tr_fin
        dsimp only
        exact congrArg (evalMerklePMF val att vs x₀ tr_pure) hfun

theorem coupledInteract_eq_simTape_exec {I V : Type} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) {n r : ℕ} (t : Client I V n r) :
    coupledInteract e family t [] start [] [] [] =
      (simTapeLaw e n).bind fun ω =>
        (uniformOfFintype (Words (r + 1124 * n))).map fun w =>
          (execSim e family t ω (r + 1124 * n) le_rfl w [] start [] [] []).toSimState :=
  coupledInteract_eq_simTape_exec_aux e family t (r + 1124 * n) le_rfl [] start [] [] []

/-! ### Part 3: Deterministic `Exchange.User` replay matching `execSim.tr_pure_final` -/

def replayMerkle (val : Fields) (att : Fin 8) :
    List (Fin 3 × Vertex) → AllWords → Exchange.Trace → List (Bytes × Digest) →
    (AllWords × Exchange.Trace × List (Bytes × Digest)) ⊕ Bytes
  | [], x, tr, hist => .inl (x, tr, hist)
  | (t', v') :: _, x, _, [] => .inr (Wire.tree x val (att, t') v')
  | (t', v') :: rem, x, tr, (_, y) :: hist =>
    let km := Wire.tree x val (att, t') v'
    let x' := Function.update x (V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, t'), v'))) y
    replayMerkle val att rem x' ((km, y) :: tr) hist

def replayQuery {I V : Type} (e : Fin orderF ≃ F) (family : I → PublicPayment) :
    {n r : ℕ} → Client I V n r → (Fin n → SimStep) →
    Exchange.Trace → Store → List (Bytes × Digest) → Bytes
  | _, _, .done _, _, _, _, _ => []
  | _, _, .ask b k, ω, tr_pure, P_tx, hist =>
    match P_tx b with
    | some d => replayQuery e family (k d) ω tr_pure P_tx hist
    | none =>
      match hist with
      | [] => b
      | (_, y) :: hist' => replayQuery e family (k y) ω ((b, y) :: tr_pure) P_tx hist'
  | _, _, .pay i k, ω, tr_pure, P_tx, hist =>
    let step := ω 0
    let ω' := Fin.tail ω
    match step.1 with
    | .inr isScan => replayQuery e family (k (serialise (failed [] isScan))) ω' tr_pure P_tx hist
    | .inl (rs, z, b, y) =>
      let att := Fin.ofNat 8 rs.length
      match sampleOfZ e z with
      | none => replayQuery e family (k .failedScan) ω' tr_pure P_tx hist
      | some s =>
        let x₀ := tape step.2 z
        let val := decode e (replies (Wire.nodes x₀) att) (statement (family i)) z b y
        match replayMerkle val att (disclosedVerts s) x₀ tr_pure hist with
        | .inr nextKey => nextKey
        | .inl (x_fin, tr_fin, hist_rem) =>
          let o := Outcome.published att s (release (publicLog x_fin val e (statement (family i))) att s)
          let P_tx' := publishTx (traceStore tr_fin) P_tx o
          replayQuery e family (k (serialise o)) ω' tr_fin P_tx' hist_rem

def simUser {I V : Type} (e : Fin orderF ≃ F) (family : I → PublicPayment)
    {n r : ℕ} (t : Client I V n r) (ω : Fin n → SimStep) : Exchange.User :=
  fun _ l => replayQuery e family t ω [] start l.reverse

private theorem byteRun_step_eq (u : Exchange.User) (Q : ℕ) (hQ : 1 ≤ Q)
    (tr : Exchange.Trace) (w : Words Q) :
    let tw := tailWords hQ w
    let k := u (Q - 1) tr
    let y := (tr.lookup k).getD tw.1
    byteRun u Q tr w = byteRun u (Q - 1) ((k, y) :: tr) tw.2 := by
  cases Q with
  | zero => omega
  | succ Q' => rfl

private theorem byteRun_execMerkle {u : Exchange.User} {val : Fields} {att : Fin 8}
    (vs : List (Fin 3 × Vertex)) (x : AllWords) (tr : Exchange.Trace)
    (Q : ℕ) (hQ : vs.length ≤ Q) (w : Words Q)
    (cont : AllWords → Exchange.Trace → List (Bytes × Digest) → Bytes)
    (hu : ∀ (m : ℕ) (extra : Exchange.Trace),
      u m (extra ++ tr) =
        match replayMerkle val att vs x tr extra.reverse with
        | .inr nextKey => nextKey
        | .inl (xf, tf, hrem) => cont xf tf hrem) :
    let res := execMerkle val att vs x tr Q hQ w
    byteRun u Q tr w = byteRun u (Q - vs.length) res.2.1 res.2.2 ∧
    (∀ (m : ℕ) (extra : Exchange.Trace),
      u m (extra ++ res.2.1) = cont res.1 res.2.1 extra.reverse) := by
  induction vs generalizing x tr Q with
  | nil =>
    refine ⟨?_, fun m extra => by simpa [execMerkle, replayMerkle] using hu m extra⟩
    simp only [execMerkle, List.length_nil, Nat.sub_zero]
    rfl
  | cons p rem ih =>
    rcases p with ⟨t', v'⟩
    have hQ1 : 1 ≤ Q := by simp at hQ; omega
    have hstep := byteRun_step_eq u Q hQ1 tr w
    have hk : u (Q - 1) tr = Wire.tree x val (att, t') v' := by
      have h0 := hu (Q - 1) []
      simpa [replayMerkle] using h0
    set km := Wire.tree x val (att, t') v'
    set tw := tailWords hQ1 w
    set y := (tr.lookup km).getD tw.1
    set x' := Function.update x (V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, t'), v'))) y
    have hu' : ∀ (m : ℕ) (extra : Exchange.Trace),
        u m (extra ++ ((km, y) :: tr)) =
          match replayMerkle val att rem x' ((km, y) :: tr) extra.reverse with
          | .inr nextKey => nextKey
          | .inl (xf, tf, hrem) => cont xf tf hrem := by
      intro m extra
      have h1 := hu m (extra ++ [(km, y)])
      rw [List.append_assoc, List.reverse_append, List.reverse_singleton, List.singleton_append] at h1
      simpa only [List.singleton_append, replayMerkle] using h1
    obtain ⟨hbr, hcont'⟩ := ih x' ((km, y) :: tr) (Q - 1) (by simp at hQ; omega) tw.2 hu'
    have hsub : Q - 1 - rem.length = Q - ((t', v') :: rem).length := by
      simp [List.length_cons, Nat.sub_sub, Nat.add_comm]
    have hcast_br : ∀ (a b : ℕ) (h : a = b) (tr' : Exchange.Trace) (w' : Words a),
        byteRun u a tr' w' = byteRun u b tr' (castWords h w') := by
      intro a b h tr' w'; subst h; rfl
    refine ⟨?_, hcont'⟩
    dsimp only [execMerkle]
    rw [hstep, hk, hbr]
    exact hcast_br _ _ hsub _ _

private theorem execSim_tr_pure_eq_byteRun_aux {I V : Type} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) {n r : ℕ} (t : Client I V n r) (ω : Fin n → SimStep)
    (Q : ℕ) (hQ : r + 1124 * n ≤ Q) (w : Words Q)
    (tr_pure : Exchange.Trace) (P_tx : Store) (tr_ask : Exchange.Trace)
    (qs : List I) (txParents : List Digest) (u : Exchange.User)
    (hu : ∀ (m : ℕ) (extra : Exchange.Trace),
      u m (extra ++ tr_pure) = replayQuery e family t ω tr_pure P_tx extra.reverse) :
    (execSim e family t ω Q hQ w tr_pure P_tx tr_ask qs txParents).tr_pure_final =
      byteRun u Q tr_pure w := by
  induction t generalizing Q tr_pure P_tx tr_ask qs txParents with
  | done _ =>
    simp only [execSim]
    exact (padDummies_eq_byteRun u Q tr_pure w (fun m extra => by
      simpa [replayQuery] using hu m extra)).symm
  | ask b k ih =>
    simp only [execSim]
    cases hp : P_tx b with
    | some d =>
      exact ih d ω Q (by omega) w tr_pure P_tx ((b, d) :: tr_ask) qs txParents (fun m extra => by
        have h1 := hu m extra; unfold replayQuery at h1; rw [hp] at h1; exact h1)
    | none =>
      have hQ1 : 1 ≤ Q := by omega
      have hstep := byteRun_step_eq u Q hQ1 tr_pure w
      have hk : u (Q - 1) tr_pure = b := by
        have h0 := hu (Q - 1) []
        simpa [replayQuery, hp] using h0
      set tw := tailWords hQ1 w
      set y := (tr_pure.lookup b).getD tw.1
      rw [hstep, hk]
      exact ih y ω (Q - 1) (by omega) tw.2 ((b, y) :: tr_pure) P_tx ((b, y) :: tr_ask) qs txParents
        (fun m extra => by
          have h1 := hu m (extra ++ [(b, y)])
          rw [List.append_assoc, List.singleton_append] at h1
          rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at h1
          unfold replayQuery at h1
          rw [hp] at h1
          exact h1)
  | pay i k ih =>
    simp only [execSim]
    cases hcore : (ω 0).1 with
    | inr isScan =>
      exact ih (serialise (failed [] isScan)) (Fin.tail ω) Q (by omega) w tr_pure P_tx tr_ask (i :: qs) txParents
        (fun m extra => by
          have h1 := hu m extra; simp only [replayQuery, hcore] at h1; exact h1)
    | inl tuple =>
      rcases tuple with ⟨rs, z, b, y⟩
      set att := Fin.ofNat 8 rs.length
      cases hs : sampleOfZ e z with
      | none =>
        simp only [hs]
        exact ih .failedScan (Fin.tail ω) Q (by omega) w tr_pure P_tx tr_ask (i :: qs) txParents
          (fun m extra => by
            have h1 := hu m extra; simp only [replayQuery, hcore, hs] at h1; exact h1)
      | some s =>
        simp only [hs]
        set x₀ := tape (ω 0).2 z
        set val := decode e (replies (Wire.nodes x₀) att) (statement (family i)) z b y
        set vs := disclosedVerts s
        have hvs : vs.length ≤ 1124 := disclosedVerts_length_le s
        let cont : AllWords → Exchange.Trace → List (Bytes × Digest) → Bytes := fun x_fin tr_fin hrem =>
          let o := Outcome.published att s (release (publicLog x_fin val e (statement (family i))) att s)
          let P_tx' := publishTx (traceStore tr_fin) P_tx o
          replayQuery e family (k (serialise o)) (Fin.tail ω) tr_fin P_tx' hrem
        have hu_m : ∀ (m : ℕ) (extra : Exchange.Trace),
            u m (extra ++ tr_pure) =
              match replayMerkle val att vs x₀ tr_pure extra.reverse with
              | .inr nextKey => nextKey
              | .inl (xf, tf, hrem) => cont xf tf hrem := by
          intro m extra
          have h1 := hu m extra
          simpa only [replayQuery, hcore, hs, att, x₀, val, vs, cont] using h1
        obtain ⟨hbr, hcont'⟩ := byteRun_execMerkle vs x₀ tr_pure Q (by omega) w cont hu_m
        rw [hbr]
        exact ih _ (Fin.tail ω) (Q - vs.length) (by omega) _ _ _ tr_ask (i :: qs) _ hcont'

theorem execSim_tr_pure_eq_byteRun {I V : Type} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) {n r : ℕ} (t : Client I V n r) (ω : Fin n → SimStep)
    (w : Words (r + 1124 * n)) :
    (execSim e family t ω (r + 1124 * n) le_rfl w [] start [] [] []).tr_pure_final =
      byteRun (simUser e family t ω) (r + 1124 * n) [] w :=
  execSim_tr_pure_eq_byteRun_aux e family t ω (r + 1124 * n) le_rfl w [] start [] [] []
    (simUser e family t ω) (fun _ extra => by simp [simUser])

/-! ### Part 4: Structural trace embedding & invariants of `execSim` -/

/-- Exact chronological relationship between `tr_ask` and `tr_pure_mid`:
every entry of `tr_ask` is either served from `P_tx` (`cons_tx`) or recorded synchronously
in `tr_pure_mid` (`cons_both`), while extra entries of `tr_pure_mid` are disclosed Merkle
`leaf` or `branch` queries (`cons_merkle`). -/
inductive TraceEmbed (P_tx : Store) : Exchange.Trace → Exchange.Trace → Prop where
  | nil : TraceEmbed P_tx [] []
  | cons_tx {k d tr_a tr_p} (h : P_tx k = some d) :
      TraceEmbed P_tx tr_a tr_p → TraceEmbed P_tx ((k, d) :: tr_a) tr_p
  | cons_both {k d tr_a tr_p} (hp : P_tx k = none) (hlook : d = (tr_p.lookup k).getD d) :
      TraceEmbed P_tx tr_a tr_p → TraceEmbed P_tx ((k, d) :: tr_a) ((k, d) :: tr_p)
  | cons_merkle {k d tr_a tr_p} (hm : Exchange.leaf k ∨ ∃ l r, k = Exchange.branch l r)
      (hlook : d = (tr_p.lookup k).getD d) :
      TraceEmbed P_tx tr_a tr_p → TraceEmbed P_tx tr_a ((k, d) :: tr_p)

theorem TraceEmbed.mono_store {P₁ P₂ : Store} {tr_a tr_p : Exchange.Trace}
    (h : TraceEmbed P₁ tr_a tr_p)
    (hkeep : ∀ k d, P₁ k = some d → P₂ k = some d)
    (hdisj : ∀ k d, (k, d) ∈ tr_p → P₂ k = none) :
    TraceEmbed P₂ tr_a tr_p := by
  induction h with
  | nil => exact .nil
  | cons_tx hp _ ih =>
    exact .cons_tx (hkeep _ _ hp) (ih hdisj)
  | cons_both hp hl _ ih =>
    exact .cons_both (hdisj _ _ (List.mem_cons_self ..)) hl
      (ih fun k d hm => hdisj k d (List.mem_cons_of_mem _ hm))
  | cons_merkle hm hl _ ih =>
    exact .cons_merkle hm hl (ih fun k d hmem => hdisj k d (List.mem_cons_of_mem _ hmem))

private theorem isSome_traceStore_of_mem {tr : Exchange.Trace} {k : Bytes} {v : Digest}
    (hmem : (k, v) ∈ tr) : (traceStore tr k).isSome = true := by
  unfold traceStore
  induction tr with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [List.lookup]
    · by_cases heq : k = hd.1
      · subst heq; simp [List.lookup]
      · have hb : (k == hd.1) = false := beq_eq_false_iff_ne.mpr heq
        simp only [List.lookup, hb]
        exact ih htl

private theorem execMerkle_embed_and_suffix {I : Type} (family : I → PublicPayment)
    (val : Fields) (att : Fin 8)
    (vs : List (Fin 3 × Vertex)) (x : AllWords) (tr_a tr_p : Exchange.Trace) (P_tx : Store)
    (qs : List I) (txParents : List Digest)
    (Q : ℕ) (hQ : vs.length ≤ Q) (w : Words Q)
    (hemb : TraceEmbed P_tx tr_a tr_p)
    (hdisj : DisjointDom (traceStore tr_p) P_tx)
    (htx : TxOnly family P_tx qs txParents) :
    let res := execMerkle val att vs x tr_p Q hQ w
    TraceEmbed P_tx tr_a res.2.1 ∧
    (∀ k d, (k, d) ∈ tr_p → (k, d) ∈ res.2.1) ∧
    (∀ k, (traceStore tr_p k).isSome → (traceStore res.2.1 k).isSome) ∧
    DisjointDom (traceStore res.2.1) P_tx := by
  induction vs generalizing x tr_p Q with
  | nil =>
    exact ⟨hemb, fun _ _ h => h, fun _ h => h, hdisj⟩
  | cons p rem ih =>
    rcases p with ⟨t', v'⟩
    simp only [execMerkle]
    set km := Wire.tree x val (att, t') v'
    set tw := tailWords (by simp at hQ; omega) w
    set y := (tr_p.lookup km).getD tw.1
    set x' := Function.update x (V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, t'), v'))) y
    have hl : y = (tr_p.lookup km).getD y := by
      dsimp only [y]
      cases hlu : tr_p.lookup km <;> simp
    have hmb : Exchange.leaf km ∨ ∃ l r, km = Exchange.branch l r :=
      tree_is_leaf_or_branch x val att t' v'
    have hp_none : P_tx km = none := by
      by_contra hne
      obtain ⟨hnl, hnb, _⟩ := htx km (Option.isSome_iff_ne_none.mpr hne)
      rcases hmb with hl' | ⟨l, r, hb'⟩
      · exact hnl hl'
      · exact hnb l r hb'
    have hdisj' : DisjointDom (traceStore ((km, y) :: tr_p)) P_tx := by
      intro k hk
      by_cases heq : k = km
      · subst heq; exact hp_none
      · rw [traceStore_cons_ne tr_p y heq] at hk
        exact hdisj k hk
    have hemb' : TraceEmbed P_tx tr_a ((km, y) :: tr_p) := .cons_merkle hmb hl hemb
    obtain ⟨hemb_r, hmem_r, hsome_r, hdisj_r⟩ :=
      ih x' ((km, y) :: tr_p) (Q - 1) (by simp at hQ; omega) tw.2 hemb' hdisj'
    refine ⟨hemb_r, fun k d hkd => hmem_r k d (List.mem_cons_of_mem _ hkd), fun k hk => ?_, hdisj_r⟩
    apply hsome_r
    by_cases heq : k = km
    · subst heq; rw [traceStore_cons_self]; rfl
    · rw [traceStore_cons_ne tr_p y heq]; exact hk

private theorem publishTx_txOnly {I : Type} (family : I → PublicPayment)
    (e : Fin orderF ≃ F) (x : AllWords) (val : Fields) (att : Fin 8) (s : Sound.Sample)
    (i : I) (tr_fin : Exchange.Trace) (P_tx : Store) (qs : List I) (txParents : List Digest)
    (htx : TxOnly family P_tx qs txParents) :
    let o := Outcome.published att s (release (publicLog x val e (statement (family i))) att s)
    TxOnly family (publishTx (traceStore tr_fin) P_tx o) (i :: qs) (txParentsOf e x att ++ txParents) := by
  dsimp only
  set o := Outcome.published att s (release (publicLog x val e (statement (family i))) att s)
  intro k hk
  unfold publishTx at hk
  by_cases hp : (P_tx k).isSome
  · obtain ⟨h1, h2, h3, h4, h5⟩ := htx k hp
    refine ⟨h1, h2, h3, ?_, fun d hd hnsq => ?_⟩
    · rcases h4 with ⟨i', hi', hlen, hsl⟩ | ⟨h66, hd'⟩ | ⟨hn66, hn21, hd'⟩
      · exact Or.inl ⟨i', List.mem_cons_of_mem _ hi', hlen, hsl⟩
      · exact Or.inr (Or.inl ⟨h66, List.mem_append_right _ hd'⟩)
      · exact Or.inr (Or.inr ⟨hn66, hn21, List.mem_append_right _ hd'⟩)
    · unfold publishTx at hd
      rw [if_pos hp] at hd
      exact List.mem_append_right _ (h5 d hd hnsq)
  · rw [if_neg hp] at hk
    by_cases hf : (traceStore tr_fin k).isSome
    · rw [if_pos hf] at hk; simp at hk
    · rw [if_neg hf] at hk
      by_cases hit : ∃ z₀, ∃ j, releasedTx o j = some (k, z₀)
      · obtain ⟨j, hj⟩ := hit.choose_spec
        rcases j with j | ⟨att', j'⟩
        · simp [releasedTx] at hj
        · simp only [releasedTx, o, release] at hj
          split_ifs at hj with hdj
          rw [hdj] at hj
          simp only [publicLog, Option.map_eq_some_iff, Prod.mk.injEq] at hj
          obtain ⟨k', hk', rfl, hout⟩ := hj
          obtain ⟨h1, h2, h3, h4⟩ := absorb_satisfies_TxOnly family e x val att j' i qs txParents k' hk'
          refine ⟨h1, h2, h3, h4, fun d hd hnsq => ?_⟩
          unfold publishTx at hd
          rw [if_neg hp, if_neg hf, dif_pos hit] at hd
          have hdeq : d = x (hashAt (att, j')) := (Option.some.inj hd).symm.trans hout.symm
          rw [hdeq]
          exact List.mem_append_left _ (absorb_nonSqueeze_out_mem e x val (statement (family i)) att j' k' hk' hnsq)
      · rw [dif_neg hit] at hk; simp at hk

structure SimTraceInv {I : Type} (family : I → PublicPayment) (n r : ℕ) (res : SimExec I) : Prop where
  ask_len : res.tr_ask.length = r
  mid_len_le : res.tr_pure_mid.length ≤ r + 1124 * n
  final_len : res.tr_pure_final.length = r + 1124 * n
  final_drop : res.tr_pure_final.drop (r + 1124 * n - res.tr_pure_mid.length) = res.tr_pure_mid
  final_mem : ∀ kv ∈ res.tr_pure_final, kv ∈ res.tr_pure_mid ∨ kv.1 = []
  disj : DisjointDom (traceStore res.tr_pure_mid) res.P_tx
  txOnly : TxOnly family res.P_tx res.qs res.txParents
  embed : TraceEmbed res.P_tx res.tr_ask res.tr_pure_mid

private theorem execSim_invariants_aux {I V : Type} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) {n r : ℕ} (t : Client I V n r) (ω : Fin n → SimStep)
    (Q : ℕ) (hQ : r + 1124 * n ≤ Q) (w : Words Q)
    (tr_pure : Exchange.Trace) (P_tx : Store) (tr_ask : Exchange.Trace)
    (qs : List I) (txParents : List Digest)
    (hdisj : DisjointDom (traceStore tr_pure) P_tx)
    (htx : TxOnly family P_tx qs txParents)
    (hemb : TraceEmbed P_tx tr_ask tr_pure) :
    let res := execSim e family t ω Q hQ w tr_pure P_tx tr_ask qs txParents
    res.tr_ask.length = tr_ask.length + r ∧
    res.tr_pure_mid.length ≤ tr_pure.length + Q ∧
    res.tr_pure_final.length = tr_pure.length + Q ∧
    res.tr_pure_final.drop (tr_pure.length + Q - res.tr_pure_mid.length) = res.tr_pure_mid ∧
    (∀ kv ∈ res.tr_pure_final, kv ∈ res.tr_pure_mid ∨ kv.1 = []) ∧
    DisjointDom (traceStore res.tr_pure_mid) res.P_tx ∧
    TxOnly family res.P_tx res.qs res.txParents ∧
    TraceEmbed res.P_tx res.tr_ask res.tr_pure_mid := by
  induction t generalizing Q tr_pure P_tx tr_ask qs txParents with
  | done _ =>
    dsimp only [execSim]
    refine ⟨(Nat.add_zero _).symm, Nat.le_add_right _ _, by rw [padDummies_length]; omega, ?_,
      fun kv h => padDummies_mem_iff Q tr_pure w kv h, hdisj, htx, hemb⟩
    rw [Nat.add_sub_cancel_left]
    exact padDummies_drop Q tr_pure w
  | ask b k ih =>
    simp only [execSim]
    cases hp : P_tx b with
    | some d =>
      have hrec := ih d ω Q (by omega) w tr_pure P_tx ((b, d) :: tr_ask) qs txParents
        hdisj htx (.cons_tx hp hemb)
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hrec
    | none =>
      set tw := tailWords (by omega) w
      set y := (tr_pure.lookup b).getD tw.1
      have hdisj' : DisjointDom (traceStore ((b, y) :: tr_pure)) P_tx := by
        intro k' hk'
        by_cases heq : k' = b
        · subst heq; exact hp
        · rw [traceStore_cons_ne tr_pure y heq] at hk'
          exact hdisj k' hk'
      have hl : y = (tr_pure.lookup b).getD y := by
        dsimp only [y]; cases tr_pure.lookup b <;> simp
      have hrec := ih y ω (Q - 1) (by omega) tw.2 ((b, y) :: tr_pure) P_tx ((b, y) :: tr_ask) qs txParents
        hdisj' htx (.cons_both hp hl hemb)
      have hlen_eq : tr_pure.length + 1 + (Q - 1) = tr_pure.length + Q := by omega
      simpa only [List.length_cons, hlen_eq, Nat.add_assoc, Nat.add_comm 1] using hrec
  | pay i k ih =>
    simp only [execSim]
    have htx_cons : TxOnly family P_tx (i :: qs) txParents := by
      intro k' hk'
      obtain ⟨h1, h2, h3, h4, h5⟩ := htx k' hk'
      refine ⟨h1, h2, h3, ?_, h5⟩
      rcases h4 with ⟨i', hi', hl, hs⟩ | h | h
      · exact Or.inl ⟨i', List.mem_cons_of_mem _ hi', hl, hs⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    cases hcore : (ω 0).1 with
    | inr isScan =>
      exact ih (serialise (failed [] isScan)) (Fin.tail ω) Q (by omega) w
        tr_pure P_tx tr_ask (i :: qs) txParents hdisj htx_cons hemb
    | inl tuple =>
      rcases tuple with ⟨rs, z, b, y⟩
      set att := Fin.ofNat 8 rs.length
      cases hs : sampleOfZ e z with
      | none =>
        simp only [hs]
        exact ih .failedScan (Fin.tail ω) Q (by omega) w
          tr_pure P_tx tr_ask (i :: qs) txParents hdisj htx_cons hemb
      | some s =>
        simp only [hs]
        set x₀ := tape (ω 0).2 z
        set val := decode e (replies (Wire.nodes x₀) att) (statement (family i)) z b y
        set vs := disclosedVerts s
        have hvs : vs.length ≤ 1124 := disclosedVerts_length_le s
        set resM := execMerkle val att vs x₀ tr_pure Q (by omega) w
        obtain ⟨hembM, _, _, hdisjM⟩ :=
          execMerkle_embed_and_suffix family val att vs x₀ tr_ask tr_pure P_tx qs txParents
            Q (by omega) w hemb hdisj htx
        set o := Outcome.published att s (release (publicLog resM.1 val e (statement (family i))) att s)
        set P_tx' := publishTx (traceStore resM.2.1) P_tx o
        have hdisj' : DisjointDom (traceStore resM.2.1) P_tx' := publishTx_disjoint hdisjM
        have htx' : TxOnly family P_tx' (i :: qs) (txParentsOf e resM.1 att ++ txParents) :=
          publishTx_txOnly family e resM.1 val att s i resM.2.1 P_tx qs txParents htx
        have hemb' : TraceEmbed P_tx' tr_ask resM.2.1 :=
          hembM.mono_store
            (fun k' d' hp' => by unfold P_tx' publishTx; rw [if_pos (by rw [hp']; rfl)]; exact hp')
            (fun k' d' hm' => hdisj' k' (isSome_traceStore_of_mem hm'))
        have hrec := ih (serialise o) (Fin.tail ω) (Q - vs.length) (by omega) resM.2.2
          resM.2.1 P_tx' tr_ask (i :: qs) (txParentsOf e resM.1 att ++ txParents)
          hdisj' htx' hemb'
        have hlenM : resM.2.1.length = tr_pure.length + vs.length :=
          execMerkle_length val att vs x₀ tr_pure Q (by omega) w
        have hlen_eq : resM.2.1.length + (Q - vs.length) = tr_pure.length + Q := by omega
        simpa only [hlen_eq] using hrec

theorem execSim_invariants {I V : Type} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) {n r : ℕ} (t : Client I V n r) (ω : Fin n → SimStep)
    (w : Words (r + 1124 * n)) :
    SimTraceInv family n r (execSim e family t ω (r + 1124 * n) le_rfl w [] start [] [] []) := by
  have h := execSim_invariants_aux e family t ω (r + 1124 * n) le_rfl w [] start [] [] []
    (fun _ _ => rfl) (fun _ hk => by simp [start] at hk) .nil
  simp only [List.length_nil, Nat.zero_add] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-! ### Part 5: Pure byte-oracle collision bound `(Q : ℝ)^2 / radix` -/

def HasPureCollision (tr : Exchange.Trace) : Prop :=
  ∃ kv₁ ∈ tr, ∃ kv₂ ∈ tr, kv₁.1 ≠ kv₂.1 ∧ kv₁.2 = kv₂.2

/-- Adding `(k, y)` to a trace without collisions creates a collision only if `tr.lookup k = none`
and `y` hits some existing output in `tr.map Prod.snd`. -/
theorem hasPureCollision_cons_iff (tr : Exchange.Trace) (k : Bytes) (y : Digest) :
    HasPureCollision ((k, y) :: tr) ↔
      HasPureCollision tr ∨ ∃ kv ∈ tr, kv.1 ≠ k ∧ kv.2 = y := by
  constructor
  · rintro ⟨a, ha, b, hb, hne, heq⟩
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact Or.inr ⟨b, hb', hne.symm, heq.symm⟩
    · exact Or.inr ⟨a, ha', hne, heq⟩
    · exact Or.inl ⟨a, ha', b, hb', hne, heq⟩
  · rintro (⟨a, ha, b, hb, hne, heq⟩ | ⟨a, ha, hne, heq⟩)
    · exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hne, heq⟩
    · exact ⟨a, List.mem_cons_of_mem _ ha, (k, y), List.mem_cons_self .., hne, heq⟩

private theorem prob_pureCollision_aux (u : Exchange.User) (Q : ℕ) (tr : Exchange.Trace)
    (hno : ¬ HasPureCollision tr) :
    yes ((uniformOfFintype (Words Q)).map fun w => decide (HasPureCollision (byteRun u Q tr w))) ≤
      ((Q : ℝ) * (2 * (tr.length : ℝ) + (Q : ℝ))) / (radix : ℝ) := by
  have hrad : (0 : ℝ) ≤ radix := Nat.cast_nonneg _
  induction Q generalizing tr with
  | zero =>
    have h0 : (uniformOfFintype (Words 0)).map (fun w => decide (HasPureCollision (byteRun u 0 tr w))) =
        PMF.pure false := by
      have hf : (fun w : Words 0 => decide (HasPureCollision (byteRun u 0 tr w))) = fun _ => false := by
        funext w; exact decide_eq_false hno
      rw [hf]
      exact PMF.map_const _ false
    rw [h0]
    simp [yes]
  | succ Q' ih =>
    set k := u Q' tr
    cases hlu : tr.lookup k with
    | some y₀ =>
      have hy_mem : (k, y₀) ∈ tr := mem_of_lookup_eq_some hlu
      have hno' : ¬ HasPureCollision ((k, y₀) :: tr) := by
        rw [hasPureCollision_cons_iff]
        rintro (hc | ⟨kv, hkv, hne, heq⟩)
        · exact hno hc
        · exact hno ⟨kv, hkv, (k, y₀), hy_mem, hne, heq⟩
      have heq_map :
          ((uniformOfFintype (Words (Q' + 1))).map fun w =>
              decide (HasPureCollision (byteRun u (Q' + 1) tr w))) =
          (uniformOfFintype (Words Q')).map fun w' =>
            decide (HasPureCollision (byteRun u Q' ((k, y₀) :: tr) w')) := by
        show ((uniformOfFintype (Words (Q' + 1))).bind fun w =>
            PMF.pure (decide (HasPureCollision (byteRun u (Q' + 1) tr w)))) = _
        simp only [byteRun, k, hlu, Option.getD_some]
        rw [uniform_words_succ (fun _ w' => PMF.pure (decide (HasPureCollision (byteRun u Q' ((k, y₀) :: tr) w'))))]
        simp only [PMF.bind_const]
        rfl
      rw [heq_map]
      refine (ih ((k, y₀) :: tr) hno').trans ?_
      simp only [List.length_cons]
      apply div_le_div_of_nonneg_right _ hrad
      push_cast; nlinarith
    | none =>
      have hsplit :
          ((uniformOfFintype (Words (Q' + 1))).map fun w =>
              decide (HasPureCollision (byteRun u (Q' + 1) tr w))) =
          (uniformOfFintype Digest).bind fun d =>
            (uniformOfFintype (Words Q')).map fun w' =>
              decide (HasPureCollision (byteRun u Q' ((k, d) :: tr) w')) := by
        show ((uniformOfFintype (Words (Q' + 1))).bind fun w =>
            PMF.pure (decide (HasPureCollision (byteRun u (Q' + 1) tr w)))) = _
        simp only [byteRun, k, hlu, Option.getD_none]
        rw [uniform_words_succ (fun d w' => PMF.pure (decide (HasPureCollision (byteRun u Q' ((k, d) :: tr) w'))))]
        rfl
      rw [hsplit]
      have hstep0 : ∀ d : Digest, d ∉ tr.map Prod.snd →
          yes ((uniformOfFintype (Words Q')).map fun w' =>
              decide (HasPureCollision (byteRun u Q' ((k, d) :: tr) w'))) ≤
            ((Q' : ℝ) * (2 * ((tr.length + 1 : ℕ) : ℝ) + (Q' : ℝ))) / (radix : ℝ) := by
        intro d hd
        have hno' : ¬ HasPureCollision ((k, d) :: tr) := by
          rw [hasPureCollision_cons_iff]
          rintro (hc | ⟨kv, hkv, _, heq⟩)
          · exact hno hc
          · exact hd (List.mem_map.mpr ⟨kv, hkv, heq⟩)
        simpa [List.length_cons] using ih ((k, d) :: tr) hno'
      refine (yes_bind_uniform_le_chance_add (fun d : Digest => d ∈ tr.map Prod.snd) _ _
        (div_nonneg (by positivity) hrad) hstep0).trans ?_
      have hch : chance (uniformOfFintype Digest) (fun d => d ∈ tr.map Prod.snd) ≤
          (tr.length : ℝ) / (radix : ℝ) := by
        rw [chance_uniform_eq, Fintype.card_fin]
        have hcard : (Finset.univ.filter (fun d : Digest => d ∈ tr.map Prod.snd)).card ≤
            (tr.map Prod.snd).length :=
          (Finset.card_le_card fun d hd => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hd ⊢; exact hd).trans
            (List.toFinset_card_le _)
        rw [List.length_map] at hcard
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hrad
      have halg : (tr.length : ℝ) / (radix : ℝ) +
          ((Q' : ℝ) * (2 * ((tr.length + 1 : ℕ) : ℝ) + (Q' : ℝ))) / (radix : ℝ) ≤
          (((Q' + 1 : ℕ) : ℝ) * (2 * (tr.length : ℝ) + ((Q' + 1 : ℕ) : ℝ))) / (radix : ℝ) := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hrad
        push_cast; nlinarith
      linarith [hch, halg]

theorem prob_pureCollision_le (u : Exchange.User) (Q : ℕ) :
    (prob (V2.Sound.event fun w : Words Q => HasPureCollision (byteRun u Q [] w)) : ℝ) ≤
      (Q : ℝ) ^ 2 / (radix : ℝ) := by
  rw [prob_eq_chance, ← yes_map_bool_eq_chance]
  have hno : ¬ HasPureCollision ([] : Exchange.Trace) := by
    rintro ⟨_, h, _⟩; cases h
  have h := prob_pureCollision_aux u Q [] hno
  simpa [sq] using h

#print axioms coupledInteract_eq_simTape_exec
#print axioms execSim_tr_pure_eq_byteRun
#print axioms execSim_invariants
#print axioms prob_pureCollision_le

end V2.SimSound
