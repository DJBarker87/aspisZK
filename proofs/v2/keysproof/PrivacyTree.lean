import keysproof.KeyTreePrf

/-!
# KEYSPROOF: transcript privacy with a key-tree wallet and HKDF-derived change-envelope salts

Generic theorem `privacy_with_tags`.  Given

* a transcript privacy bound `Close ((U K).bind G) sim ε0` for uniformly distributed wallet keys (this is
  what `real_wallet_privacy10` supplies, with `K = Keys h`, `ε0 = privacyLimitWithSeed`),
* the key tree of `KeyTreeModel.lean` with the HKDF assumption `HkdfPrf`,
* the identity-key derivation `dkAll` (`derive_identity_key_24` on the nk seeds) as a pseudorandom
  generator (the premise `dkprg`),
* change-envelope salts `salt24 = HKDF-Expand(tag_key, "aspis:v2:spent-tag" || input_commitment, 24)` for
  distinct input commitments,

the observable (transcript, salts) of the key-tree wallet is within `epsTree + εdk + epsPrf + ε0` of the
simulator's transcript paired with independent uniform 24-byte salts.  The uniform salts are what the
envelope games of `unlink/Assumptions.lean` take as input (`hkdfPrfReal` samples `salt24` uniformly).
-/

set_option linter.deprecated false

noncomputable section
namespace V2.KeysProof
open PMF V2.ZK

abbrev Tags (n : ℕ) := Fin n → Fin 24 → Fin 256

/-- first 24 bytes of each 32-byte block -/
def trunc24 {n : ℕ} (w : Fin n → B32) : Tags n := fun i j => w i ⟨j.val, by omega⟩

/-- Truncating independent uniform 32-byte strings to 24 bytes gives independent uniform 24-byte strings. -/
theorem uniform_trunc (n : ℕ) :
    (uniformOfFintype (Fin n → B32)).map trunc24 = uniformOfFintype (Tags n) := by
  let e : (Fin n → B32) ≃ Tags n × (Fin n → Fin 8 → Fin 256) :=
    { toFun := fun w => (trunc24 w, fun i j => w i ⟨24 + j.val, by omega⟩)
      invFun := fun p i k => if h : k.val < 24 then p.1 i ⟨k.val, h⟩ else p.2 i ⟨k.val - 24, by omega⟩
      left_inv := fun w => by
        funext i k
        by_cases h : k.val < 24
        · simp [trunc24, h]
        · simp only [h, dite_false]
          congr 1
          ext
          simp only
          omega
      right_inv := fun p => by
        refine Prod.ext ?_ ?_
        · funext i j
          simp [trunc24, j.isLt]
        · funext i j
          have : ¬ (24 + j.val < 24) := by omega
          simp [this] }
  have h1 : (uniformOfFintype (Fin n → B32)).bind (fun w => PMF.pure (trunc24 w)) =
      (uniformOfFintype (Tags n × (Fin n → Fin 8 → Fin 256))).bind (fun p => PMF.pure p.1) := by
    rw [← bind_uniform_equiv' e.symm]
    refine congrArg (PMF.bind _) (funext fun p => ?_)
    have : trunc24 (e.symm p) = p.1 := (congrArg Prod.fst (e.right_inv p))
    simp [this]
  show (uniformOfFintype (Fin n → B32)).bind (fun w => PMF.pure (trunc24 w)) = _
  rw [h1, ← uniform_prod_bind' (fun p => PMF.pure p.1)]
  simp


theorem tagInfo_inj {a b : Bytes} (h : tagInfo a = tagInfo b) : a = b := by
  unfold tagInfo at h
  exact List.append_cancel_left h

section Privacy
variable (H : Bytes → Bytes → B32) {α : Type} [Fintype α] [DecidableEq α] {K V : Type}
  [Fintype K] [Nonempty K] (l : α ⊕ Unit → Bytes) (dkAll : (α → B32) → K) (G : K → PMF V) {n : ℕ}
  (cm : V → Fin n → Bytes)

/-- tags of the change envelopes of the observed spends -/
def tagsOf (tk : B32) (v : V) : Tags n := fun i => tag24 H tk (cm v i)

/-- The observation of the key-tree wallet given the spend-branch seeds `s`: the transcript law at the
derived wallet keys, with the change-envelope salts computed from `tag_key = s (inr ())`. -/
def Psi (s : α ⊕ Unit → B32) : PMF (V × Tags n) :=
  (G (dkAll fun a => s (Sum.inl a))).map fun v => (v, tagsOf H cm (s (Sum.inr ())) v)

/-- real observation: uniform master, whole key tree -/
def realObs : PMF (V × Tags n) := (realLaw H l).bind fun sv => Psi H dkAll G cm sv.1

/-- simulated observation: the simulator's transcript with independent uniform salts -/
def simObs (sim : PMF V) : PMF (V × Tags n) :=
  sim.bind fun v => (uniformOfFintype (Tags n)).map fun u => (v, u)

/-- **Privacy with change-envelope salts.**  Premises, in order: `hk` the HKDF assumption; `linj` the
labels of the spend branch (address seeds, change seeds, tag key) are pairwise distinct; the budget
closures `clT`, `hA`, `hB`, `hC` (the reductions are paid for); `dkprg` the identity-key derivation is a
PRG on the nk seeds; `hcm` distinct spends have distinct input commitments; `hclose` the transcript
bound at uniform wallet keys. -/
theorem privacy_with_tags {W : Cls} {t : ℕ} {c : Fin 7 → ℕ} (hk : HkdfPrf W H)
    (linj : Function.Injective l) (cA cB cC : ℕ)
    (clT : TreeClosure H l W (t + cA) c)
    (hA : ∀ k ∈ W t (V × Tags n),
      (fun sv : Out (α ⊕ Unit) => (Psi H dkAll G cm sv.1).bind k) ∈ W (t + cA) (Out (α ⊕ Unit)))
    {εdk : ℝ}
    (dkprg : AdvLe (W (t + cB) K) ((uniformOfFintype (α → B32)).map dkAll) (uniformOfFintype K) εdk)
    (hB : ∀ k ∈ W t (V × Tags n),
      (fun x => ((uniformOfFintype B32).bind fun tk =>
          (G x).map fun v => (v, tagsOf H cm tk v)).bind k) ∈ W (t + cB) K)
    (hcm : ∀ x, ∀ v ∈ (G x).support, Function.Injective (cm v))
    (hC : ∀ v, ∀ k ∈ W t (V × Tags n),
      (fun w : Fin n → B32 => k (v, trunc24 w)) ∈ W (t + cC) (Fin n → B32))
    {sim : PMF V} {ε0 : ℝ}
    (hclose : Close ((uniformOfFintype K).bind G) sim ε0) :
    AdvLe (W t (V × Tags n)) (realObs H l dkAll G cm) (simObs sim)
      (epsTree (t + cA) c (Fintype.card (α ⊕ Unit)) + εdk + epsPrf (t + cC) n + ε0) := by
  classical
  let D : K → PMF (V × Tags n) := fun x =>
    (uniformOfFintype B32).bind fun tk => (G x).map fun v => (v, tagsOf H cm tk v)
  let J1 : PMF (V × Tags n) := (idealLaw (ι := α ⊕ Unit)).bind fun sv => Psi H dkAll G cm sv.1
  let J2 : PMF (V × Tags n) := (uniformOfFintype K).bind D
  let J3 : PMF (V × Tags n) := (uniformOfFintype K).bind fun x => (G x).bind fun v =>
    (uniformOfFintype (Fin n → B32)).map fun w => (v, trunc24 w)
  let J4 : PMF (V × Tags n) := (uniformOfFintype K).bind fun x => (G x).bind fun v =>
    (uniformOfFintype (Tags n)).map fun u => (v, u)
  -- step 1: HKDF tree
  have a1 : AdvLe (W t (V × Tags n)) (realObs H l dkAll G cm) J1
      (epsTree (t + cA) c (Fintype.card (α ⊕ Unit))) := by
    have ht := tree_indist H l hk linj clT
    exact AdvLe.bind (T := W t (V × Tags n)) (T' := W (t + cA) (Out (α ⊕ Unit)))
      (p := realLaw H l) (q := idealLaw (ι := α ⊕ Unit))
      (fun sv : Out (α ⊕ Unit) => Psi H dkAll G cm sv.1) hA ht
  -- step 2: seeds to wallet keys
  have e1 : J1 = ((uniformOfFintype (α → B32)).map dkAll).bind D := by
    let e : (α ⊕ Unit → B32) ≃ (α → B32) × B32 :=
      { toFun := fun s => (fun a => s (Sum.inl a), s (Sum.inr ()))
        invFun := fun p => Sum.elim p.1 (fun _ => p.2)
        left_inv := fun s => by funext x; cases x <;> rfl
        right_inv := fun p => rfl }
    have h0 : J1 = (uniformOfFintype (α ⊕ Unit → B32)).bind (Psi H dkAll G cm) := by
      show ((uniformOfFintype (α ⊕ Unit → B32)).bind fun s =>
          (uniformOfFintype (Bool → B32)).map fun v => (s, v)).bind _ = _
      rw [PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun s => ?_)
      rw [PMF.bind_map]
      show (uniformOfFintype (Bool → B32)).bind (fun _ => Psi H dkAll G cm s) = _
      exact PMF.bind_const _ _
    rw [h0, ← bind_uniform_equiv' e.symm, ← uniform_prod_bind', PMF.bind_map]
    rfl
  have a2 : AdvLe (W t (V × Tags n)) J1 J2 εdk := by
    rw [e1]; exact AdvLe.bind D hB dkprg
  -- step 3: the salts
  have e2 : J2 = (uniformOfFintype K).bind fun x => (G x).bind fun v =>
      (uniformOfFintype B32).map fun tk => (v, tagsOf H cm tk v) := by
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    show (uniformOfFintype B32).bind (fun tk => (G x).bind fun v => PMF.pure (v, tagsOf H cm tk v)) = _
    rw [PMF.bind_comm]
    rfl
  have a3 : AdvLe (W t (V × Tags n)) J2 J3 (epsPrf (t + cC) n) := by
    rw [e2]
    refine AdvLe.bind_support _ _ _ (epsPrf_nonneg _ _) (fun x _ => ?_)
    refine AdvLe.bind_support _ _ _ (epsPrf_nonneg _ _) (fun v hv => ?_)
    have linj' : Function.Injective (fun i : Fin n => tagInfo (cm v i)) :=
      fun a b hab => hcm x v hv (tagInfo_inj hab)
    have h := AdvLe.bind (T := W t (V × Tags n)) (fun w : Fin n → B32 => PMF.pure (v, trunc24 w))
      (fun k hk => by simpa [PMF.pure_bind] using hC v k hk)
      (hk.prfN (Fin n) (fun i => tagInfo (cm v i)) linj' (t + cC))
    rw [Fintype.card_fin] at h
    have hreal : (uniformOfFintype B32).map (fun tk => (v, tagsOf H cm tk v)) =
        ((uniformOfFintype B32).map fun k i => exp H k (tagInfo (cm v i))).bind
          (fun w => PMF.pure (v, trunc24 w)) := by
      rw [PMF.bind_map]; rfl
    have hideal : (uniformOfFintype (Fin n → B32)).map (fun w => (v, trunc24 w)) =
        (uniformOfFintype (Fin n → B32)).bind (fun w => PMF.pure (v, trunc24 w)) := rfl
    rw [hreal, hideal]
    exact h
  have e3 : J3 = J4 := by
    refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun v => ?_))
    rw [← uniform_trunc n]
    rw [PMF.map_comp]
    rfl
  -- step 4: transcript privacy
  have a4 : AdvLe (W t (V × Tags n)) J4 (simObs sim) ε0 := by
    have e4 : J4 = ((uniformOfFintype K).bind G).bind fun v =>
        (uniformOfFintype (Tags n)).map fun u => (v, u) := by
      rw [PMF.bind_bind]
    show AdvLe _ J4 (sim.bind _) ε0
    rw [e4]
    exact AdvLe.bind (T' := Set.univ) _ (fun _ _ => Set.mem_univ _) (advLe_of_close Set.univ hclose)
  rw [e3] at a3
  exact (((a1.trans a2).trans a3).trans a4)

end Privacy

#print axioms privacy_with_tags

end V2.KeysProof
