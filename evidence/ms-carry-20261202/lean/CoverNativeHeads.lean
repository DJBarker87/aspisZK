import CoverAddressPath
import ComposeReplayXc

/-! Native realization of the two head addresses. The precommit answer and
public anchor answer are arbitrary answer-branch choices. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open PTOP PTOP.ComposeFactor33P PTOP.ComposeInstance44P PTOP.ComposeReplayX
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local irreducible] streamCode saltsCode material33 readSet ComposeP.addresses
attribute [local irreducible] guarded33 honestCallGuarded21 withCoins50 Finset.univ

theorem readSet_head {O : Type} (n : Nat) (ra : Occurrence33 × Bytes)
    (k : State → Code33 O) : ra.2 ∈ readSet (n+1) (.ask ra k) := by
  rw [readSet_ask]
  exact Finset.mem_insert_self _ _

theorem readSet_tail {O : Type} (n : Nat) (ra : Occurrence33 × Bytes)
    (k : State → Code33 O) (v : State) : readSet n (k v) ⊆ readSet (n+1) (.ask ra k) := by
  intro q hq
  rw [readSet_ask]
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,hq⟩)

/-- Reach the binding after a symbolic successful mask stream. -/
theorem symbolic_binding_address (nMask nD nSalt a : Nat)
    (bound : 2*nMask < 2^64) (enc : Encoder480) (w : Witness)
    (c : Context) (sec : Secrets) (store : Store) :
    (bindingFrame c).address ∈ readSet (2*nMask+3)
      (V1Close.symbolicMaterial nMask nD nSalt a enc w c sec store) := by
  obtain ⟨om,hm,hmSome⟩ := V1Close.initial_stream_path false (answerAt [zero44] 0) nMask bound
  obtain ⟨ms,hms⟩ := Option.isSome_iff_exists.mp hmSome
  have count : 2*nMask+3 = 1+(2*nMask+2) := by omega
  rw [count]
  unfold V1Close.symbolicMaterial
  apply readSet_bind_cont (ask_one_path44 a .maskSeed _) _ (2*nMask+2)
  apply readSet_bind_cont (PPath_mark44 a .maskStream hm 0) _ 2
  simp only [hms]
  apply readSet_bind_left
  change _ ∈ readSet 2 (.ask _ _)
  apply readSet_tail 1 _ _ zero44
  exact readSet_head 0 _ _

/-- The precommit is read even when the nonce is already reserved. -/
theorem prelude_precommit_address (a : Nat) (st : Statement) (w : Witness)
    (coins : Coins) (enc : Encoder480) (available : Fin 16 → Bool) (store : Store)
    (sec : Secrets) (hsec : getSecrets coins available = .ok sec) (pv : State) :
    (ExtraFrame.precommit st.pub.pubBytes st.variant pv sec.nonce).address ∈
      readSet 2 (prelude33 a st w coins enc available store) := by
  unfold prelude33
  rw [hsec]
  change _ ∈ readSet 2 (.ask _ _)
  apply readSet_tail 1 _ _ pv
  exact readSet_head 0 _ _

/-- No guard, tree, arithmetic or publication execution is needed to reach
this binding: the sole freshness condition is the actual reservation test. -/
theorem prelude_binding_address (a : Nat) (st : Statement) (w : Witness)
    (coins : Coins) (enc : Encoder480) (available : Fin 16 → Bool) (store : Store)
    (sec : Secrets) (hsec : getSecrets coins available = .ok sec)
    (fresh : ¬ ∃ old ∈ store, old.2 = sec.nonce) (pv pre : State) :
    (ExtraFrame.attemptBinding pre pv sec.nonce).address ∈
      readSet (2*21345+5) (prelude33 a st w coins enc available store) := by
  have hr : reserve pv sec.nonce store = some (store ++ [(pv,sec.nonce)]) := by
    simp only [reserve, if_neg fresh]
  unfold prelude33
  rw [hsec]
  rw [show 2*21345+5 = 1+(1+(2*21345+3)) by omega]
  apply readSet_bind_cont
    (PPath_mark44 a .statement (PPath_askAll44 [_] Program.done [pv] rfl (PPath.done _)) 0)
    _ (1+(2*21345+3))
  apply readSet_bind_cont
    (PPath_mark44 a .precommit (PPath_askAll44 [_] Program.done [pre] rfl (PPath.done _)) 0)
    _ (2*21345+3)
  simp only [answerAt, List.getElem?_cons_zero, Option.getD_some, hr]
  apply readSet_bind_left
  rw [V1Close.material_symbolic]
  exact symbolic_binding_address 21345 4096 (2^18) a (by norm_num) enc w
    ⟨pv,pre,sec.nonce⟩ sec _

/-- Lift a first-attempt prelude prefix through all recording/continuation
wrappers, without expanding any suffix. -/
theorem first_prelude_subset {C D : Type} (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (n : Nat) :
    let d := attemptData7 (backbone21 s).data 0 store
    readSet n (prelude33 0 ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store) ⊆
      readSet n (guarded33 s store) := by
  intro d q hq
  unfold guarded33
  rw [if_pos hpre]
  change q ∈ readSet n (bind (record33 (attempt33 s 0 store)) _)
  apply readSet_bind_left
  rw [readSet_record]
  unfold attempt33
  apply readSet_bind_left
  rw [readSet_record]
  exact hq

/-- Convert an explicit native prefix to the native all-coins carrier. -/
theorem prefix_mem_AD {C D : Type} (s : CallInputs21 C D) (store : Store) (pc : PC50)
    (q : Bytes) (n : Nat) (bound : n ≤ 28423216)
    (mem : q ∈ readSet n (guarded33 (withCoins50 s pc) store)) : q ∈ AD57 s store := by
  have h := readSet_mono (guarded33 (withCoins50 s pc) store) (m := n) (n := 28423216) bound mem
  unfold readSet at h
  rw [erase_guarded33, PTOP.ComposeStaged32P.guarded_fallback32] at h
  unfold AD57 ADrest57
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨pc,Finset.mem_univ _,h⟩)

/-- Both replay head addresses occur on native branches. This is conditional
only on the actual first attempt's precheck, entropy and reservation. -/
theorem native_head_addresses {C D : Type} (s : CallInputs21 C D) (store : Store) (pc : PC50)
    (hpre : publicPrecheck21 (withCoins50 s pc) = true) (sec : Secrets)
    (hsec : getSecrets ((withCoins50 s pc).data 0).coins ((withCoins50 s pc).data 0).available = .ok sec)
    (fresh : ¬ ∃ old ∈ store, old.2 = sec.nonce) (pv : State) (tr : Block33 → Nat → State) :
    ∀ z ∈ headReadsX s.publicInput s.variant pv sec.nonce tr, z.1 ∈ AD57 s store := by
  intro z hz
  simp only [headReadsX, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl
  · apply prefix_mem_AD s store pc _ 2 (by omega)
    apply first_prelude_subset _ store hpre 2
    dsimp only [attemptData7, backbone21]
    rw [(withCoins_public50 s pc).1, (withCoins_public50 s pc).2]
    exact prelude_precommit_address 0 _ _ _ _ _ store sec hsec pv
  · apply prefix_mem_AD s store pc _ (2*21345+5) (by omega)
    apply first_prelude_subset _ store hpre (2*21345+5)
    dsimp only [attemptData7, backbone21]
    rw [(withCoins_public50 s pc).1, (withCoins_public50 s pc).2]
    exact prelude_binding_address 0 _ _ _ _ _ store sec hsec fresh pv (tr .precommit 0)

end ManySpend.Cover
end
#print axioms ManySpend.Cover.symbolic_binding_address
#print axioms ManySpend.Cover.prelude_precommit_address
#print axioms ManySpend.Cover.prelude_binding_address
#print axioms ManySpend.Cover.first_prelude_subset
#print axioms ManySpend.Cover.prefix_mem_AD
#print axioms ManySpend.Cover.native_head_addresses
