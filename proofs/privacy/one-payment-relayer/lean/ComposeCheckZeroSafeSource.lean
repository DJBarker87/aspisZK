import ComposeCheckZeroSafeTape

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open PrivacyGame PrivacyGame.Chain
open ComposeFactor33P ComposeFactor38P ComposeCollision30P ComposeArithmetic25P
open ComposeWidths35P ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- A safe final cache supplies zero even at unqueried excluded addresses. -/
theorem safe_hash_forced {Addr O : Type} [Fintype Addr]
    (S : Finset Addr) (ad : Bytes → Addr) (sigma : ↥S → State)
    (key : Addr → Option WholeKind30) (used : Finset State) (r : Res38 Addr O)
    (hc : SafeCheckCache S sigma key zero used r.cache)
    (hs : ∀ a : ↥S, sigma a = zero) (b : Bytes) (hk : key (ad b) = none) :
    hashOf38 S ad sigma r b = zero := by
  unfold hashOf38
  cases hv : r.cache (ad b) with
  | some v => exact hc.forced (ad b) v hk hv
  | none =>
    simp only [Option.getD_none]
    split
    · exact hs _
    · rfl

theorem source_statement_key_none {C D : Type} (s : CallInputs21 C D) (store : Store)
    (guard : sourcePublicCheck s.publicInput = true) :
    kfn38 s store (sourceAnchor35 s store) = none := by
  have hp := (public_guard35 s.publicInput guard).1
  have shape := extra_shape35 s.publicInput guard (ExtraFrame.statement s.publicInput.pubBytes) rfl
  change Shape35 s.publicInput.pubBytes.length .statement s.publicInput.pubBytes at shape
  change wholeKind35 (kindOf35 s.publicInput.pubBytes.length s.publicInput.pubBytes) = none
  rw [kindOf_eq35 _ _ .statement hp shape]
  rfl

theorem source_expansion_key_none {C D : Type} (s : CallInputs21 C D) (store : Store)
    (guard : sourcePublicCheck s.publicInput = true) (src : Bool) (seed : State) (counter : Nat) :
    kfn38 s store (enc38 s store (ExtraFrame.expand src seed counter).address) = none := by
  have hp := (public_guard35 s.publicInput guard).1
  have shape := extra_shape35 s.publicInput guard (ExtraFrame.expand src seed counter) trivial
  by_cases hm : (ExtraFrame.expand src seed counter).address ∈ sourceAddresses35 s store
  · unfold enc38 ComposeP.recode
    rw [dif_pos hm]
    change wholeKind35 (kindOf35 s.publicInput.pubBytes.length (ExtraFrame.expand src seed counter).address) = none
    rw [kindOf_eq35 _ _ (extraKind35 (ExtraFrame.expand src seed counter)) hp shape]
    cases src <;> rfl
  · have he : enc38 s store (ExtraFrame.expand src seed counter).address = sourceAnchor35 s store := by
      simp only [enc38,ComposeP.recode,dif_neg hm]
    rw [he]
    exact source_statement_key_none s store guard

/-- A displayed native source oracle with a successful-sampler policy and
no charged whole-answer collision. Its full guarded result is retained,
including whichever helper outcome it has BEFORE suffix programming. -/
theorem exists_safe_source_hash {C D : Type} (s : CallInputs21 C D) (store : Store)
    (guard : sourcePublicCheck s.publicInput = true) :
    ∃ (H : Hash) (used : Finset State) (r : Res38 (AdS38 s store) CallResult21),
      used.card ≤ 28423216 ∧
      SafeCheckCache (sourceShared35 s store) (fun _ => zero) (kfn38 s store) zero used r.cache ∧
      (eval (nativeLabelHash36s H) (guarded33 s store)) = (r.evs.map (fun e => (e.ra,e.val)),r.out) ∧
      ¬ CollEv38 (kfn38 s store) r.evs ∧
      (∀ src seed k, H (ExtraFrame.expand src seed k).address = zero) := by
  let S := sourceShared35 s store
  let ad := enc38 s store
  let sigma : ↥S → State := fun _ => zero
  let key := kfn38 s store
  have hs : ∀ a (ha : a ∈ S), key a = none ∧ sigma ⟨a,ha⟩ = zero := by
    intro a ha
    have he : a = sourceAnchor35 s store := Finset.mem_singleton.mp ha
    subst a
    exact ⟨source_statement_key_none s store guard,rfl⟩
  have empty : SafeCheckCache S sigma key zero ∅ (fun _ => none) := by
    constructor <;> intro a
    · intro ha v hv; cases hv
    · intro v hk hv; cases hv
    · intro v hk hv; cases hv
    · intro b v hka hkb ha hb; cases ha
  have room : (∅ : Finset State).card + 28423216 < Fintype.card State := by
    rw [show Fintype.card State = 256^32 from ComposeStop45P.card_state45]
    norm_num
  obtain ⟨u,hu⟩ := exists_safe_position_tape S ad sigma key zero hs 28423216 (guarded33 s store) ∅ (fun _ => none) room empty
  obtain ⟨r,hr⟩ := pos_total38 (s := s) (store := store) (sigma := sigma) u
  obtain ⟨used,hcount,hcache⟩ := hu r hr
  let U : Nat → State := fun j => if h : j < 28423216 then u ⟨j,h⟩ else zero
  have hfun : (fun j : Fin 28423216 => U (0+j)) = u := by funext j; simp only [U,zero_add,dif_pos j.isLt]
  have hpos := pos_run38 S ad sigma U 28423216 0 (guarded33 s store) (fun _ => none)
  rw [hfun] at hpos
  have hrun : run38 S ad (fun i _ => U i) sigma 28423216 0 (guarded33 s store) (fun _ => none) = some r := hpos.symm.trans hr
  let H := hashOf38 S ad sigma r
  refine ⟨H,used,r,?_,hcache,?_,?_,?_⟩
  · simpa only [Finset.card_empty,zero_add] using hcount
  · exact eval_hashOf38 S ad (fun i _ => U i) sigma 28423216 0 (guarded33 s store) (fun _ => none) r empty.shared hrun
  · exact position_no_collision S ad sigma key zero 28423216 (guarded33 s store) (fun _ => none) u r hr empty.shared used hcache
  · intro src seed k
    exact safe_hash_forced S ad sigma key used r hcache (fun _ => rfl) _
      (source_expansion_key_none s store guard src seed k)

#print axioms safe_hash_forced
#print axioms source_statement_key_none
#print axioms source_expansion_key_none
#print axioms exists_safe_source_hash
end PTOP.ComposeCheckZero
end
