import AspisPrivacyCertificate63_69gw
import AspisPrivacyCertificate63_65af
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
/-- Every actual prelude read with a coin-designated byte kind has its
original address-specific coin source. All entropy/fill/provenance suppliers
are internal. ADDED inputs are the actual reached read, window and kind test. -/
theorem prelude_coin_window_origin69 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (guard_added : sourcePublicCheck s.publicInput = true) (k : Fin 8) (target : Store)
    (reached_added : Reached35 H s 8 0 store k.val target) (a : Bytes) (v : State)
    (read_added : (a,v) ∈ (eval H
      (preludeProgram14m (attemptData7 (backbone21 s).data k.val target) s.publicInput)).1)
    (w : State) (window_added : w ∈ windows56 s.publicInput.pubBytes.length a)
    (coin_kind_added : kindCoinRole65 (kindOf35 s.publicInput.pubBytes.length a) ≠ none) :
    ∃ cn, CoinReadOrigin65 H s store a w cn := by
  obtain ⟨f,member_added,address_added,_⟩ := prelude_log_mem50 H
    (attemptData7 (backbone21 s).data k.val target) s.publicInput a v read_added
  have public_added : PublicOperands35 s.publicInput f :=
    prelude_trace_public50 ⟨s.publicInput,(attemptData7 (backbone21 s).data k.val target).variant⟩
      _ _ _ _ _ _ f member_added
  subst address_added
  have kind_added : kindCoinRole65 (extraKind35 f) ≠ none := by
    rw [← kindOf_eq35 _ _ _ (public_guard35 s.publicInput guard_added).1
      (extra_shape35 s.publicInput guard_added f public_added)]
    exact coin_kind_added
  have designated_added := windows_elim50 s.publicInput guard_added f public_added w
    ((windows56_iff_windows50 s.publicInput guard_added f public_added w).mp window_added)
  cases entropy_added : getSecrets (s.data k.val).coins (s.data k.val).available with
  | error os =>
    have entropy'_added : getSecrets (attemptData7 (backbone21 s).data k.val target).coins
        (attemptData7 (backbone21 s).data k.val target).available = .error os := entropy_added
    simp only [prelude,entropy'_added] at member_added
    simp at member_added
  | ok sec =>
    have provenance_added := prelude_prov50
      ⟨s.publicInput,(attemptData7 (backbone21 s).data k.val target).variant⟩ _ _ H _ _ _
      sec entropy_added f member_added
    obtain ⟨i,fill_added,_,_,_⟩ := getSecrets_exact_fill65 _ _ sec entropy_added
    have make_added (role : SecretRole65) (role_added : frameCoinRole65 f = some role)
        (value_added : w = roleValue65 sec role) :
        ∃ cn, CoinReadOrigin65 H s store f.address w cn := by
      exact ⟨(k,roleField65 role i),CoinReadOrigin65.prelude
        ⟨target,sec,f,role,i,reached_added,entropy_added,fill_added,member_added,rfl,role_added,rfl,value_added⟩⟩
    cases f with
    | statement p => simp [designated50] at designated_added
    | precommit p variant digest nonce =>
      simp only [designated50,Option.some.injEq] at designated_added
      simp only [ProvOK50] at provenance_added
      exact make_added .nonce rfl (designated_added.symm.trans provenance_added)
    | maskSeed binding digest nonce root =>
      simp only [designated50,Option.some.injEq] at designated_added
      simp only [ProvOK50] at provenance_added
      exact make_added .root rfl (designated_added.symm.trans provenance_added)
    | sourceSeed binding digest nonce root =>
      simp only [designated50,Option.some.injEq] at designated_added
      simp only [ProvOK50] at provenance_added
      exact make_added .root rfl (designated_added.symm.trans provenance_added)
    | attemptBinding binding digest nonce =>
      simp only [designated50,Option.some.injEq] at designated_added
      simp only [ProvOK50] at provenance_added
      exact make_added .nonce rfl (designated_added.symm.trans provenance_added)
    | salt binding nonce tag index seed =>
      simp only [designated50,Option.some.injEq] at designated_added
      simp only [ProvOK50] at provenance_added
      exact make_added .saltSeed rfl (designated_added.symm.trans provenance_added)
    | dSeed binding source => exact False.elim (kind_added rfl)
    | expand source seed counter => cases source <;> exact False.elim (kind_added rfl)
#print axioms prelude_coin_window_origin69
end PTOP.AspisPrivacyCertificate62
