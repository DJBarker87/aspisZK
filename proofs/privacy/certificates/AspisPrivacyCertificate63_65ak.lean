import AspisPrivacyCertificate63_65aj

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

section
variable {A O : Type} [Fintype A]
/-- Physical consumption flags of the direct reader are exactly the native
position events' first-touch flags. The named antecedents are the retained
local encoding, shared-table, support, cache and execution relations. -/
theorem trace_posRun65 (S2 : Finset A) (e2 : Bytes → A) (D : Finset Bytes) (pub : Bytes) (H : Bytes → State)
    (inj2 : ∀ b ∈ D, ∀ b' ∈ D, e2 b = e2 b' → b = b')
    (mem2 : ∀ b ∈ D, (e2 b ∈ S2 ↔ b = pub)) (sigma2 : ↥S2 → State)
    (hs : ∀ b ∈ D, ∀ (h2 : e2 b ∈ S2), sigma2 ⟨e2 b, h2⟩ = H b) (U : Nat → State) :
    ∀ (n j : Nat) (p : Code33 O) (own : AspisV8PairedCommitment.Table Bytes State) (c : Cache A State)
      (r : Res38 A O),
      ComposeP.addresses n (erase33 p) ⊆ D → (∀ b ∈ D, own b = c (e2 b)) →
      (own pub = none ∨ own pub = some (H pub)) →
      posRun38 S2 e2 sigma2 n p c (fun t : Fin n => U (j + t.val)) = some r →
      (AspisRR.Round147.trace (fun b => b = pub) H U
        (toCode58 (erase33 p)) own j).map Prod.snd = r.evs.map Ev38.first := by
  intro n
  induction n with
  | zero =>
    intro j p own c r hD hR hp h
    cases p with
    | done o =>
      simp only [posRun38, Option.some.injEq] at h
      subst h
      simp [toCode58, erase33, AspisRR.Round147.trace]
    | ask ra k => simp [posRun38] at h
  | succ n ih =>
    intro j p own c r hD hR hp h
    cases p with
    | done o =>
      simp only [posRun38, Option.some.injEq] at h
      subst h
      simp [toCode58, erase33, AspisRR.Round147.trace]
    | ask ra k =>
      obtain ⟨r', hr', rfl⟩ := pos_ask_some38 S2 e2 sigma2 h
      have haD : ra.2 ∈ D := hD (by simp [ComposeP.addresses, erase33])
      have hk : ∀ x, ComposeP.addresses n (erase33 (k x)) ⊆ D := fun x y hy =>
        hD (by simp only [ComposeP.addresses, erase33, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
               exact Or.inr ⟨x, hy⟩)
      have ht : Fin.tail (fun t : Fin (n+1) => U (j + t.val)) = (fun t : Fin n => U ((j+1) + t.val)) := by
        funext t; simp only [Fin.tail, Fin.val_succ]; congr 1; omega
      have h0 : (fun t : Fin (n+1) => U (j + t.val)) 0 = U j := by simp
      rw [ht] at hr'
      simp only [Fin.val_zero, Nat.add_zero] at hr'
      have hcacheR := hR ra.2 haD
      simp only [toCode58, erase33]
      simp only [AspisRR.Round147.trace, Bool.false_eq_true, ↓reduceIte]
      cases hown : own ra.2 with
      | some x =>
        have hc : c (e2 ra.2) = some x := by rw [← hcacheR, hown]
        have hx : read33 S2 c sigma2 (e2 ra.2) (U j) = x := by
          unfold read33
          by_cases hpub : ra.2 = pub
          · have h2 : e2 ra.2 ∈ S2 := (mem2 ra.2 haD).2 hpub
            rw [dif_pos h2, hs ra.2 haD h2]
            subst hpub
            rcases hp with hp | hp
            · rw [hown] at hp; cases hp
            · rw [hown] at hp; exact (Option.some.inj hp).symm
          · have h2 : e2 ra.2 ∉ S2 := fun h => hpub ((mem2 ra.2 haD).1 h)
            rw [dif_neg h2, hc]; rfl
        rw [hx] at hr'
        have hupd : Function.update c (e2 ra.2) (some x) = c := by
          funext a'; by_cases ha : a' = e2 ra.2
          · subst ha; simp [hc]
          · simp [Function.update_of_ne ha]
        rw [hupd] at hr'
        have := ih (j+1) (k x) own c r' (hk x) hR hp hr'
        simp only [hown]
        simp only [List.map_cons, Prod.snd]
        rw [this]
        simp [cons38, hx, h0, hc]
      | none =>
        have hc : c (e2 ra.2) = none := by rw [← hcacheR, hown]
        set x : State := if ra.2 = pub then H ra.2 else U j with hxdef
        have hx : read33 S2 c sigma2 (e2 ra.2) (U j) = x := by
          unfold read33
          by_cases hpub : ra.2 = pub
          · have h2 : e2 ra.2 ∈ S2 := (mem2 ra.2 haD).2 hpub
            rw [dif_pos h2, hs ra.2 haD h2, hxdef, if_pos hpub]
          · have h2 : e2 ra.2 ∉ S2 := fun h => hpub ((mem2 ra.2 haD).1 h)
            rw [dif_neg h2, hc, hxdef, if_neg hpub]; rfl
        rw [hx] at hr'
        have hR' : ∀ b ∈ D, (AspisV8PairedCommitment.put own ra.2 x) b =
            (Function.update c (e2 ra.2) (some x)) (e2 b) := by
          intro b hb
          by_cases hba : b = ra.2
          · subst hba; simp [AspisV8PairedCommitment.put]
          · have n2 : e2 b ≠ e2 ra.2 := fun h => hba (inj2 b hb ra.2 haD h)
            simp [AspisV8PairedCommitment.put, hba, Function.update_of_ne n2, hR b hb]
        have hp' : (AspisV8PairedCommitment.put own ra.2 x) pub = none ∨
            (AspisV8PairedCommitment.put own ra.2 x) pub = some (H pub) := by
          by_cases hpub : ra.2 = pub
          · right; subst hpub; simp [AspisV8PairedCommitment.put, hxdef]
          · rcases hp with hp | hp
            · left; simp [AspisV8PairedCommitment.put, Ne.symm hpub, hp]
            · right; simp [AspisV8PairedCommitment.put, Ne.symm hpub, hp]
        have := ih (j+1) (k x) (AspisV8PairedCommitment.put own ra.2 x) (Function.update c (e2 ra.2) (some x)) r'
          (hk x) hR' hp' hr'
        have flag : decide (e2 ra.2 ∉ S2 ∧ c (e2 ra.2) = none) = decide (¬ra.2 = pub) := by
          simp only [hc, mem2 ra.2 haD, and_true]
        simp only [hown, List.map_cons, Prod.snd, cons38]
        rw [flag]
        apply congrArg₂ (List.cons : Bool → List Bool → List Bool)
        · by_cases shared_case : ra.2 = pub <;> simp [shared_case]
        · by_cases shared_case : ra.2 = pub <;> simpa [hxdef, shared_case] using this


end
#print axioms trace_posRun65
end PTOP.AspisPrivacyCertificate62
