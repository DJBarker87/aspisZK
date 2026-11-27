import AspisPrivacyCertificate63_65ac

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- A coin origin is tied to a reached attempt and the actual entropy-fill
index. This excludes unused attempts and accidental equal-valued fills. -/
def LiveCoinValue65 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (w : State) (cn : CoinCoord50) : Prop :=
  ∃ target sec, Reached35 H s 8 0 store cn.1.val target ∧
    getSecrets (s.data cn.1.val).coins (s.data cn.1.val).available = .ok sec ∧
    match cn.2 with
    | .nonce => w = sec.nonce
    | .root i => secretFill65 (s.data cn.1.val).coins (s.data cn.1.val).available = some i ∧ w = sec.root
    | .saltSeed i => secretFill65 (s.data cn.1.val).coins (s.data cn.1.val).available = some i ∧ w = sec.saltSeed

/-- Exact role/fill source for each secret-field operand of a reached attempt.
All ADDED antecedents are local source inputs; no collision assumption. -/
theorem live_coin_exists65 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (k : Nat) (range_added : k < 8) (target : Store) (sec : Secrets) (w : State)
    (reached_added : Reached35 H s 8 0 store k target)
    (success_added : getSecrets (s.data k).coins (s.data k).available = .ok sec)
    (field_added : w = sec.nonce ∨ w = sec.root ∨ w = sec.saltSeed) :
    ∃ cn, LiveCoinValue65 H s store w cn := by
  obtain ⟨i,fill,_,_,_⟩ := getSecrets_exact_fill65 _ _ sec success_added
  rcases field_added with hn | hr | hs
  · exact ⟨(⟨k,range_added⟩,.nonce),target,sec,reached_added,success_added,hn⟩
  · exact ⟨(⟨k,range_added⟩,.root i),target,sec,reached_added,success_added,fill,hr⟩
  · exact ⟨(⟨k,range_added⟩,.saltSeed i),target,sec,reached_added,success_added,fill,hs⟩

/-- Recover the actual product coordinate from a role/fill witness.
The ADDED live_added input is supplied by native read provenance. -/
theorem live_coin_coordinate65 {C D : Type} (H : Hash) (s0 : CallInputs21 C D) (store : Store)
    (u : J57 → State) (w : State) (cn : CoinCoord50)
    (live_added : LiveCoinValue65 H (withCoins50 s0 (jointCoins62 u)) store w cn) :
    u (.inr cn) = w := by
  rcases cn with ⟨k,field⟩
  obtain ⟨target,sec,reached,success,role⟩ := live_added
  have fields := getSecrets_exact_fill65 _ _ sec success
  obtain ⟨i,fill,hn,hr,hs⟩ := fields
  rw [withCoins_coins_nat50 s0 (jointCoins62 u) k.val k.isLt] at hn hr hs
  cases f : field with
  | nonce =>
    simp only [f] at role
    simpa only [coinsOf50,jointCoins62,f] using (role.trans hn).symm
  | root j =>
    simp only [f] at role
    have same : i = j := Option.some.inj (fill.symm.trans role.1)
    subst j
    simpa only [coinsOf50,jointCoins62,f] using (role.2.trans hr).symm
  | saltSeed j =>
    simp only [f] at role
    have same : i = j := Option.some.inj (fill.symm.trans role.1)
    subst j
    simpa only [coinsOf50,jointCoins62,f] using (role.2.trans hs).symm

#print axioms live_coin_exists65
#print axioms live_coin_coordinate65
end PTOP.AspisPrivacyCertificate62
