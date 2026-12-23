import SecretExit
noncomputable section
namespace V2.ClientProof.Seeded
open Aeneas Aeneas.Std AspisV2Client
open V2.ClientProof.Interval (Seed)
open Construction (blank array_eq_u8_iff)
set_option autoImplicit false
set_option maxRecDepth 4096

abbrev CWrap := AspisV2Client.zeroize.Zeroizing Seed
abbrev PWrap := _root_.zeroize.Zeroizing Seed
abbrev CSecrets := AspisV2Client.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets
abbrev PSecrets := AspisV2Prover.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets

def readC : CWrap → Result Seed :=
  AspisV2Client.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
    (AspisV2Client.Array.Insts.ZeroizeZeroize 32#usize
      (AspisV2Client.zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))

def readP : PWrap → Result Seed :=
  _root_.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
    (AspisV2Prover.Array.Insts.ZeroizeZeroize 32#usize
      (AspisV2Prover.zeroize.Zeroize.Blanket AspisV2Prover.U8.Insts.ZeroizeDefaultIsZeroes))

/-- zeroize 1.8.1, src/lib.rs lines 630 and 665. The two opaque wrapper
types need no common representation. -/
def ZeroizingNewTransparent : Prop :=
  ∀ x : Seed, (∃ c, wrapC x = .ok c ∧ readC c = .ok x) ∧
             (∃ p, wrapP x = .ok p ∧ readP p = .ok x)

def sameSecrets (x : Inputs) (c : CSecrets) (p : PSecrets) :=
  c.mask_nonce = x.2.1 ∧ p.mask_nonce = x.2.1 ∧
  readC c.field_mask_entropy = .ok x.2.2.2.2.1 ∧ readP p.field_mask_entropy = .ok x.2.2.2.2.1 ∧
  readC c.leaf_salt_seed = .ok x.2.2.2.2.2 ∧ readP p.leaf_salt_seed = .ok x.2.2.2.2.2

theorem constructedPair (std : ZeroizingNewTransparent) (x : Inputs) (ok : nonzero x) :
    ∃ c p, clientSecret x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = .ok c ∧
      proverSecret x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = .ok p ∧ sameSecrets x c p := by
  obtain ⟨n,f,l⟩ := ok
  obtain ⟨⟨a,ha,ra⟩,⟨b,hb,rb⟩⟩ := std x.2.2.2.2.1
  obtain ⟨⟨u,hu,ru⟩,⟨v,hv,rv⟩⟩ := std x.2.2.2.2.2
  refine ⟨⟨x.2.1,a,u⟩,⟨x.2.1,b,v⟩,?_,?_,rfl,rfl,ra,rb,ru,rv⟩
  · unfold wrapC at ha hu
    unfold clientSecret AspisV2Client.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
    simp [← show blank = Array.repeat 32#usize 0#u8 from rfl,array_eq_u8_iff,n,f,l,massert,ha,hu]
  unfold wrapP at hb hv
  unfold proverSecret AspisV2Prover.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
  simp [← show blank = Array.repeat 32#usize 0#u8 from rfl,array_eq_u8_iff,n,f,l,massert,hb,hv]

#print axioms constructedPair
end V2.ClientProof.Seeded
