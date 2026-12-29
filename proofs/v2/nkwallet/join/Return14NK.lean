import nkwallet.join.Observer13NK
import nkwallet.join.WalletDriverNK
import nkwallet.join.Stop12NK

noncomputable section
namespace V2.Coupling.NK.Fourteen
open Aeneas Aeneas.Std AspisV2Prover f5w24_prover alloc.vec
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online
open ProverRefine2 Thirteen R3.Stop12
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local irreducible] Wire.encode before trial tailCall

-- Run the certificate builder on the model's bytes, independently of the trace.
def cut (w : Bytes) : Vec U8 :=
  Vec.from ((w.take 64472).map fun b => UScalar.ofNatCore b.toNat b.toBitVec.isLt)
    (by rw [List.length_map,List.length_take]
        exact le_trans (min_le_left _ _) (ProverRefine4.NK.usize_max_ge_big _ (by decide)))

theorem encoded (w : Bytes) : ProverRefine2.bytes (cut w).val = w.take 64472 := by
  simp [cut,ProverRefine2.bytes,List.map_map,Function.comp_def,byte]

theorem sameInput (b : Vec U8) (w : Bytes) (eq : ProverRefine2.bytes b.val = w.take 64472) :
    Vec.deref b = Vec.deref (cut w) := by
  rw [← encoded w] at eq
  rw [Slice.eq_iff]
  have inj : Function.Injective byte := by
    intro x y h
    apply UScalar.val_eq_imp
    rw [← byte_val,← byte_val,h]
  simpa [Vec.deref] using (List.map_injective_iff.mpr inj eq)

variable (H : MultiRho3.Hash) (p : PairForestTerminalStatement24) (tr : Trace24)
    (s : Digest) (lo hi : SharedLoPoints) (i : Fin 8)
local notation "B" => before H p tr s lo hi
local notation "T" => trial H p tr s lo hi

def replays (w : Bytes) : Prop :=
  ∃ v, tailCall H p (cut w) = .ok (.Ok v) ∧
    ProverRefine2.bytes (v.val.drop 64472) = w.drop 64472

def computes (w : Bytes) : Prop :=
  ∃ b r, B i = .ok (.Ok (b,r)) ∧ ProverRefine2.bytes b.val = w.take 64472

def returns (err : verifier.Error) : Prop :=
  B i = .ok (.Err err) ∨ ∃ b r, B i = .ok (.Ok (b,r)) ∧ tailCall H p b = .ok (.Err err)

private theorem copyHead {v b : Vec U8} (n : b.val.length = 64472)
    (eq : ∃ c h : List U8, c.length = 480 ∧ h.length = 420 ∧ v.val = b.val ++ c ++ h) :
    (ProverRefine2.bytes v.val).take 64472 = ProverRefine2.bytes b.val := by
  obtain ⟨c,h,_,_,e⟩ := eq
  rw [e,List.append_assoc,bytes_append,← n,← bytes_length b.val,List.take_left]

theorem publishIff (w : Bytes) :
    (∃ v r, T i = .ok (.Ok (v,r)) ∧ ProverRefine2.bytes v.val = w) ↔
    computes H p tr s lo hi i w ∧ replays H p w := by
  constructor
  · rintro ⟨v,r,h,rfl⟩
    obtain ⟨b,hb,hv,n,eq⟩ := (publication H p tr s lo hi i r v).mp h
    have head := (copyHead n eq).symm
    refine ⟨⟨b,r,hb,head⟩,v,?_,by simp only [ProverRefine2.bytes,List.map_drop]⟩
    unfold tailCall at hv ⊢
    rwa [sameInput _ _ head] at hv
  · rintro ⟨⟨b,r,hb,head⟩,v,hv,last⟩
    unfold tailCall at hv
    have endCall : tailCall H p b = .ok (.Ok v) := by
      unfold tailCall
      rw [sameInput _ _ head]
      exact hv
    have good : T i = .ok (.Ok (v,r)) := by
      rw [finalCall H p tr s lo hi i b r hb,endCall,bind_ok]; rfl
    obtain ⟨b',hb',_,n,eq⟩ := (publication H p tr s lo hi i r v).mp good
    rw [hb] at hb'
    cases Result.ok_injective hb'
    refine ⟨v,r,good,?_⟩
    rw [← List.take_append_drop 64472 (ProverRefine2.bytes v.val),copyHead n eq,head]
    simp only [ProverRefine2.bytes,List.map_drop] at last ⊢
    rw [last,List.take_append_drop]

-- Check only reached attempts. Neither predicate quantifies over ranks in the model.
variable (e : Fin orderF ≃ Sound.F) (coins : Coins) (l : Log)
def stages : Prop :=
  ∀ j, live12 e coins l j →
    ((verdict12 e l j).isLeft → returns H p tr s lo hi j .Rejected) ∧
    (verdict12 e l j = .inr none → returns H p tr s lo hi j .Transcript) ∧
    (verdict12 e l j = .inr (some (challenges (replies l j))) →
     ∀ q, chooseSet (challenges (replies l j)).1.2 = some q →
       let w := Wire.encode (release l j q) j
       computes H p tr s lo hi j w ∧ replays H p w)

theorem stageIff : stages H p tr s lo hi e coins l ↔ AtLive12 e coins l T := by
  constructor
  · intro h
    exact ⟨fun j live r => (failure H p tr s lo hi j _).mpr ((h j live).1 r),
      fun j live r => (failure H p tr s lo hi j _).mpr ((h j live).2.1 r),
      fun j live win q hq => (publishIff H p tr s lo hi j _).mpr ((h j live).2.2 win q hq)⟩
  · intro h j live
    exact ⟨fun r => (failure H p tr s lo hi j _).mp (h.reject j live r),
      fun r => (failure H p tr s lo hi j _).mp (h.scan j live r),
      fun win q hq => (publishIff H p tr s lo hi j _).mp (h.emit j live win q hq)⟩

-- On a model success the attempt index is observable. Every earlier attempt
-- must therefore have rejected, including when rejection came after the cut.
variable (a : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo))
  (b : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi))
include a b in
theorem proofIff (w : Bytes) :
    Matches (.proof i w) (driver H p tr s) ↔
    (∀ j < i, returns H p tr s lo hi j .Rejected) ∧
      computes H p tr s lo hi i w ∧ replays H p w := by
  rw [← publishIff]
  constructor
  · rintro ⟨v,r,h,hw⟩
    obtain ⟨j,prev,hit,eq⟩ := (issued v r (idx i) H p tr s lo hi a b).mp h
    have ji : j = i := Fin.ext (congrArg UScalar.val eq)
    subst j
    exact ⟨prev,v,r,(publication H p tr s lo hi i r v).mpr hit,hw⟩
  · rintro ⟨prev,v,r,hit,hw⟩
    exact ⟨v,r,(issued v r (idx i) H p tr s lo hi a b).mpr
      ⟨i,prev,(publication H p tr s lo hi i r v).mp hit,rfl⟩,hw⟩

#print axioms encoded
#print axioms sameInput
#print axioms publishIff
#print axioms stageIff
#print axioms proofIff
end V2.Coupling.NK.Fourteen
