import nkwallet.join.Reverse15NK
import nkwallet.join.Client14NK
noncomputable section
namespace V2.Coupling.NK.Fifteen
open Aeneas Aeneas.Std AspisV2Prover alloc.vec f5w24_prover
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open Sound.RO Sound.RO.Exchange ProverRefine2 Thirteen Fourteen
open ZK3 ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online R3.Stop12
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option autoImplicit false
attribute [local irreducible] nodes AspisV2ProverPin8.materials15 AspisV2ProverPin8.slots15 before trial Wire.encode

variable (H : MultiRho3.Hash) (p : PairForestTerminalStatement24) (tr : Trace24)
  (s : Digest) (lo hi : SharedLoPoints) (i : Fin 8)
local notation "N" => nodes H p tr s lo hi i
local notation "B" => before H p tr s lo hi i
local notation "T" => trial H p tr s lo hi i
local notation "alg" => V2.ProverRefine2.NK.pureDigest32 (V2.Coupling.NK.block ∘ H)

def constructed (r : Array Usize 4#usize) (w : Bytes) : Prop :=
  ∃ b x y z paddedBuf cert hints,
    N = .ok (.Ok (b,x,y,z,r)) ∧ b.val.length = 32440 ∧ fit x y z ∧
    AspisV2ProverPin8.materials15 alg p (Vec.deref (cut (frame b x y z))) () =
      .ok (.Ok (paddedBuf,cert,hints)) ∧
    cert.val.length = 480 ∧ hints.val.length = 420 ∧
    w = frame b x y z ++ ProverRefine2.bytes cert.val ++ ProverRefine2.bytes hints.val

private theorem input {buf : Vec U8} {w : Bytes} (n : buf.val.length = 64472)
    (e : ProverRefine2.bytes buf.val = w) : Vec.deref buf = Vec.deref (cut w) := by
  apply sameInput
  rw [← e,List.take_of_length_le (by rw [bytes_length,n])]

theorem emission (r : Array Usize 4#usize) (w : Bytes) :
    (∃ out, T = .ok (.Ok (out,r)) ∧ ProverRefine2.bytes out.val = w) ↔
    constructed H p tr s lo hi i r w := by
  constructor
  · rintro ⟨out,ok,rfl⟩
    obtain ⟨buf,hb,ht,n,_⟩ := (publication H p tr s lo hi i r out).mp ok
    rw [splitNodes] at hb
    obtain ⟨u,hu,assemble⟩ := V2.Prover8.Term.NK.bind_result hb
    cases u with
    | Err => cases Result.ok_injective assemble
    | Ok parts =>
      obtain ⟨b,x,y,z,r'⟩ := parts
      obtain ⟨len,fits,rfl,head⟩ := reverseSlots
        (show AspisV2ProverPin8.slots15 b x y z r' = .ok (.Ok (buf,r)) from assemble) n
      obtain ⟨pb,c,g,mat,hc,hg,val⟩ :=
        (certificate (Vec.deref buf) alg p () out.val).mp ⟨out,ht,rfl⟩
      rw [input n head] at mat
      refine ⟨b,x,y,z,pb,c,g,hu,len,fits,mat,hc,hg,?_⟩
      rw [val,vec_deref_val_w,bytes_append,bytes_append,head]
  · rintro ⟨b,x,y,z,pb,c,g,run,len,fits,mat,hc,hg,rfl⟩
    obtain ⟨buf,hb,n,head⟩ := (construction H p tr s lo hi i run len).1 fits
    rw [← input n head] at mat
    obtain ⟨out,ht,val⟩ := (certificate (Vec.deref buf) alg p ()
      ((Vec.deref buf).val ++ c.val ++ g.val)).mpr ⟨pb,c,g,mat,hc,hg,rfl⟩
    refine ⟨out,?_,?_⟩
    · rw [finalCall H p tr s lo hi i buf r hb]
      unfold tailCall
      rw [ht,bind_ok]
      rfl
    · rw [val,vec_deref_val_w,bytes_append,bytes_append,head]

theorem native (hh : V2.ProverRefine2.NK.HostOracle (V2.Coupling.NK.block ∘ H)) (hf : V2.ProverRefine2.NK.FastOracle (V2.Coupling.NK.block ∘ H)) :
    T = AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt alg p tr lo hi () (block (MultiRho3.attemptSeed H s i)) := by
  have a : host H = aspis_prover.host_hashv := (funext hh).symm
  have b : fast H = speed_kernels.sha256_fast.sha256 := (funext hf).symm
  rw [trial,a,b]
  rfl

variable (e : Fin orderF ≃ Sound.F) (π : Equiv.Perm Observer.Expansion) (req : Request)
def bundle := MultiRho3.permSeed π e req.publicInput
  (H (List.ofFn req.publicInput.bytes)) H s
local notation "W" => bundle H s e π req
local notation "L" => log12 e req W H
local notation "Z" => (fun j => challenges (replies L j))

-- Only compare a branch if its private draws succeeded and all previous
-- branches rejected. An emission checks the computed fields before writing.
def branches : Prop :=
  ∀ j, live12 e W L j →
    ((verdict12 e L j).isLeft → returns H p tr s lo hi j .Rejected) ∧
    (verdict12 e L j = .inr none → returns H p tr s lo hi j .Transcript) ∧
    (verdict12 e L j = .inr (some (Z j)) → ∀ q, chooseSet (Z j).1.2 = some q →
      ∃ r, constructed H p tr s lo hi j r (Wire.encode (release L j q) j))

theorem attempt :
    branches H p tr s lo hi e π req ↔ AtLive12 e W L (trial H p tr s lo hi) := by
  constructor
  · intro h
    refine ⟨fun j a b => (failure H p tr s lo hi j _).mpr ((h j a).1 b),
      fun j a b => (failure H p tr s lo hi j _).mpr ((h j a).2.1 b),?_⟩
    intro j a b q hq
    obtain ⟨r,hr⟩ := (h j a).2.2 b q hq
    obtain ⟨v,hv,val⟩ := (emission H p tr s lo hi j r _).mpr hr
    exact ⟨v,r,hv,val⟩
  · intro h j a
    refine ⟨fun b => (failure H p tr s lo hi j _).mp (h.reject j a b),
      fun b => (failure H p tr s lo hi j _).mp (h.scan j a b),?_⟩
    intro b q hq
    obtain ⟨v,r,hv,val⟩ := h.emit j a b q hq
    exact ⟨r,(emission H p tr s lo hi j r _).mp ⟨v,hv,val⟩⟩

theorem seeded (hh : V2.ProverRefine2.NK.HostOracle (V2.Coupling.NK.block ∘ H)) (hf : V2.ProverRefine2.NK.FastOracle (V2.Coupling.NK.block ∘ H))
    (large : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (agree : branches H p tr s lo hi e π req) :
    AtLive12 e W L (fun j => AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt alg p tr lo hi ()
      (block (MultiRho3.attemptSeed H s j))) ∧
    Matches (Wire.serialise (finish12 e W L))
      (AspisV2ProverPin8.f5w24_prover.prove_f5w24_with_master_seed p tr .S2 (block s)) := by
  have h := (attempt H p tr s lo hi e π req).mp agree
  rw [← specialise H p tr s hh hf]
  refine ⟨?_,R3.Stop12.stopped e W L _ h _ (running H p tr s lo hi large small)⟩
  rw [show (fun j => AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt alg p tr lo hi ()
      (block (MultiRho3.attemptSeed H s j))) = trial H p tr s lo hi from
        funext (fun j => (native H p tr s lo hi j hh hf).symm)]
  exact h
def requests {I : Type} (family : I → ZK3.Campaign.Seeded.Online.Wire.PublicPayment)
    (w : ∀ j, ZK3.Campaign.Seeded.Online.Witness (ZK3.Campaign.Seeded.Online.Wire.statement (family j))) (j : I) :=
  ZK3.Campaign.Seeded.Online.request (w j)

#print axioms emission
#print axioms native
#print axioms attempt
#print axioms seeded
end V2.Coupling.NK.Fifteen
