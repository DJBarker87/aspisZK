import Fold10
noncomputable section
namespace V2.Coupling.R3.Fold10
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine4 f5w24_verify
open ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 320000
attribute [local irreducible] Online.body Online.next MultiRho3.logOf stops
  TranscriptF5.queries
local notation "e₀" => Cost2.v2EquivF_comp

variable (H : MultiRho3.Hash) (c : Request) (w : Coins) (l : Log) (i : Fin 8)
  (law : ∀ b, l b = (Online.next e₀ c w l b).map (fun k => (k,H k)))
  (hl : live e₀ w l i) (circle : circles e₀ (challenges (replies l i)).1.1 ≠ none)
local notation "x₀" => (replies l i)
local notation "O" => (Coupling.block ∘ H)
include law hl circle

-- The output of the translated row 33 call fixes the scan input.
theorem throughScan (st t t' t'' : TranscriptF5 Unit) (a b d data : Slice U8)
    (entry : value st.state = x₀ 192) (a31 : payload c w l i 31 40 a)
    (a32 : payload c w l i 32 240 b) (a33 : payload c w l i 33 272 d)
    (a34 : payload c w l i 34 2560 data) {k u v}
    (ka : TranscriptF5.scalar_f (pureDigest32 O) st 31#u8 a false = .ok (k,t))
    (ua : TranscriptF5.scalar_g (pureDigest32 O) t 32#u8 b false = .ok (u,t'))
    (va : TranscriptF5.scalar_g (pureDigest32 O) t' 33#u8 d false = .ok (v,t'')) :
    ∃ z out, TranscriptF5.queries (pureDigest32 O) t'' 34#u8 data = .ok (out,z) ∧
      value z.state = Schedule8.parentKey l i 221 ∧
      match chooseSet (challenges x₀).1.2 with
      | none => out = .Err .Transcript
      | some _ => ∃ q, out = .Ok q ∧ q.val = List.ofFn (fun j => lineIndex (Wire.indices l i j)) := by
  obtain ⟨_,s,_,s',_,s'',e,f,g,_,_,r,_⟩ :=
    advance H c w l i law hl circle st a b d entry a31 a32 a33
  have et : s = t := congrArg Prod.snd (Result.ok_injective (e.symm.trans ka))
  subst s
  have eu : s' = t' := congrArg Prod.snd (Result.ok_injective (f.symm.trans ua))
  subst s'
  have ev : s'' = t'' := congrArg Prod.snd (Result.ok_injective (g.symm.trans va))
  subst s''
  obtain ⟨next,out,run,ho⟩ :=
    Scan.exactQuery H c w l i law hl circle t'' data r a34.2 a34.1
  refine ⟨_,out,run,next,?_⟩
  cases e : chooseSet (challenges x₀).1.2 <;> rw [e] at ho <;> exact ho

omit law hl circle in
theorem indicesOf (b : Coupling.Parts)
    (serial : List.ofFn (fun j => lineIndex (b.indices j)) =
      List.ofFn (fun j => lineIndex (Wire.indices l i j))) :
    b.indices = Wire.indices l i := by
  funext j
  exact lineIndex.injective (congrFun (List.ofFn_injective serial) j)

open Publication7
def beforeCert (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (b : Coupling.Parts) :=
  Wire.headerBytes ++ bytes b.sem.val ++ folds b ++ (List.ofFn (openingAt H p s i b)).flatten ++
    path H p s i b 0 ++ path H p s i b 1 ++ path H p s i b 2

omit law hl circle in
theorem tailBytes (p : Forest.Derivation.Public) (s : Digest) (b : Coupling.Parts)
    (v : alloc.vec.Vec U8) (layout : Layout H p s i v b)
    (serial : List.ofFn (fun j => lineIndex (b.indices j)) =
      List.ofFn (fun j => lineIndex (Wire.indices l i j))) :
    bytes v.val = beforeCert H p s i b ++ b.cert ++ inverse l i := by
  have e : bytes v.val = beforeCert H p s i b ++ b.cert ++ (List.ofFn (hints b)).flatten :=
    layout.2.2.2.2.2.2.2.2
  rw [e]
  have h : hints b = Wire.hintsAt l i := by
    unfold hints Wire.hintsAt
    rw [indicesOf l i b serial]
  rw [h]; rfl

#print axioms throughScan
#print axioms indicesOf
#print axioms tailBytes
end V2.Coupling.R3.Fold10
