import TraceDraw
import Cost2.Decode

noncomputable section
namespace V2.Coupling
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine3 ZK3.Hybrid.Lazy MultiRho3
open Forest.Derivation.Extended.Schedule ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

private theorem pairOk {m n : ℕ} [NeZero m] [NeZero n] (a : Fin m ≃ F) (b : Fin n ≃ F)
    (eq : m = n) (x y : Digest) :
    (ZK.Hybrid.Lazy.samplePair a (x,y)).isSome =
    (ZK3.Hybrid.Lazy.samplePair b (x,y)).isSome := by
  subst n
  simp only [ZK.Hybrid.Lazy.samplePair,ZK3.Hybrid.Lazy.samplePair,ZK.draw,ZK3.draw]
  split_ifs <;> first | rfl | contradiction

variable (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
local notation "D" => (H (List.ofFn p.bytes))
def columnSeed (d : Slice U8) :=
  block (H (ProverRefine2.bytes d.val ++ ProverRefine2.bytes (salt H p s i 127#u8).val ++
    contextBytes H p s i))

theorem source (fp : p.fingerprints = pinnedFingerprints) (k : Fin 5) (h : 2 ≤ k.val)
    (d : Slice U8) (domain : ProverRefine2.bytes d.val = seedDomain k) :
    columnSeed H p s i d = block (expandSeed H p D s (i,k)) := by
  have a : salt H p s i 127#u8 = block (tagWord H p D s (i,1)) := taggedSalt H p s i fp 1
  rw [columnSeed,a,domain,← octets_value,roundtrip]
  simp only [expandSeed,ite_eq_right (not_lt.mpr h),
    Forest.Derivation.values,rowAt,contextBytes,stmt,word,roundtrip,← fp]
  rfl

variable (e : Fin orderF ≃ F)

theorem oneColumn (fp : p.fingerprints = pinnedFingerprints)
    (ok : (permSeed traceOrder e p D H s).ok i = true)
    (d : Slice U8) (c : Fin 3)
    (domain : ProverRefine2.bytes d.val = seedDomain ⟨2+c.val,by omega⟩)
    (j : Fin 1024) :
    (colRowDraw (block ∘ H) (columnSeed H p s i d) j).isSome := by
  let r : Fin 3072 := ⟨c.val*1024+j.val,by omega⟩
  let k : Fin 5 := ⟨2+c.val,by omega⟩
  have cEq : col r = k := by apply Fin.ext; dsimp [col,r,k]; omega
  have rowEq : r.val%1024 = j.val := by dsimp [r]; omega
  have hit := (available H p s i e ok).2.2 r
  let x (t : Fin 2) := expansionWord H p D s (i,.inr (.inr (r,t)))
  have read : (PrivateDraws.pairRead e x).isSome := by
    simp only [expanded,permSeed,traceOrder,Equiv.trans_apply,Equiv.apply_symm_apply,
      Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply] at hit
    exact hit
  change (ZK3.Hybrid.Lazy.samplePair e (x 0,x 1)).isSome at read
  rw [source H p s i fp k (by dsimp [k]; omega) d domain]
  simp only [colRowDraw,Function.comp_apply,roundtrip,fRowKey0,fRowKey1,
    ← octets_value]
  rw [pairOk _ e Cost2.orderF_eq_p5.symm]
  simp only [x,expansionWord,blockPrefix,suffix,cEq,rowEq,List.nil_append,List.append_nil,
    ite_true,show (1 : Fin 2) ≠ 0 by decide,ite_false,List.append_assoc] at read
  simp only [List.append_assoc]
  exact read

theorem allColumns (fp : p.fingerprints = pinnedFingerprints)
    (ok : (permSeed traceOrder e p D H s).ok i = true) :
    ∀ d ∈ [maskDDomain,h1PadDom,h2PadDom], ∀ j : Fin 1024,
      (colRowDraw (block ∘ H) (columnSeed H p s i d) j).isSome := by
  intro d h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact oneColumn H p s i e fp ok _ 2 (by decide)
  · exact oneColumn H p s i e fp ok _ 0 (by decide)
  · exact oneColumn H p s i e fp ok _ 1 (by decide)

#print axioms source
#print axioms allColumns
end V2.Coupling
