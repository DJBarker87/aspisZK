import Priv.P12.Octets

open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
local instance : NeZero (2*N-1) := ⟨by decide⟩

variable (x : AllWords) (v : Fields) (e : Fin orderF ≃ F) (a : Online.Input)
  (i : Fin 8) (s : Sound.Sample)
local notation "log₀" => publicLog x v e a
local notation "paths" => release log₀ i s

attribute [local irreducible] location indices publicLog tree
theorem leafParts (h : chooseSet (challenges (replies log₀ i)).1.2 = some s) (j : Fin 21) (t : Fin 3) :
    ∃ b salt, dataAt paths i j t = b ++ salt ∧ wordsOK b (width (i,t)) ∧ salt.length = 32 := by
  let u := indices paths i j
  let k : Leaf := ⟨_,locate t u⟩
  have lt : N-1+k.val < 2*N-1 := by have := k.isLt; unfold N at *; omega
  have addr : Fin.ofNat (2*N-1) (N + location t u - 1) = vertex (.inl k) := by
    apply Fin.ext
    rw [index]
    change (N+k.val-1)%(2*N-1) = _
    rw [show N+k.val-1 = N-1+k.val by unfold N; omega,Nat.mod_eq_of_lt lt]
  have hit : disclose i s (.inl ((i,t),vertex (.inl k))) := by
    refine ⟨rfl,u,(covers paths i s (by rw [retained]; exact h) u).mpr ⟨j,rfl⟩,0,?_⟩
    rw [index]
    change (N + k.val)/1 = N-1+k.val+1
    unfold N; omega
  unfold dataAt heap
  rw [addr,keyAt,release,if_pos hit,publicLog]
  refine ⟨_,octets (x (treeSlot ((i,t),.inl k))),?_,encodedOK _ (v.leaf t k),?_⟩
  · simp only [Option.map_some,Option.getD_some,tree,Equiv.symm_apply_apply]
    rfl
  · exact List.length_ofFn

open Sound.RO.Exchange.Strict.Sequential
theorem unpackOpening (h : chooseSet (challenges (replies log₀ i)).1.2 = some s)
    (j : Fin 21) : ∃ b salts f endSalt, opening paths i j = b ++ salts ++ f ++ endSalt ∧
      wordsOK b 672 ∧ salts.length = 64 ∧ wordsOK f 160 ∧ endSalt.length = 32 := by
  have h₀ := leafParts x v e a i s h j
  obtain ⟨l,u,hl,wl,lu⟩ := h₀ 0
  obtain ⟨r,w,hr,wr,lw⟩ := h₀ 1
  obtain ⟨f,g,hf,wf,lg⟩ := h₀ 2
  refine ⟨l++r,u++w,f,g,?_,joinOK _ _ wl wr,by rw [List.length_append,lu,lw],wf,lg⟩
  have ll : l.length = 512 := wl.1
  have lr : r.length = 160 := wr.1
  rw [opening,hl,hr,hf,← ll,← lr,List.take_left,List.take_left,List.drop_left,List.drop_left]
  simp only [List.append_assoc]

theorem wellFormed (h : chooseSet (challenges (replies log₀ i)).1.2 = some s) :
    Sequential.format (encode paths i) := by
  have hd : headerBytes.length = 16 := by decide
  refine ⟨proofSize _ _ _ _ _ _ h,?_,?_⟩
  · simp only [encode,List.append_assoc,← hd,List.take_left]
    rfl
  intro k hk
  let j : Fin 21 := ⟨k,hk⟩
  let l := headerBytes ++ octets (root paths i 0) ++ semantic paths i ++ folding paths i
  have ll : l.length = 12952 := by
    obtain ⟨hl,hf,_⟩ := rows x v e a i s
    simp only [l,List.length_append,hd,hl,hf,octets,List.length_ofFn]
  have part := unpackOpening x v e a i s h
  have len (m) : (opening paths i m).length = 928 := by
    obtain ⟨b,u,f,g,eq,hb,hu,hf,hg⟩ := part m
    rw [eq,List.length_append,List.length_append,List.length_append,hb.1,hu,hf.1,hg]
  obtain ⟨pre,post,po,pl⟩ := nth _ _ len j
  obtain ⟨b,u,f,g,eq,hb,hu,hf,_⟩ := part j
  let tail := post ++ pad paths i 0 347 ++ pad paths i 1 347 ++ pad paths i 2 307 ++
    certificate paths i ++ (List.ofFn (hintsAt paths i)).flatten
  have layout : encode paths i = (l++pre) ++ b ++ u ++ f ++ g ++ tail := by
    simp only [encode,po,eq,l,tail,List.append_assoc]
  have one := chop (l++pre) b (u++f++g++tail) (12952+928*k) 672
    (by rw [List.length_append,ll,pl]) hb.1
  have two := chop (l++pre++b++u) f (g++tail) (12952+928*k+736) 160
    (by simp only [List.length_append,ll,pl,hb.1,hu,j]) hf.1
  rw [layout]
  simp only [List.append_assoc] at one two ⊢
  rw [one,two]
  exact ⟨hb,hf⟩

#print axioms leafParts
#print axioms unpackOpening
#print axioms wellFormed
end V2.ZK.Campaign.Seeded.Online.Wire
