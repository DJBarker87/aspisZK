import Priv.P9.Schedule

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open Sound.RO Sound.RO.Exchange
open scoped Classical
set_option autoImplicit false

def seedDomain (j : Fin 5) := text (match j.val with
  | 0 => "aspis:state-only:private-mask-seed:v1"
  | 1 => "aspis:state-only:pool-v1:source-seed:v1"
  | 2 => "UNPROVED:V2:F5H:H1-PAD"
  | 3 => "UNPROVED:V2:F5H:H2-PAD"
  | _ => "UNPROVED:V2:F5W24:MASK-D")

def legacy := text "aspis:state-only:private-mask-expand:v1"
def noise := text "UNPROVED:V2:F5W24:TRACE-NOISE"
def counter {n : ℕ} (j : Blocks n) := 2*j.1.val + j.2.val
def le64 (n : ℕ) := le32 n ++ le32 (n / 2^32)
def col (j : Fin 3072) : Fin 5 := ⟨2+j.val/1024,by omega⟩
def blockSource (i : BlocksAt) :=
  match i.2 with
  | .inl _ => seedAt (i.1,0)
  | .inr (.inl _) => tagAt (i.1,0)
  | .inr (.inr j) => seedAt (i.1,col j.1)

def blockPrefix : Expanders → Bytes
  | .inl _ => legacy
  | .inr (.inl _) => noise
  | .inr (.inr _) => []

def suffix : Expanders → Bytes
  | .inl j => le64 (counter j)
  | .inr (.inl j) => le64 (counter j)
  | .inr (.inr j) => le32 (j.1.val%1024) ++ if j.2 = 0 then [] else [1]

variable (p : Public) (d : Digest)
def seedKey (x : AllWords) (i : Seeds) :=
  let t := x ∘ prior ∘ old
  let ctx := context (values p d t) i.1
  let dom := seedDomain i.2
  if i.2.val < 2 then dom ++ octets (t (order (i.1,4))) ++ ctx ++ octets (t (order (i.1,2)))
  else dom ++ octets (x (tagAt (i.1,1))) ++ ctx

def blockKey (x : AllWords) (i : BlocksAt) :=
  blockPrefix i.2 ++ octets (x (blockSource i)) ++ suffix i.2

theorem causalSeed (x y : AllWords) (i : Seeds)
    (h : ∀ j, j < seedAt i → x j = y j) : seedKey p d x i = seedKey p d y i := by
  have e : x ∘ prior = y ∘ prior := funext fun j => h _ (earlier j _)
  have t := h (tagAt (i.1,1)) (earlier _ _)
  simp only [seedKey,t,← Function.comp_assoc,e]

theorem sourceFirst (i : BlocksAt) : blockSource i < blockAt i := by
  obtain ⟨u,j|j|j⟩ := i
  · exact beforeBlock _ _
  · exact earlier _ _
  · exact beforeBlock _ _

theorem blockPin (x : AllWords) (i : BlocksAt) :
    digest (blockKey x i) (blockPrefix i.2).length = x (blockSource i) := recover _ _ _

def seedSource (i : Seeds) := if i.2.val < 2 then prior (old (order (i.1,4)))
  else tagAt (i.1,1)

theorem seedPin (x : AllWords) (i : Seeds) :
    digest (seedKey p d x i) (seedDomain i.2).length = x (seedSource i) := by
  unfold seedKey seedSource
  dsimp only
  split
  · rw [List.append_assoc]
    exact recover _ _ _
  · exact recover _ _ _

theorem counterUnique {n : ℕ} (bound : n ≤ 21345) (i j : Blocks n)
    (eq : le64 (counter i) = le64 (counter j)) : i = j := by
  have lt (k : Blocks n) : counter k < Sound.N := by unfold counter Sound.N; omega
  have he := congrArg (List.take 4) eq
  have q : counter i = counter j := congrArg (fun a : Leaf => a.val)
    (Forest.address (i := ⟨_,lt i⟩) (j := ⟨_,lt j⟩) he)
  unfold counter at q
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

#print axioms causalSeed
#print axioms sourceFirst
#print axioms blockPin
#print axioms seedPin
#print axioms counterUnique
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
