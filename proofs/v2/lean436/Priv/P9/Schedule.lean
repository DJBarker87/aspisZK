import Priv.P9.Stopped
import P9.Wire

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open Sound.RO Sound.RO.Exchange
open scoped Classical
set_option autoImplicit false

abbrev Seeds := Fin 8 × Fin 5
abbrev BlocksAt := Fin 8 × Expanders
abbrev CallsAt := Fin 8 × Fin 245
abbrev Padding := Fin 8 × Fin 47
abbrev New := Seeds ⊕ BlocksAt ⊕ CallsAt ⊕ Padding
abbrev Input := Fin m ⊕ New
abbrev AllWords := Labels internal radix

def expansion : Expanders ≃ Fin 65334 :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans
      finSumFinEquiv

def rank : New ≃ Fin (40+(522672+(1960+376))) :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) expansion).trans finProdFinEquiv)
      ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans
      finSumFinEquiv)).trans finSumFinEquiv

def address : Input ≃ Fin internal :=
  (Equiv.sumCongr (Equiv.refl _) rank).trans finSumFinEquiv

def prior (i : Fin m) := address (.inl i)
def seedAt (i : Seeds) := address (.inr (.inl i))
def blockAt (i : BlocksAt) := address (.inr (.inr (.inl i)))
def hashAt (i : CallsAt) := address (.inr (.inr (.inr (.inl i))))
def tagAt (i : Extra) := prior (index (.inr (.inl i)))

theorem earlier (i : Fin m) (j : New) : prior i < address (.inr j) := by
  change i.val < m + (rank j).val
  omega

theorem beforeBlock (i : Seeds) (j : BlocksAt) : seedAt i < blockAt j := by
  change m + (finProdFinEquiv i).val < m + (40 + _)
  have h : (finProdFinEquiv i).val < 40 := Fin.isLt _
  omega

theorem beforeCall (i : Fin 8) (j k : Fin 245) (lt : j < k) :
    hashAt (i,j) < hashAt (i,k) := by
  change m + (40 + (522672 + (j.val + 245*i.val))) <
    m + (40 + (522672 + (k.val + 245*i.val)))
  omega

theorem counts : m = 150995016 ∧ 96 + 40 + 522672 + 1960 + 376 = 525144 ∧
    internal = m + 40 + 522672 + 1960 + 376 := by decide

#print axioms earlier
#print axioms beforeBlock
#print axioms beforeCall
#print axioms counts
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
