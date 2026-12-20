import P8.Observer

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Observer
open Sound.RO Honest
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048

abbrev High := Fin 8 → Fin 64 → Fin (2^235)
abbrev Draw := Bundle × High
def remainingSlots := internal - 523824

theorem scanSize : Fintype.card Sound.Line₁ = 2^21 := by
  simp only [Sound.Line₁,Sound.Line₂,Fintype.card_prod,Fintype.card_fin]
  decide

theorem expanderCount : Fintype.card Forest.Expanders = 65334 := by
  simp only [Forest.Expanders,Forest.Blocks,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

theorem allocation :
    Fintype.card (Labels internal radix) =
      Fintype.card (Draw × Labels remainingSlots radix) := by
  simp only [Draw,Bundle,Sample,High,PrivateDraws.Row,Expansion,Trial.Pool,Trial.Words,
    Trial.Triple,Trial.ScanWords,Honest.Draws,Labels,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,expanderCount]
  rw [show (524288 : ℕ)*4 = 2^21 by decide]
  simp only [radix,← pow_mul,← pow_add]
  apply congrArg ((2:ℕ)^·)
  decide

/-- Cardinality alone does not identify an ordering of the byte queries. -/
theorem canAllocate :
    Nonempty (Labels internal radix ≃ Draw × Labels remainingSlots radix) :=
  ⟨Fintype.equivOfCardEq allocation⟩

#print axioms allocation
#print axioms canAllocate
end V2.ZK.Hybrid.Lazy.Observer
