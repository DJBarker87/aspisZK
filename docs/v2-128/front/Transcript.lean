import front.Sim

noncomputable section
namespace V2Model.D1Route.Concrete
open V2.SimSound3 V2.Cost2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open PMF V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint

variable {k : ℕ}
open Strict.Sequential

def blocks (tr : Exchange.Trace) := (tr.map fun p => Work.blocks p.1.length).sum

theorem blocks_append (a b : Exchange.Trace) : blocks (a ++ b) = blocks a + blocks b := by
  simp [blocks]

theorem transcript_charge (tr : Exchange.Trace) :
    Work.charge (transcript k tr) = blocks tr := by
  simp only [transcript,Work.charge,List.map_map]
  rfl

/-- Reserve a single compression for a skipped squeeze. -/
def priceOp : Op → ℕ
  | .start => 34
  | .reseedAt => 2
  | .readAt tail => Work.blocks (32+tail.length)
  | .skip => 1
  | .absorb r => Work.blocks (segment r 0)

def fee (j : Fin 245) := priceOp (operation ⟨fun _ => 15,7⟩ j.val)

theorem price_fixed (s : Stops) (j : Fin 245) : priceOp (operation s j.val) = fee j := by
  unfold fee operation
  by_cases h : j.val < 131 <;>
    simp only [h,↓reduceDIte,apply_ite priceOp] <;>
    simp only [priceOp,List.length_cons,List.length_nil,List.length_ofFn,Work.blocks,ite_self]

theorem schedule : ((List.finRange 245).map fee).sum = 493 := by decide

def bill : Option (Bytes × Digest) → ℕ
  | none => 0
  | some (b,_) => Work.blocks b.length

theorem bounded (x : AllWords) (v : Fields) (e : Fin orderF ≃ F) (a : V2.ZK3.Campaign.Seeded.Online.Input)
    (i : Fin 8) (s : V2.Sound.Sample) (j : Fin 245) :
    let o := V2.ZK3.Campaign.Seeded.Online.Outcome.published i s
      (release (publicLog x v e a) i s)
    bill (releasedTx o (.inr (i,j))) ≤ fee j := by
  have seen : disclose i s (.inr (i,j)) := rfl
  rw [← price_fixed (stops e (replies (Wire.nodes x) i))]
  simp only [releasedTx,release,ite_eq_left seen,publicLog,Wire.absorb]
  cases operation (stops e (replies (Wire.nodes x) i)) j.val with
  | skip => exact Nat.zero_le _
  | start =>
    simp only [bill,Option.map_some,List.length_append,initLength,octets,List.length_ofFn]
    decide
  | reseedAt =>
    simp only [bill,Option.map_some,List.length_append,octets,List.length_ofFn]
    decide
  | readAt tail =>
    simp only [bill,Option.map_some,List.length_append,octets,List.length_ofFn]
    exact le_rfl
  | absorb r =>
    simp only [priceOp,Wire.segment]
    cases shape r with
    | none => exact Nat.zero_le _
    | some t =>
      simp only [Option.map_some,Option.getD_some,bill,List.length_append,octets,List.length_ofFn,
        List.length_cons,List.length_nil,lengthContents,le32,Nat.sub_zero]
      unfold Work.blocks
      omega

theorem publication (x : AllWords) (v : Fields) (e : Fin orderF ≃ F) (a : V2.ZK3.Campaign.Seeded.Online.Input)
    (i : Fin 8) (s : V2.Sound.Sample) :
    let o := V2.ZK3.Campaign.Seeded.Online.Outcome.published i s
      (release (publicLog x v e a) i s)
    blocks ((List.finRange 245).filterMap fun j => releasedTx o (.inr (i,j))) ≤ 493 := by
  intro o
  rw [← schedule]
  generalize List.finRange 245 = js
  induction js with
  | nil => exact le_rfl
  | cons j js ih =>
    have h : bill (releasedTx o (.inr (i,j))) ≤ fee j := bounded x v e a i s j
    rw [List.filterMap_cons,List.map_cons,List.sum_cons]
    cases he : releasedTx o (.inr (i,j)) with
    | none => exact ih.trans (Nat.le_add_left ..)
    | some t =>
      rw [he] at h
      exact Nat.add_le_add h ih

#print axioms transcript_charge
#print axioms schedule
#print axioms publication
end V2Model.D1Route.Concrete
