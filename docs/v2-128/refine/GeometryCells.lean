import HintWord

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
set_option maxRecDepth 4096

open V2.Sound.IOP
variable {D : Geometry M F G} {layout : Layout M F G Bytes}
    {pay : Payment.Public} {att : Attempt D Q}
    {H : Bytes → Block} {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
local notation "m" => Record.excluded

structure CellAt (x : Bytes) (i : Line₁) (j : Fin 21) (k : Fin 5)
    (d : U32) (word : Slice U8) : Prop where
  canonical : CanonM31 d
  coordinate : absM31 d = divisor i k
  bytesAt : bytes word.val = slice x (64952+20*j.val+4*k.val) 4
  length : word.val.length = 4

def GeometryCells (x : Bytes) (lines : Fin 21 → Line₁) :=
  ∀ j k, ∃ d word, CellAt x (lines j) j k d word ∧ ∃ v, hintCall d word = Result.ok (.Ok v)

theorem cell_check {x i j k d word} (cell : CellAt x i j k d word) :
    (∃ v, hintCall d word = Result.ok (.Ok v)) ↔
    hint x j k < V2.Sound.p ∧ (hint x j k : M) * divisor i k = 1 := by
  have val : Payload.word (bytes word.val) 0 = hint x j k := by
    rw [cell.bytesAt,slice_word _ _ _ _ (by decide),Nat.add_zero]; rfl
  have iff := hint_word d cell.canonical word cell.length
  dsimp only at iff
  rwa [val,cell.coordinate] at iff

theorem all_cells {x lines} (h : GeometryCells x lines) : hints x lines := by
  intro j k
  obtain ⟨_,_,cell,run⟩ := h j k
  exact (cell_check cell).mp run

theorem accepted_cells (packing : Packing (v2 e) (Game D m))
    (log : Recorded t e l) (success : ∀ i, (Online.readCoins e D packing t log i).isSome)
    (leaves : Leaves Bytes) (env : Envelope) (x claims : Bytes) (stops : Stops)
    (ok : Online.accepted e D packing layout t log success leaves pay env x claims stops) :
    let a := Online.attempt e D packing t log success leaves
    ∃ perm : Rows, ∀ j k d word, CellAt x (Run.rowIndex D a perm j) j k d word →
      (∃ v, hintCall d word = Result.ok (.Ok v)) ∧
      divisor (Run.rowIndex D a perm j) k ≠ 0 ∧
      hint x j k = ((divisor (Run.rowIndex D a perm j) k)⁻¹).val := by
  obtain ⟨perm,_,_,_,nodes⟩ := ok.2.1
  exact ⟨perm,fun j k _ _ cell => ⟨(cell_check cell).mpr (nodes.geometry j k),
    Run.inverse nodes.geometry j k⟩⟩

theorem folded_root (src : Source H pub o b s ks r) :
    bytes r.root.val = slice (bytes b.val) 10120 32 := by
  have len := src.wire.1.1
  rw [bytes_length] at len
  obtain ⟨_,_,_,_,_,_,_,_,_,_,folded,arr,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,read,copy,unwrap⟩ := src.rel
  obtain ⟨d,ed,vd⟩ := leaf_slice b 10120#usize 10152#usize (by decide) (by simp [len])
  unfold sectionAt at read
  rw [read,Result.ok.injEq] at ed
  subst d
  have size : folded.val.length = 32 := by
    have eq := congrArg List.length vd
    simp only [bytes_length,slice,List.length_take,List.length_drop,len,UScalar.ofNatCore_val_eq] at eq
    exact eq
  simp [core.array.TryFromArrayCopySlice.try_from,Slice.length,size] at copy
  subst arr
  simp [core.result.Result.unwrap] at unwrap
  rw [← unwrap]
  simpa using vd

#print axioms cell_check
#print axioms all_cells
#print axioms accepted_cells
#print axioms folded_root
end
end V2.Refine.OnlineProof
