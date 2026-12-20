import fwd8.RealOrder8

/-!
The last 420 bytes contain five inverse hints per queried fibre. The first
coordinate suffices to identify the fibre because the line nodes are distinct.
-/

open Finset
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

namespace V2.Refine.Fwd8

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof

open V2.ZK.Honest.Trial

/-- A first-coordinate inverse determines its line node. -/
theorem line_of_inverse (i j : Line₁) (a : M)
    (hi : a * divisor i 0 = 1) (hj : a * divisor j 0 = 1) : i = j := by
  have nz : a ≠ 0 := by intro h; rw [h,zero_mul] at hi; exact zero_ne_one hi
  have e := mul_left_cancel₀ nz (hi.trans hj.symm)
  apply yNode_inj
  rw [yNode_eq_domain_node, yNode_eq_domain_node]
  exact congrArg (fun x : M => 2*x^2 - 1) e

/-- Evaluate the fibre by repeated squaring, using the verified fast power. -/
def fastPoint (n : ℕ) := powNat (128 + 512 * revNat 21 n)

section
attribute [local irreducible] Domain.power Domain.rev powNat revNat

private theorem exponent_small (n : ℕ) (h : n < 2^21) : 128 + 512*n < 2^32 := by omega

theorem fastPoint_spec (n : ℕ) : toPoint (fastPoint n) = Domain.factored n := by
  unfold fastPoint
  refine (powNat_sound _ (exponent_small _ (revNat_lt 21 n))).trans ?_
  rw [revNat_eq, Domain.tables, Domain.direct]
attribute [local irreducible] fastPoint

private theorem projected {a : ℕ × ℕ} {b : Domain.Point} (h : toPoint a = b) :
    (a.1 : M) = b.1 := congrArg Prod.fst h

private theorem d_zero (i : Line₁) : divisor i 0 = (Domain.factored (Exchange.line i).val).1 := rfl

theorem firstCoord_spec (i : Line₁) :
    ((fastPoint (Exchange.line i).val).1 : M) = divisor i 0 := by
  exact (projected (fastPoint_spec (Exchange.line i).val)).trans (d_zero i).symm

private theorem inv_mod (a b : ℕ) (e : a * b % pNat = 1) : (a : M) * (b : M) = 1 := by
  have h := congrArg (fun n : ℕ => (n : M)) e
  change ((a * b % p : ℕ) : ZMod p) = _ at h
  rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at h
  exact h

theorem coord_inverse (i : Line₁) (a : ℕ)
    (e : a * (fastPoint (Exchange.line i).val).1 % pNat = 1) :
    (a : M) * divisor i 0 = 1 := by
  exact (congrArg (fun x : M => (a : M) * x) (firstCoord_spec i).symm).trans (inv_mod _ _ e)
end

#print axioms line_of_inverse
#print axioms firstCoord_spec
#print axioms coord_inverse

/- Read the exact binary at elaboration. Store one character per byte in the prefix,
   and keep the small hint region separate so the kernel never traverses the prefix. -/
open Lean Elab Command in
run_cmd do
  let file := ((System.FilePath.mk (← getFileName)).parent.getD ".") / "SPL-withdrawal-fee37.bin"
  let bs ← IO.FS.readBinFile file
  unless bs.size == 65372 do throwError "Unexpected withdrawal length"
  let text := String.ofList ((bs.extract 0 64952).data.toList.map fun x => Char.ofNat x.toNat)
  let tail := (bs.extract 64952 65372).data.toList.map UInt8.toNat
  unless ((text.toList.map (fun c => c.toNat.toUInt8)) ++ tail.map Nat.toUInt8 == bs.data.toList) do
    throwError "Withdrawal byte conversion failed"
  let add (n : Name) (ty v : Expr) := liftCoreM <| addDecl <| Declaration.defnDecl
    (.mk (.mk n [] ty) v .abbrev .safe [n])
  add `V2.Refine.Fwd8.withdrawalHead (mkConst ``String) (mkStrLit text)
  add `V2.Refine.Fwd8.withdrawalTail (toTypeExpr (List Nat)) (toExpr tail)

noncomputable def proofPrefix : Bytes :=
  List.ofFn fun i : Fin 64952 => (withdrawalHead.toList[i.val]?.getD ' ').toNat.toUInt8

noncomputable def proofHints : Bytes := withdrawalTail.map Nat.toUInt8
noncomputable def proofBytes37 : Bytes := proofPrefix ++ proofHints

theorem prefix_size : proofPrefix.length = 64952 := by rw [proofPrefix,List.length_ofFn]
theorem tail_size : proofHints.length = 420 := by rw [proofHints,List.length_map]; rfl
theorem withdrawal_size : proofBytes37.length = 65372 := by
  rw [proofBytes37,List.length_append,prefix_size,tail_size]

noncomputable def withdrawal37 : Slice U8 :=
  Array.to_slice (Array.from (n := 65372#usize) (proofBytes37.map fun b =>
    U8.ofNat b.toNat (by have := b.toNat_lt; change b.toNat ≤ 255; omega))
    (by rw [List.length_map,withdrawal_size]; rfl))

theorem withdrawal_bytes : bytes withdrawal37.val = proofBytes37 := by
  let f := fun b : UInt8 => U8.ofNat b.toNat (by have := b.toNat_lt; change b.toNat ≤ 255; omega)
  unfold bytes withdrawal37
  rw [Array.val_to_slice, Array.from_val]
  change (proofBytes37.map f).map byte = proofBytes37
  have eq : byte ∘ f = id := by
    funext b
    apply UInt8.toNat_inj.mp
    rw [Function.comp_apply,byte_val]
    simp [f]
  rw [List.map_map,eq,List.map_id]

theorem hint_first (j : Fin 21) :
    hint proofBytes37 j 0 = Payload.word proofHints (20*j.val) := by
  have shift : ∀ k, Payload.word (proofBytes37.drop 64952) k =
      Payload.word proofBytes37 (64952+k) := fun k => by
    simp only [Payload.word,List.getElem?_drop,Nat.add_assoc]
  have drop : proofBytes37.drop 64952 = proofHints := by
    rw [proofBytes37,← prefix_size,List.drop_left]
  rw [drop] at shift
  exact (shift _).symm

#print axioms withdrawal_bytes
#print axioms hint_first
end V2.Refine.Fwd8
