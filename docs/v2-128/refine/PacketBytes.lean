import SourceLog
import PacketChecks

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

theorem four_ne : (4 : G) ≠ 0 := by
  have q := congrArg (fun x => algebraMap F G (algebraMap M F x)) quarter_base
  simp only [map_mul,map_ofNat,map_one] at q
  intro bad
  rw [bad,mul_zero] at q
  exact zero_ne_one q

variable {x claims data : Bytes} {stops : Stops} {z : Digest} {j : Script Q}

theorem final_body (ok : parseProof t j x claims stops data = some z) (i : Fin 6) :
    bodies t j .finalRounds i.val = certPart x i.val := by
  have hi := i.isLt
  have fr : shape (50+i.val) = some ([],80) := by
    simp only [shape]; split_ifs <;> first | omega | rfl
  have stage : stageOf (50+i.val) = (.finalRounds,i.val) := by
    simp only [stageOf,show 50+i.val-50 = i.val by omega]
    split_ifs <;> first | omega | rfl
  have eq := boundBody t j x claims stops data z ok (50+i.val) [] 80
    (by simp [rows]; omega) fr (by rw [stage]; exact hi)
  rw [stage] at eq
  apply eq.trans
  rw [Sequential.pieces,ite_eq_right (by omega)]
  all_goals try omega
  change (if 50 ≤ 50+i.val then slice x (64472+80*(50+i.val-50)) 80 else []) = _
  rw [ite_eq_left (by omega),show 50+i.val-50 = i.val by omega]
  simp only [certPart,slice,List.drop_take,List.drop_drop,List.take_take,
    Nat.min_eq_left (show 80 ≤ 480-80*i.val by omega)]

structure FoldInputs (D : Geometry M F G) (a : Packet D) (r : Values) : Prop where
  initial : firstClaim D a = absG r.p.claim
  u : (a.w .fold₀ : G) = absG r.u
  v : (a.w .fold₁ : G) = absG r.v

theorem second_claim (src : Source H pub o b s ks r)
    (ok : parseProof t att.script (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (agree : FoldInputs D (packet D t att) r) (layout : Layout M F G Bytes) :
    readG r.claims 0 = secondOut D m (messages D layout (packet D t att)) att.w := by
  have f : bodies t att.script .fold₀ 0 = slice (bytes b.val) 9880 240 :=
    (boundBody _ _ _ _ _ _ _ ok 32 [] 240 (by decide) rfl (by decide)).trans
      (Pin3Wire.swapMagic_slice_ge7 _ _ _ (by decide))
  have g : bodies t att.script .fold₁ 0 = slice (bytes b.val) 10120 272 :=
    (boundBody _ _ _ _ _ _ _ ok 33 [] 272 (by decide) rfl (by decide)).trans
      (Pin3Wire.swapMagic_slice_ge7 _ _ _ (by decide))
  rw [src.claims₀,src.folds]
  let a := packet D t att
  change _ = (secondPoly D a).val.eval (show G from a.w .fold₁)
  have e₀ : a.body .fold₀ 0 = _ := f
  have e₁ : a.body .fold₁ 0 = _ := g
  rw [secondPoly,firstPoly,e₀,e₁,agree.initial,agree.u,agree.v]
  rfl

#print axioms four_ne
#print axioms final_body
#print axioms second_claim
end
end V2.Refine.OnlineProof
