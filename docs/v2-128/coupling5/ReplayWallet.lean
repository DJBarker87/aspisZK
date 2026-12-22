import RoundRead

noncomputable section
namespace V2.Coupling.R3
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine4 aspis_core.field.decic aspis_core.field.quintic f5w24_one_tx
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

structure Frame (b : Slice U8) where
  length : b.val.length = 240
  coeff : Fin 6 → Decic
  canon : ∀ i, CanonG (coeff i)
  chunks : ∀ i : Fin 6, ProverRefine2.bytes ((b.val.drop (40*i.val)).take 40) = decicBytes (coeff i)

def evalRound {b} (f : Frame b) (a x : G) :=
  let c := absG ∘ f.coeff
  let omitted := x * algebraMap F G (algebraMap M F (absM31 weights.QUARTER)) - c 0
  c 0 + a * (c 1 + a * (c 2 + a * (c 3 + a * (omitted + a * (c 4 + a * c 5)))))

theorem twoRounds {b c} (f : Frame b) (g : Frame c) (a d x : Decic)
    (ha : CanonG a) (hd : CanonG d) (hx : CanonG x) :
    ∃ mid rel, finish_relation_round_g b a x = Result.ok (.Ok mid) ∧
      finish_relation_round_g c d mid = Result.ok (.Ok rel) ∧ CanonG rel ∧
      absG rel = evalRound g (absG d) (evalRound f (absG a) (absG x)) := by
  obtain ⟨mid,hm,cm,vm⟩ := finish_relation_round_g_refines b f.length f.coeff f.canon f.chunks a x ha hx
  obtain ⟨rel,hr,cr,vr⟩ := finish_relation_round_g_refines c g.length g.coeff g.canon g.chunks d mid hd cm
  refine ⟨mid,rel,hm,hr,cr,?_⟩
  change absG mid = evalRound f (absG a) (absG x) at vm
  rw [← vm]
  exact vr

def get {α} {n : Usize} (v : Array α n) (i : Fin n.val) :=
  v.val[i.val]'(by rw [v.property]; exact i.isLt)

local instance : NeZero (4#usize).val := ⟨by decide⟩

def horner (a : G) (v : Array Decic 4#usize) :=
  let c := absG ∘ get v
  ((c 3 * a + c 2) * a + c 1) * a + c 0

theorem cubic (a : Decic) (v : Array Decic 4#usize) (ha : CanonG a)
    (hv : ∀ i, CanonG (get v i)) :
    ∃ y, cubic_g a v = Result.ok y ∧ CanonG y ∧ absG y = horner (absG a) v := by
  obtain ⟨s,hs,cs,vs⟩ := g_mul_add _ _ _ (hv 3) ha (hv 2)
  obtain ⟨t,ht,ct,vt⟩ := g_mul_add _ _ _ cs ha (hv 1)
  obtain ⟨y,hy,cy,vy⟩ := g_mul_add _ _ _ ct ha (hv 0)
  refine ⟨y,?_,cy,by rw [vy,vt,vs]; rfl⟩
  unfold cubic_g
  rw [arr_idx_w v 3#usize (by rw [v.property]; decide),bind_ok,
    arr_idx_w v 2#usize (by rw [v.property]; decide),bind_ok]
  erw [hs,bind_ok,arr_idx_w v 1#usize (by rw [v.property]; decide),bind_ok]
  erw [ht,bind_ok,arr_idx_w v 0#usize (by rw [v.property]; decide),bind_ok]
  exact hy

#print axioms twoRounds
#print axioms cubic
end V2.Coupling.R3
