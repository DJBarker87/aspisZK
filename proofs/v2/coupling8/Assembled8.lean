import Read8
noncomputable section
namespace V2.Coupling.R3.Cert
open Aeneas Aeneas.Std AspisV2Prover aspis_core.field.decic
open Sound Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Concrete ZK3.Honest
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire Wire.Joint ProverRefine2 ProverRefine4
open Publication7
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 320000
attribute [local irreducible] MultiRho3.logOf Online.next time realArith Cert.build
  Wire.foldedMessage Wire.certificate Publication7.front
local notation "e₀" => Cost2.v2EquivF_comp

def decoded (p : Slice U8) (f : alloc.vec.Vec Decic) :=
  f.val.length = 64 ∧ ∃ s, read p = .ok s ∧
    ∀ j : Usize, ∀ hj : j.val < f.val.length, f5w24_weights.field_g s j = .ok (f.val[j.val]'hj)

theorem recover (p : Slice U8) (g : Series)
    (run : ∃ s : Slice U8, read p = .ok s ∧ s.val.length = 2560 ∧
      ∀ j : Usize, j.val < 64 → f5w24_weights.field_g s j = .ok (reprG (g j.val)))
    (f : alloc.vec.Vec Decic) : decoded p f ↔ f = array64 g := by
  obtain ⟨s,hs,_,step⟩ := run
  have size : (array64 g).val.length = 64 := (arraySpec g g (fun _ _ => rfl)).1
  have elem (j : ℕ) (h : j < (array64 g).val.length) :
      (array64 g).val[j] = reprG (g j) := by simp only [array64,alloc.vec.Vec.from_val,List.getElem_ofFn]
  constructor
  · rintro ⟨len,r,hr,each⟩
    rw [hs,Result.ok.injEq] at hr
    subst r
    have val : f.val = (array64 g).val := by
      apply List.ext_getElem (len.trans size.symm)
      intro k hk he
      let j : Usize := UScalar.ofNatCore k (usize_lt_pow_big _ (by omega))
      have h := (each j hk).symm.trans (step j (show k < 64 by omega))
      rw [Result.ok.injEq] at h
      exact h.trans (elem k he).symm
    generalize array64 g = b at val ⊢
    cases f; cases b
    congr 1
    exact Slice.ext_getElem (congrArg List.length val) (fun _ hi _ => List.getElem_of_eq val hi)
  · rintro rfl
    refine ⟨size,s,hs,fun j hj => ?_⟩
    rw [elem]
    exact step j (by omega)

def prefixOf (v : alloc.vec.Vec U8) := Slice.from (v.val.take 64472) (by
  rw [List.length_take]; exact le_trans (min_le_left _ _) (usize_max_ge_big _ (by decide)))

variable (H : MultiRho3.Hash)
def assembled (b : Bytes) (u : Prefix) (v : alloc.vec.Vec U8) :=
  bytes (prefixOf v).val = b ∧
  ∃ f cert hints, decoded (prefixOf v) f ∧ build H u f (array64 (replayDual u)) = .ok cert ∧
    hintRun u = .ok (.Ok hints) ∧ (bytes v.val).drop 64472 = bytes cert.val ++ bytes hints.val

variable (D : IOP.Geometry M F G) (a : PublicPayment) (inp : InputPair)
  (ha : R3.Witness.admissible D a inp) (w : Coins) (i : Fin 8)
local notation "wit" => (R3.Witness.construct D e₀ a inp ha)
local notation "L" => (MultiRho3.logOf e₀ H (Online.request wit) w)
local notation "x" => (replies L i)
local notation "V" => (values (statement a) (Attempted.coeffWitness (wit).2.1.1) w i x)

theorem assembly (hl : live e₀ w L i) (hw : verdict e₀ L i = .inr (some (challenges x)))
    (v : alloc.vec.Vec U8) :
    assembled H (front L i) x v ↔ ∃ bs, bytes v.val = front L i ++ bs ∧ suffix H x V bs := by
  have pre : bytes (prefixOf v).val = (bytes v.val).take 64472 := by
    simp only [prefixOf,Slice.from_val,ProverRefine2.bytes,List.map_take]
  have eq (h : bytes (prefixOf v).val = front L i) :=
    recover (prefixOf v) (foldedMessage V) (fromFront H w i D a inp ha hl hw _ h)
  constructor
  · rintro ⟨h,f,c,g,hf,run,hg,e⟩
    rw [(eq h f).mp hf] at run
    refine ⟨_,?_,c,g,run,hg,e⟩
    rw [← h,pre,List.take_append_drop]
  · rintro ⟨bs,h,c,g,run,hg,e⟩
    obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp
      ((StrictRank.publishes e₀ Trial.Domain.node _ _).mp hw).1.2.1
    have len := (replayInputs e₀ (Online.request wit) w H L (chronological _ _ _ _) i hl hw q hq).1
    have ok : bytes (prefixOf v).val = front L i := by rw [pre,h,← len,List.take_left]
    refine ⟨ok,_,c,g,(eq ok _).mpr rfl,run,hg,?_⟩
    rw [h,← len,List.drop_left,e]

variable (t : Fin 8 → Retry5.Trial)
def differs :=
  live e₀ w L i ∧
    (((verdict e₀ L i).isLeft ∧ t i ≠ .ok (.Err .Rejected)) ∨
      (verdict e₀ L i = .inr none ∧ t i ≠ .ok (.Err .Transcript)) ∨
      (verdict e₀ L i = .inr (some (challenges x)) ∧
        ¬∃ v ranks, t i = .ok (.Ok (v,ranks)) ∧ assembled H (front L i) x v))

theorem comparison (hie : ResultIsErrSpec) :
    fault e₀ w L t i ↔ differs H D a inp ha w i t := by
  rw [faultIff H D a inp ha w i hie t]
  unfold differs mismatch
  apply and_congr_right
  intro hl
  apply or_congr_right
  apply or_congr_right
  apply and_congr_right
  intro hw
  simp only [assembly H D a inp ha w i hl hw,exists_and_left]

#print axioms recover
#print axioms assembly
#print axioms comparison
end V2.Coupling.R3.Cert
