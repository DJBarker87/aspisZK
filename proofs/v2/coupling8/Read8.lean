import Final8
noncomputable section
namespace V2.Coupling.R3.Cert
open Aeneas Aeneas.Std AspisV2Prover aspis_core.field.decic
open Sound Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Concrete ZK3.Honest
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire Wire.Joint ProverRefine2 ProverRefine4
open Publication7 ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
attribute [local irreducible] Wire.frame Online.replies root Online.Wire.semantic Wire.opening Wire.pad
  MultiRho3.logOf Wire.foldedMessage Online.next time realArith
local notation "e₀" => Cost2.v2EquivF_comp

variable (H : MultiRho3.Hash) (c : Request) (w : Coins) (i : Fin 8)
local notation "l" => (MultiRho3.logOf e₀ H c w)
theorem atOffset (hl : live e₀ w l i)
    (hw : verdict e₀ l i = .inr (some (challenges (replies l i)))) :
    ((front l i).drop 10392).take 2560 = Wire.frame l i 204 38 := by
  have hist := chronological e₀ c w H
  have size := frameLength e₀ c w H l hist i hl hw
  have a := (frameLengths e₀ c w H l hist i hl hw).1
  let head := Wire.headerBytes ++ octets (root l i 0) ++ Online.Wire.semantic l i ++
    Wire.frame l i 133 38 ++ Wire.frame l i 193 38 ++ Wire.frame l i 196 38 ++ Wire.frame l i 200 38
  have n : head.length = 10392 := by
    simp only [head,List.length_append,a,show Wire.headerBytes.length = 16 from rfl,
      octets,List.length_ofFn,size 133 30 38 (fun _ => rfl),size 193 31 38 (fun _ => rfl),
      size 196 32 38 (fun _ => rfl),size 200 33 38 (fun _ => rfl)]
    rfl
  have m : (Wire.frame l i 204 38).length = 2560 := size 204 34 38 (fun _ => rfl)
  let tail := (List.ofFn (Wire.opening l i)).flatten ++ Wire.pad l i 0 347 ++
    Wire.pad l i 1 347 ++ Wire.pad l i 2 307
  have eq : front l i = head ++ Wire.frame l i 204 38 ++ tail := by
    simp only [front,head,tail,Wire.folding,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.append_assoc]
  rw [eq,List.append_assoc,← n,List.drop_left,List.take_append_of_le_length m.ge,
    List.take_of_length_le m.le]

def window (p : Slice U8) := (p.val.drop 10392).take 2560
def read (p : Slice U8) :=
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
    p { start := 10392#usize, «end» := 12952#usize }

theorem decode (p : Slice U8) (len : p.val.length ≥ 12952) (f : Series)
    (h : bytes (window p) = ((array64 f).val.map decicBytes).flatten) :
    ∃ s : Slice U8, read p = .ok s ∧ s.val.length = 2560 ∧
      ∀ j : Usize, j.val < 64 →
        f5w24_weights.field_g s j = .ok (reprG (f j.val)) := by
  obtain ⟨s,hs,hv⟩ := spec_elim_hr
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := 10392#usize, «end» := 12952#usize } p (by decide) len)
  have eq : s.val = window p := hv.1
  have n : s.val.length = 2560 := by rw [eq,window,List.length_take,List.length_drop]; omega
  refine ⟨s,hs,n,fun j hj => ?_⟩
  apply field_g_refines _ _ _ (by omega) (by omega)
  have le : j.val < (array64 f).val.length := by rw [array64,alloc.vec.Vec.from_val,List.length_ofFn]; exact hj
  have ext := extract40 (array64 f).val j.val le
  have get : (array64 f).val[j.val] = reprG (f j.val) := by
    simp only [array64,alloc.vec.Vec.from_val,List.getElem_ofFn]
  rw [get,← h,← eq] at ext
  simpa only [ProverRefine2.bytes,List.map_take,List.map_drop] using ext

variable (D : IOP.Geometry M F G) (a : PublicPayment) (inp : InputPair)
  (ha : R3.Witness.admissible D a inp)
local notation "wit" => (R3.Witness.construct D e₀ a inp ha)
local notation "L" => (MultiRho3.logOf e₀ H (Online.request wit) w)
local notation "x" => (replies L i)
local notation "V" => (values (statement a) (Attempted.coeffWitness (wit).2.1.1) w i x)

theorem fromFront (hl : live e₀ w L i) (hw : verdict e₀ L i = .inr (some (challenges x)))
    (p : Slice U8) (pre : bytes p.val = front L i) :
    ∃ s : Slice U8, read p = .ok s ∧ s.val.length = 2560 ∧
      ∀ j : Usize, j.val < 64 → f5w24_weights.field_g s j = .ok (reprG (foldedMessage V j.val)) := by
  obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp
    ((StrictRank.publishes e₀ Trial.Domain.node _ _).mp hw).1.2.1
  have n := (replayInputs e₀ (Online.request wit) w H L (chronological e₀ (Online.request wit) w H) i hl hw q hq).1
  rw [← pre,ProverRefine2.bytes,List.length_map] at n
  apply decode p (by omega) (foldedMessage V)
  have eq : bytes (window p) = ((bytes p.val).drop 10392).take 2560 := by
    simp only [window,ProverRefine2.bytes,List.map_take,List.map_drop]
  rw [eq,pre,atOffset H _ w i hl hw]
  have ok := Helper3.validPayment_of_valid_rustSkipOnPole (statement a) D (wit).2.1
  exact frame204 (statement a) (Attempted.coeffWitness (wit).2.1.1)
    (Helper3.rustActOf _ (Attempted.coeffWitness (wit).2.1.1)) w H L i ok
    (chronological e₀ (Online.request wit) w H) hl hw

#print axioms atOffset
#print axioms decode
#print axioms fromFront
end V2.Coupling.R3.Cert
