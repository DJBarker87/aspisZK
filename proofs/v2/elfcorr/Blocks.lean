import AspisV2.Funs

namespace ElfCorr
open Aeneas Aeneas.Std AspisV2 aspis_core.field.quintic
open aspis_r1_cost_probe aspis_r1_cost_probe.f5w24_one_tx

abbrev Word := BitVec 64
abbrev Regs := Nat → Word

/-- Execute a forward slice. The first output is the next slot relative to entry.
    Only the seven opcodes below, with forward branches and valid register numbers,
    occur in the pinned slices. -/
def run : Nat → List Nat → Nat → Regs → Option (Nat × Regs)
  | _, [], pc, r => some (pc, r)
  | 0, _::_, _, _ => none
  | fuel+1, w :: ws, pc, r =>
    let op := w % 256
    let d := w / 256 % 16
    let s := w / 4096 % 16
    let off := w / 65536 % 65536
    let imm := (BitVec.ofNat 32 (w / 2^32)).signExtend 64
    let put := fun v => run fuel ws (pc + 1) (fun i => if i = d then v else r i)
    let jump (take : Prop) [Decidable take] : Option (Nat × Regs) :=
      if take then run fuel (ws.drop off) (pc + 1 + off) r else run fuel ws (pc + 1) r
    match op with
    | 0xbf => put (r s)
    | 0x77 => put (r d >>> (imm.toNat % 64))
    | 0x57 => put (r d &&& imm)
    | 0x0f => put (r d + r s)
    | 0x07 => put (r d + imm)
    | 0xb5 => jump ((r d).toNat ≤ imm.toNat)
    | 0xa5 => jump ((r d).toNat < imm.toNat)
    | _ => none


-- Little-endian instruction words at byte offsets relative to .text.
def reduction := [0x42bf, 0x1f00000277, 0x7fffffff00000457, 0x240f,
                  0x7ffffffe000104b5, 0x640f]
def single := [0x43bf, 0xffffffea00000307, 0xffffffeb000603a5]
def paired := [0x91bf, 0xffffffea00000107, 0xffffffeb000601a5]

def low (r : Regs) : U32 := ⟨(r 4).setWidth 32⟩

def observe (res : Option (Nat × Regs)) := res.map fun (pc, r) => (pc, low r)

theorem reduction_red1 (r : Regs) (k : r 6 = 0x80000001) :
    ∃ x, observe (run 6 reduction 0 r) = some (6, x) ∧ red1 ⟨r 4⟩ = Result.ok x := by
  let v : Word := (r 4 &&& 2147483647) + (r 4 >>> 31)
  have code : observe (run 6 reduction 0 r) =
      some (6, (⟨(if v.toNat ≤ 2147483646 then v else v + r 6).setWidth 32⟩ : U32)) := by
    simp only [reduction, run, Nat.reduceDiv, Nat.reduceMod, Nat.reducePow, Nat.reduceAdd,
      Nat.reduceEqDiff, ite_true, ite_false, List.drop_succ_cons, List.drop_zero]
    split
    · rename_i h
      change v.toNat ≤ 2147483646 at h
      rw [ite_eq_left h]
      rfl
    · rename_i h
      change ¬ v.toNat ≤ 2147483646 at h
      rw [ite_eq_right h]
      rfl
  rw [code]
  refine ⟨_, rfl, ?_⟩
  simp only [red1, fold_m31, Aeneas.Std.lift, bind_ok]
  unfold P_U64
  rw [k]
  split
  · rename_i h
    change 2147483647 ≤ v.toNat at h
    rw [ite_eq_right (by omega : ¬ v.toNat ≤ 2147483646), bind_ok]
    change Result.ok (⟨(v - 2147483647).setWidth 32⟩ : U32) = _
    rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add v _ (by decide),
      BitVec.setWidth_add v 0x80000001 (by decide)]
    rfl
  · rename_i h
    change ¬ 2147483647 ≤ v.toNat at h
    rw [ite_eq_left (by omega : v.toNat ≤ 2147483646), bind_ok]
    rfl

abbrev reject (x : Word) := (x + 18446744073709551594).toNat < 18446744073709551595

theorem count_branches (r : Regs) :
    (run 3 single 0 r).map Prod.fst = some (if reject (r 4) then 9 else 3) ∧
    (run 3 paired 0 r).map Prod.fst = some (if reject (r 9) then 9 else 3) := by
  simp only [single, paired, run, Nat.reduceDiv, Nat.reduceMod, Nat.reducePow, Nat.reduceAdd,
    ite_true, List.drop_nil]
  constructor <;> split <;> rename_i h
  · change reject (r 4) at h
    rw [ite_eq_left h]; rfl
  · change ¬ reject (r 4) at h
    rw [ite_eq_right h]; rfl
  · change reject (r 9) at h
    rw [ite_eq_left h]; rfl
  · change ¬ reject (r 9) at h
    rw [ite_eq_right h]; rfl

theorem count_guard (x : Word) (n : Usize) (h : x.toNat = n.val) :
    reject x ↔ n = 0#usize ∨ n > f5w24_format.QUERIES := by
  have z : n = 0#usize ↔ n.val = 0 :=
    ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
  unfold f5w24_format.QUERIES
  rw [z]
  change reject x ↔ n.val = 0 ∨ 21 < n.val
  unfold reject
  rw [BitVec.toNat_add]
  change (x.toNat + 18446744073709551594) % 18446744073709551616 < _ ↔ _
  omega

/-- Both guard branches land on EXIT with the Parse value already in r0.
    The translated functions return the caller's arrays unchanged here. -/
theorem invalid_count {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (root root' : Array U8 32#usize) (ix : Array U32 21#usize)
    (buf buf' : Array PrefixedNode 21#usize) (nodes nodes' : Slice U8)
    (x : Word) (n : Usize) (h : x.toNat = n.val) (bad : reject x) :
    verify_parents_prefixed_f5 inst hash root ix buf n nodes =
      Result.ok (.Err .Parse, ix, buf) ∧
    verify_parents_pair_prefixed_f5 inst hash root root' ix buf buf' n nodes nodes' =
      Result.ok (.Err .Parse, ix, buf, buf') := by
  unfold verify_parents_prefixed_f5 verify_parents_pair_prefixed_f5
  rcases (count_guard x n h).mp bad with hz | hl
  · rw [ite_eq_left hz, ite_eq_left hz]
    exact ⟨rfl, rfl⟩
  · by_cases hz : n = 0#usize
    · rw [ite_eq_left hz, ite_eq_left hz]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hz, ite_eq_right hz, ite_eq_left hl, ite_eq_left hl]
      exact ⟨rfl, rfl⟩

#print axioms reduction_red1
#print axioms count_branches
#print axioms count_guard
#print axioms invalid_count

end ElfCorr
