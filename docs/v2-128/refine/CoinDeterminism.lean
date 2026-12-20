import V2Packing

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
open V2.Sound.IOP
set_option maxRecDepth 4096
local notation "m" => Record.excluded

theorem limb_eq_of_abs {x y : U32} (hx : CanonM31 x) (hy : CanonM31 y)
    (eq : absM31 x = absM31 y) : x = y := by
  apply UScalar.eq_of_val_eq
  have h := congrArg ZMod.val eq
  rw [absM31, absM31, ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
  exact h

theorem absF_injective {x y : Quintic} (hx : CanonF x) (hy : CanonF y)
    (eq : absF x = absF y) : x = y := by
  have hx' : absF x = Payload.quinticBasis.symm (fun k : Fin 5 => absM31 (limb x k.val)) := by
    rw [basis5, absF]; rfl
  have hy' : absF y = Payload.quinticBasis.symm (fun k : Fin 5 => absM31 (limb y k.val)) := by
    rw [basis5, absF]; rfl
  rw [hx', hy'] at eq
  have hf := Payload.quinticBasis.symm.injective eq
  have hl (k : Fin 5) : absM31 (limb x k.val) = absM31 (limb y k.val) := congrFun hf k
  have l0 := limb_eq_of_abs hx.1 hy.1 (hl 0)
  have l1 := limb_eq_of_abs hx.2.1 hy.2.1 (hl 1)
  have l2 := limb_eq_of_abs hx.2.2.1 hy.2.2.1 (hl 2)
  have l3 := limb_eq_of_abs hx.2.2.2.1 hy.2.2.2.1 (hl 3)
  have l4 := limb_eq_of_abs hx.2.2.2.2 hy.2.2.2.2 (hl 4)
  rw [← expand_five x, ← expand_five y, l0, l1, l2, l3, l4]

theorem onCircle_unique {a : F} {u v : QuinticCirclePoint}
    (hu : onCircle a u) (hv : onCircle a v) : samePoint u v := by
  have ex : u.x = v.x := absF_injective hu.1 hv.1 (hu.2.2.1.trans hv.2.2.1.symm)
  have ey : u.y = v.y := absF_injective hu.2.1 hv.2.1 (hu.2.2.2.trans hv.2.2.2.symm)
  unfold samePoint
  rw [ex, ey]
  exact ⟨rfl, rfl⟩

theorem distinct_params {a b c : F} {u v w : QuinticCirclePoint}
    (hu : onCircle a u) (hv : onCircle b v) (hw : onCircle c w)
    (diff : Different u v w) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨fun h => diff.1 (onCircle_unique hu (h ▸ hv)),
    fun h => diff.2.1 (onCircle_unique hu (h ▸ hw)),
    fun h => diff.2.2 (onCircle_unique hv (h ▸ hw))⟩

theorem lookup_map_event {H : Bytes → Block} (xs : List Bytes) {x : Bytes} {d : Digest}
    (h : (xs.map (event H)).lookup x = some d) : d = value (H x) := by
  induction xs with
  | nil => simp at h
  | cons k xs ih =>
    simp only [List.map_cons, List.lookup_cons, event] at h
    split at h
    · rename_i heq
      have eq : x = k := by simpa using heq
      rw [Option.some.injEq] at h
      rw [← h, eq]
    · exact ih h

theorem history_lookup_eq {H : Bytes → Block} {ks : List Bytes} {x : Bytes} {d : Digest}
    (h : (Refine.history H ks).lookup x = some d) : d = value (H x) :=
  lookup_map_event ks.reverse h

theorem history_output_eq {H : Bytes → Block} {ks : List Bytes}
    (pos : Fin ks.reverse.length) :
    output (Refine.history H ks) pos = value (H (input (Refine.history H ks) pos)) := by
  let i := ks.reverse.length - (pos.val + 1)
  have lt : i < ks.reverse.length := by unfold i; omega
  have eq : entry (Refine.history H ks) pos = some (event H ks.reverse[i]) := by
    change ((ks.reverse.map (event H)).drop i).head? = _
    rw [List.head?_drop, List.getElem?_map, List.getElem?_eq_getElem lt]
    rfl
  simp only [output, input, eq, Option.getD_some, event]

theorem step_det {H : Bytes → Block} {ks : List Bytes} {x claims : Bytes} {stops : Stops}
    {j₁ j₂ : Script ks.reverse.length} {d u₁ u₂ : Digest} {r : ℕ}
    (h₁ : Sequential.step (Refine.history H ks) j₁ x claims stops d r = some u₁)
    (h₂ : Sequential.step (Refine.history H ks) j₂ x claims stops d r = some u₂) :
    absorbed (Refine.history H ks) j₁ r = absorbed (Refine.history H ks) j₂ r ∧ u₁ = u₂ := by
  unfold Sequential.step at h₁ h₂
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h₁ h₂
  obtain ⟨f₁, hf₁, _, hg₁, a₁, ha₁, hsq₁⟩ := h₁
  obtain ⟨f₂, hf₂, _, hg₂, a₂, ha₂, hsq₂⟩ := h₂
  rw [hf₁, Option.some.injEq] at hf₂
  subst f₂
  have inp₁ := guarded hg₁
  have inp₂ := guarded hg₂
  have ab₁ : absorbed (Refine.history H ks) j₁ r = value (H (octets d ++ f₁)) := by
    rw [absorbed, absorbPos, history_output_eq, inp₁]
  have ab₂ : absorbed (Refine.history H ks) j₂ r = value (H (octets d ++ f₁)) := by
    rw [absorbed, absorbPos, history_output_eq, inp₂]
  rw [history_lookup_eq ha₁] at hsq₁
  rw [history_lookup_eq ha₂] at hsq₂
  exact ⟨ab₁.trans ab₂.symm, Option.some.inj (hsq₁.symm.trans hsq₂)⟩

theorem foldlM_det {H : Bytes → Block} {ks : List Bytes} {x claims : Bytes} {stops : Stops}
    {j₁ j₂ : Script ks.reverse.length} {rs : List ℕ} {d z₁ z₂ : Digest}
    (h₁ : rs.foldlM (Sequential.step (Refine.history H ks) j₁ x claims stops) d = some z₁)
    (h₂ : rs.foldlM (Sequential.step (Refine.history H ks) j₂ x claims stops) d = some z₂) :
    (∀ r ∈ rs, absorbed (Refine.history H ks) j₁ r = absorbed (Refine.history H ks) j₂ r) ∧
    z₁ = z₂ := by
  induction rs generalizing d with
  | nil =>
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h₁ h₂
    exact ⟨fun _ h => False.elim (List.not_mem_nil h), h₁.symm.trans h₂⟩
  | cons r rs ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h₁ h₂
    obtain ⟨u₁, hu₁, rest₁⟩ := h₁
    obtain ⟨u₂, hu₂, rest₂⟩ := h₂
    obtain ⟨hab, hu⟩ := step_det hu₁ hu₂
    subst u₂
    obtain ⟨hrest, hz⟩ := ih rest₁ rest₂
    refine ⟨fun r' hr' => ?_, hz⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact hab
    · exact hrest r' hr'

theorem parse_det {H : Bytes → Block} {ks : List Bytes} {x claims data : Bytes} {stops : Stops}
    {j₁ j₂ : Script ks.reverse.length} {z₁ z₂ : Digest}
    (h₁ : parseProof (Refine.history H ks) j₁ x claims stops data = some z₁)
    (h₂ : parseProof (Refine.history H ks) j₂ x claims stops data = some z₂) :
    (∀ r ∈ rows, absorbed (Refine.history H ks) j₁ r = absorbed (Refine.history H ks) j₂ r) ∧
    z₁ = z₂ := by
  unfold parseProof at h₁ h₂
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h₁ h₂
  obtain ⟨_, _, _, _, a₁, ha₁, fold₁⟩ := h₁
  obtain ⟨_, _, _, _, a₂, ha₂, fold₂⟩ := h₂
  rw [history_lookup_eq ha₁] at fold₁
  rw [history_lookup_eq ha₂] at fold₂
  exact foldlM_det fold₁ fold₂

theorem probe_ordinary_eq {H : Bytes → Block} {ks : List Bytes} {x c pub : Bytes}
    {s : Stops} {z : Digest} {l : List (Fin ks.reverse.length)}
    {log : Recorded (Refine.history H ks) basisF l}
    (ord : OrderedStates (Refine.history H ks) ks.reverse.length)
    (uniq : Uncontested basisF (Refine.history H ks) ks.reverse.length)
    (ok : parseProof (Refine.history H ks) (script log) x c s pub = some z)
    {i : Test} (single : Single i) (k : Fin (v2 basisF i).count)
    (j : Fin (width i)) (hj : j.val = 0)
    {d : Block} (hab : absorbed (Refine.history H ks) (script log) (ordinaryRow i k.val) = value d) :
    probe basisF (Refine.history H ks) (script log i (coord i k.val)).pos i k j =
      some (value (H (suffix d 1))) := by
  obtain ⟨mem, hr, stage, adr, eq⟩ := ordinary_table (e := basisF) i single k
  obtain ⟨o, u, hsq⟩ := row_origin ord log ok mem
  obtain ⟨a, b, d', f, g⟩ := hr
  simp only [squeezeRow, a, b, d', f, g, or_self, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at hsq
  obtain ⟨_, gu, _⟩ := hsq
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (guarded gu)
  have hval : v = value (H (suffix d 1)) := by
    have := history_lookup_eq hv
    rw [hab] at this
    exact this
  have p := read_at ord uniq (at_first o) (by decide) (tail := []) (by decide)
    (addr_eq basisF k j stage (by rw [hj]; exact adr)) hv
  rw [hval] at p
  have shift := congrArg (fun q => (script log q.1 q.2).pos) eq
  dsimp only at shift
  unfold startPos at p
  split_ifs at p shift <;> rw [← shift] <;> exact p

theorem probe_fold_eq {H : Bytes → Block} {ks : List Bytes} {x c pub : Bytes}
    {s : Stops} {z : Digest} {l : List (Fin ks.reverse.length)}
    {log : Recorded (Refine.history H ks) basisF l}
    (ord : OrderedStates (Refine.history H ks) ks.reverse.length)
    (uniq : Uncontested basisF (Refine.history H ks) ks.reverse.length)
    (ok : parseProof (Refine.history H ks) (script log) x c s pub = some z)
    {r : ℕ} (hr : r = 32 ∨ r = 33) {i : Test} (stage : (stageOf r).1 = i)
    (k : Fin (v2 basisF i).count) (lt : k.val < 2)
    (j : Fin (width i)) (hj : j.val = 0)
    {d : Block} (hab : absorbed (Refine.history H ks) (script log) r = value d) :
    probe basisF (Refine.history H ks) (startPos (script log) r) i k j =
      some (value (H (drawKey d k.val.toUInt8))) := by
  obtain ⟨o, u, hsq⟩ := row_origin ord log ok (r := r) (by rcases hr with rfl | rfl <;> decide)
  simp only [squeezeRow, show r ≠ 34 by omega, show r ≠ 27 by omega, show r ≠ 30 by omega,
    hr, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hsq
  obtain ⟨_, gu, _⟩ := hsq
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (guarded gu ⟨k.val, lt⟩)
  have hval : v = value (H (drawKey d k.val.toUInt8)) := by
    have := history_lookup_eq hv
    rw [hab] at this
    exact this
  have adr : position r [1, k.val.toUInt8] 0 = some (k.val, j.val) := by
    simp only [position, hr, ↓reduceIte, UInt8.toNat_ofNat_of_lt' (show k.val < 256 by omega), hj]
  have p := read_at ord uniq (at_first o) (by decide) (tail := [k.val.toUInt8]) (by simp)
    (addr_eq basisF k j stage adr) hv
  rw [hval] at p
  exact p

theorem probe_affine_eq {H : Bytes → Block} {ks : List Bytes} {x c pub : Bytes}
    {s : Stops} {z : Digest} {l : List (Fin ks.reverse.length)}
    {log : Recorded (Refine.history H ks) basisF l}
    (ord : OrderedStates (Refine.history H ks) ks.reverse.length)
    (uniq : Uncontested basisF (Refine.history H ks) ks.reverse.length)
    (ok : parseProof (Refine.history H ks) (script log) x c s pub = some z)
    (k : Fin 58) {d : Block} (hab : absorbed (Refine.history H ks) (script log) 30 = value d) :
    probe basisF (Refine.history H ks) (script log .affineBatch 0).pos .affineBatch k (0 : Fin 1) =
      some (value (H (affineKey d (k.val / 2 + 1) (k.val % 2).toUInt8))) := by
  obtain ⟨o, u, hsq⟩ := row_origin ord log ok (r := 30) (by decide)
  simp only [squeezeRow, show ¬(30 : ℕ) = 34 by decide, show ¬(30 : ℕ) = 27 by decide, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at hsq
  obtain ⟨_, gu, _⟩ := hsq
  let i : Fin 29 := ⟨k.val / 2, by omega⟩
  let j : Fin 2 := ⟨k.val % 2, by omega⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (guarded gu i j)
  have hval : v = value (H (affineKey d (k.val / 2 + 1) (k.val % 2).toUInt8)) := by
    have := history_lookup_eq hv
    rw [hab] at this
    exact this
  have adr : position 30 [1, (i.val + 1).toUInt8, j.val.toUInt8] 0 = some (k.val, 0) := by
    simp only [position, show ¬(30 : ℕ) = 27 by decide, ↓reduceIte,
      UInt8.toNat_ofNat_of_lt' (show i.val + 1 < 256 by omega),
      UInt8.toNat_ofNat_of_lt' (show j.val < 256 by omega)]
    rw [ite_eq_left ⟨trivial, by omega, j.isLt⟩]
    unfold i j
    simp only [Nat.add_sub_cancel]
    rw [show 2 * (k.val / 2) + k.val % 2 = k.val by omega]
  have p := read_at ord uniq (at_first o) (by decide)
    (tail := [(i.val + 1).toUInt8, j.val.toUInt8]) (by simp)
    (addr_eq basisF (i := .affineBatch) k (0 : Fin 1) rfl adr) hv
  rw [hval] at p
  exact p

#print axioms absF_injective
#print axioms onCircle_unique
#print axioms distinct_params
#print axioms history_lookup_eq
#print axioms history_output_eq
#print axioms step_det
#print axioms foldlM_det
#print axioms parse_det
#print axioms probe_ordinary_eq
#print axioms probe_fold_eq
#print axioms probe_affine_eq
end
end V2.Refine.OnlineProof
