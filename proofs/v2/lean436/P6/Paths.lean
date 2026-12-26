import P6.Trace

open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.Sound.RO.Exchange

variable {Q : ℕ} {u : User} {e : Fin orderF ≃ F} {t : Trace}
variable {l : Log Bytes (Raw (v2 e))} (v : Lift e u Q t l)

theorem firstOffer {x y} (mem : (x,y) ∈ t) :
    ∃ i : Fin Q, Initial u v.offers i ∧ keyAt u v.offers i = x ∧ v.offers i = y := by
  have endLog : prefixLog u v.offers Q le_rfl = t := by
    rw [prefixLog,Nat.sub_self]
    simp only [Nat.zero_add]
    exact v.byteLog
  rw [← endLog] at mem
  obtain ⟨i,_,ok,k,w⟩ := observed _ _ _ _ _ _ mem
  exact ⟨i,ok,k,w⟩

theorem longSlot (r a : ℕ) (x : Bytes) (len : 36 ≤ x.length) :
    slot e r (x.drop 32) a = none := by
  have gt : 4 ≤ (x.drop 32).length := by rw [List.length_drop]; omega
  have no (s : Bytes) (h : 4 ≤ s.length) : position r s a = none := by
    cases s with
    | nil => simp at h
    | cons b s =>
      cases s with
      | nil => simp at h
      | cons c s =>
        cases s with
        | nil => simp at h
        | cons d s =>
          cases s with
          | nil => simp at h
          | cons => simp [position]
  simp only [slot,no _ gt,bind,Option.bind]

theorem plain (i : Fin Q) (len : 36 ≤ (keyAt u v.offers i).length) :
    v.offers i = (v.calls i).1 := by
  have no : proposed e u i (past i v.offers) = none := by
    unfold proposed
    simp only [keyAt] at len
    simp only [longSlot _ _ _ len,bind,Option.bind]
    split <;> rfl
  rw [v.link,once]
  split <;> simp [no]

include v in
theorem ordinary {x y} (mem : (x,y) ∈ t) (len : 36 ≤ x.length) :
    ∃ pre z, At l pre (parse x) (y,z) := by
  obtain ⟨i,init,k,w⟩ := firstOffer v mem
  subst x y
  rw [plain v i len]
  have atCall := first (fun _ j => parse (keyAt u v.offers j)) v.calls i
    (fun j hj h => init j hj (distinct h))
  unfold keyAt at atCall
  rw [v.groupedLog] at atCall
  exact ⟨_,_,atCall⟩

/-- A path verified against the byte oracle, root first. -/
def Checked (t : Trace) (d : Digest) : List Bool → Bytes → Prop
  | [], x => leaf x ∧ (x,d) ∈ t
  | b::bs,x => ∃ a c, (branch a c,d) ∈ t ∧ Checked t (if b then c else a) bs x

theorem leafParsed (x : Bytes) (h : leaf x) : parse x = .leaf x ∧ 36 ≤ x.length := by
  have lt : 194 ≤ x.length := by unfold leaf at h; rcases h with h|h <;> omega
  have ne : x ≠ branch (digest x 2) (digest x 34) := by
    intro eq
    have size := congrArg List.length eq
    simp [branch,octets] at size
    omega
  rw [parse,if_neg ne,if_pos h]
  exact ⟨rfl,by omega⟩

theorem pieces (a b : Digest) :
    digest (branch a b) 2 = a ∧ digest (branch a b) 34 = b := by
  have sz (d : Digest) : (octets d).length = 32 := by simp [octets]
  have chunk (d : Digest) (i : Fin 32) :
      (octets d)[i.val]? = some (((finFunctionFinEquiv (m := 256) (n := 32)).symm d i).val.toUInt8) := by
    rw [List.getElem?_eq_getElem (by rw [sz]; exact i.isLt)]
    simp only [octets,List.getElem_ofFn]
  have firstPart (i : Fin 32) : (branch a b)[2+i.val]? = (octets a)[i.val]? := by
    rw [branch,List.append_assoc,List.getElem?_append_right (by simp),
      show 2+i.val - ([0x52,2] : Bytes).length = i.val by simp,
      List.getElem?_append_left (by rw [sz]; exact i.isLt)]
  have secondPart (i : Fin 32) : (branch a b)[34+i.val]? = (octets b)[i.val]? := by
    rw [branch,List.getElem?_append_right (by simp [sz])]
    simp [sz]
  constructor <;> unfold digest <;> apply (Equiv.eq_symm_apply _).mp <;>
    funext i <;> apply Fin.ext <;>
    simp only [firstPart,secondPart,chunk,Option.getD_some] <;> exact UInt8.toNat_ofNat_of_lt' (Fin.isLt _)

include v in
theorem path {d bs x} (h : Checked t d bs x) : Opens l d bs x := by
  induction bs generalizing d with
  | nil =>
    obtain ⟨ok,mem⟩ := h
    obtain ⟨eq,len⟩ := leafParsed x ok
    obtain ⟨_,z,newer,f⟩ := ordinary v mem len
    rw [Opens,f,eq]
    exact ⟨z,by simp⟩
  | cons b bs ih =>
    obtain ⟨a,c,mem,tail⟩ := h
    obtain ⟨_,z,newer,f⟩ := ordinary v mem (by simp [branch,octets])
    have eq : parse (branch a c) = .parent a c := by
      rw [parse,(pieces a c).1,(pieces a c).2,if_pos rfl]
    refine ⟨a,c,z,?_,ih tail⟩
    rw [f,eq]
    simp

#print axioms firstOffer
#print axioms longSlot
#print axioms plain
#print axioms ordinary
#print axioms leafParsed
#print axioms pieces
#print axioms path
end V2.Sound.RO.Exchange
