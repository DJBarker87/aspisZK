import AspisCampaignTerminalAtoms

/-! Exact address geometry; no assumption that an address is decoded. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.Terminal
open FS FS2 FS2.Duplex AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

theorem node_shape_iff (a : Bytes) :
    (∃ children : BinMerkle32Path.Children, a = BinMerkle32Path.nodeInput children) ↔
      a.length = 65 ∧ a.head? = some 18 := by
  constructor
  · rintro ⟨children,rfl⟩
    exact ⟨BinMerkle32Path.nodeInput_length children, rfl⟩
  · rintro ⟨hlen,hhead⟩
    cases a with
    | nil => simp at hlen
    | cons first rest =>
      have hf : first = 18 := by simpa using hhead
      subst first
      have hr : rest.length = 64 := by simpa using hlen
      let children : BinMerkle32Path.Children := fun c b =>
        rest[c.val*32+b.val]'(by omega)
      refine ⟨children, congrArg (List.cons 18) ?_⟩
      symm
      change List.ofFn (BinMerkle32Path.childByte children) = rest
      apply List.ext_getElem
      · simp [hr]
      · intro i hi hj
        have hi64 : i < 64 := by simpa using hi
        simp only [List.getElem_ofFn]
        dsimp [BinMerkle32Path.childByte, children]
        congr 1
        omega

/-- Every label has the same geometric possibility; row-specific codec and
decoder restrictions must be established separately. -/
theorem absorb_node_iff (s : State) (label : AspisV8R19.DuplexFrames.Byte) (data : Bytes) :
    (∃ children : BinMerkle32Path.Children,
      absorb (bytes s) label data = BinMerkle32Path.nodeInput children) ↔
        data.length = 31 ∧ s 0 = 18 := by
  rw [node_shape_iff]
  have hb : (bytes s).head? = some (s 0) := by simp [bytes, List.ofFn_succ]
  have hs : bytes s ≠ [] := by
    intro he
    have hl := bytes_length s
    simp [he] at hl
  simp only [absorb, List.length_append, bytes_length, List.length_cons, List.length_nil]
  rw [List.head?_append_of_ne_nil hs, List.head?_append_of_ne_nil (by
    intro he
    have hl := congrArg List.length he
    simp [bytes_length] at hl), hb]
  simp only [Option.some.injEq]
  omega

#print axioms node_shape_iff
#print axioms absorb_node_iff
end AspisCampaign.Terminal
end
