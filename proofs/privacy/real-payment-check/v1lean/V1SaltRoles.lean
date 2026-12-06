import V1SaltPath

noncomputable section
namespace V1Close
open PTOP.ComposeInstance44P PTOP.ComposeFactor33P
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
attribute [local irreducible] roleSet33

/-- Pure two-block role inclusion. Both programs and their returned values
are abstract, so checking this proof cannot unfold a concrete salt array. -/
theorem two_salt_block_roles {A B O : Type} (a : Nat)
    (p : Program Bytes State A) (q : Program Bytes State B) (f : A → B → O)
    (L : Nat) (hp : ∃ x, PPath p L x) (hq : ∃ y, PPath q L y)
    (b : Block33) (i : Nat) (hb : b = .c1Salts ∨ b = .c2Salts) (hi : i < L) :
    (a,b,i) ∈ roleSet33 (bind (mark33 a .c1Salts p 0) (fun x =>
      bind (mark33 a .c2Salts q 0) (fun y => .done (f x y)))) := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hq
  rcases hb with rfl | rfl
  · apply roleSet_bind_left44
    simpa only [Nat.zero_add] using mark_roles44 a .c1Salts hx 0 i hi
  · apply roleSet_bind_cont44 (PPath_mark44 a .c1Salts hx 0)
    apply roleSet_bind_left44
    simpa only [Nat.zero_add] using mark_roles44 a .c2Salts hy 0 i hi

#print axioms two_salt_block_roles
end V1Close
