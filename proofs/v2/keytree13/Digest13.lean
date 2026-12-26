import Oracle13

noncomputable section
namespace V2.KeysProof.R13.Identity
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical

abbrev P31 := 2147483647
abbrev Quad := Fin 256 × Fin 256 × Fin 256 × Fin 256
abbrev Raw := B32 → Fin 10 → Fin 8 → Quad
abbrev High := B32 → Fin 10 → Fin 8 → Fin 2

def little (x : Quad) : Nat :=
  x.1.val + 256*x.2.1.val + 65536*x.2.2.1.val + 16777216*x.2.2.2.val

def low (x : Quad) := little x % 2147483648
def readWord (x : Quad) : Option (Fin P31) :=
  if h : low x < P31 then some ⟨low x,h⟩ else none

def splitWord (x : Quad) : Option (Fin P31) × Fin 2 :=
  (readWord x, ⟨little x / 2147483648, by unfold little; omega⟩)

def pack (a : Option (Fin P31) × Fin 2) : Quad :=
  let u := (a.1.map Fin.val).getD P31 + 2147483648 * a.2.val
  (⟨u%256,by omega⟩, ⟨u/256%256,by omega⟩, ⟨u/65536%256,by omega⟩, ⟨u/16777216%256,by omega⟩)

theorem unpack (x : Quad) : pack (splitWord x) = x := by
  have h : ((readWord x).map Fin.val).getD P31 = low x := by
    unfold readWord
    split
    · rfl
    · rename_i h
      change P31 = low x
      unfold low P31 at *
      omega
  simp only [pack,splitWord,h,low,Nat.mod_add_div]
  rcases x with ⟨a,b,c,d⟩
  simp only [little,Prod.mk.injEq,Fin.ext_iff]
  omega

def decoded (x : Raw) : Oracle P31 := fun s j k => readWord (x s j k)

def readWordEquiv : Quad ≃ Option (Fin P31) × Fin 2 :=
  Equiv.ofBijective splitWord (Fintype.bijective_iff_injective_and_card splitWord |>.mpr
    ⟨Function.LeftInverse.injective unpack, by
      simp only [Fintype.card_prod,Fintype.card_option,Fintype.card_fin,P31]⟩)

def rawEquiv : Raw ≃ Oracle P31 × High where
  toFun x := (decoded x, fun s j k => (splitWord (x s j k)).2)
  invFun z := fun s j k => readWordEquiv.symm (z.1 s j k,z.2 s j k)
  left_inv x := by
    funext s j k
    exact readWordEquiv.symm_apply_apply _
  right_inv z := by
    apply Prod.ext
    · funext s j k
      exact congrArg Prod.fst (readWordEquiv.apply_symm_apply (z.1 s j k,z.2 s j k))
    · funext s j k
      exact congrArg Prod.snd (readWordEquiv.apply_symm_apply (z.1 s j k,z.2 s j k))

theorem bytesLaw {n q : ℕ} {V : Type} (r : Vector P31 n → Reader P31 V q) (short : PMF V) :
    Close ((uniformOfFintype Raw).bind fun b =>
      (uniformOfFintype (Seeds n)).bind (realRead r short (decoded b)))
      ((uniformOfFintype (Oracle P31)).bind fun base =>
        (uniformOfFintype (Vector P31 n)).bind fun x => Reader.eval base (r x)) (loss P31 n q) := by
  let f := fun z : Oracle P31 × High =>
    (uniformOfFintype (Seeds n)).bind (realRead r short z.1)
  change Close ((uniformOfFintype Raw).bind fun b => f (rawEquiv b)) _ _
  rw [V2.SimSound3.bind_uniform_equiv rawEquiv f, ← V2.SimSound3.uniform_prod_bind]
  simp only [f,PMF.bind_const]
  exact oracleLaw r short

#print axioms unpack
#print axioms bytesLaw
end V2.KeysProof.R13.Identity
