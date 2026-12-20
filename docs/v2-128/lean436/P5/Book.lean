import P5.Predecessor

open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.Sound.RO.Exchange
open IOP

variable {X : Type} (D : Geometry M F G)
local notation "m" => Record.excluded
local notation "S" => Game D m

/-- For registration at a single transcript the prover can replay the
completed messages independently of all unused challenges. -/
def constant (T : Messages M F G) : Prover D m where
  base := T.base
  mask := T.mask
  helpers _ := T.helpers
  total _ := T.total
  semantic _ i _ := T.semantic i
  claims _ i := T.answers ⟨i.val,by omega⟩
  endpoints _ i := T.answers ⟨4+i.val,by omega⟩
  inactive _ := T.inactive
  first _ := T.first
  V _ := T.V
  second _ := T.second
  final _ := T.final
  certificate _ i _ := T.certificate i

theorem playback (T : Messages M F G) (w : Coins D m) :
    IOP.run D m (constant D T) w = T := by
  have h : (fun j : Fin 7 => if h : j.val < 4 then T.answers ⟨j.val,by omega⟩
      else T.answers ⟨4+(j.val-4),by omega⟩) = T.answers := by
    funext j
    split
    · rfl
    · exact congrArg T.answers (Fin.ext (by dsimp; omega))
  simp only [IOP.run,constant,h]

structure Snapshot where
  T : Messages M F G
  w : Coins D m
  auxiliary : ∀ i, (S i).message

/-- Exactly the previously committed words and scalars read by
registration. Only the final coefficient message is needed at row 34. -/
def Inputs (z : Snapshot D) (T : Messages M F G) (w : Coins D m) (i : Test) : Prop :=
  let h := z.T.base = T.base ∧ z.T.mask = T.mask ∧ z.T.helpers = T.helpers
  match i with
  | .ood | .affineBatch => h
  | .fold₀ => h ∧ z.w .affineBatch = w .affineBatch
  | .fold₁ => z.T.V = T.V
  | .queries => h ∧ z.T.V = T.V ∧ z.T.final = T.final ∧
      z.w .affineBatch = w .affineBatch ∧ z.w .fold₀ = w .fold₀ ∧ z.w .fold₁ = w .fold₁
  | _ => True

variable (C : Codes D)

def frozenMessage (z : Snapshot D) (i : Test) : (S i).message :=
  play S (register D m C (constant D z.T) (fun j _ => z.auxiliary j)) i z.w

theorem freeze (z : Snapshot D) (T : Messages M F G) (w : Coins D m)
    (p : Strategy S) (i : Test) (hi : Inputs D z T w i)
    (hp : play S p i w = z.auxiliary i) :
    frozenMessage D C z i = play S (register D m C (constant D T) p) i w := by
  cases i
  case copy | theta | equality | mu | eta | masked | kappa | residual | finalBatch | finalRounds =>
    exact hp.symm
  · obtain ⟨b,d,h⟩ := hi
    apply congrArg (fun R => (circle_candidates _
      (D.b.injective.comp (distinctNodes D C)) R).choose)
      (show received D m (constant D z.T) (by decide) (before S .ood z.w) =
        received D m (constant D T) (by decide) (before S .ood w) from ?_)
    funext x j
    simp only [received,constant,b,d,h]
  · obtain ⟨b,d,h⟩ := hi
    unfold play at hp
    simp only [frozenMessage,play,register,received,constant,b,d,h]
    rw [hp]
  · obtain ⟨⟨b,d,h⟩,g⟩ := hi
    unfold play at hp
    simp only [frozenMessage,play,register,initialChannels,received,constant,
      hp,coefficients,before,b,d,h,g]
    rfl
  · change z.T.V = T.V at hi
    unfold play at hp
    simp only [frozenMessage,play,register,laterChannels,constant,hi,hp]
    rfl
  · obtain ⟨⟨b,d,h⟩,v,y,g,u,a⟩ := hi
    simp only [frozenMessage,play,register,successes,initialChannels,laterChannels,received,
      constant,coefficients,before,b,d,h,g,v,y,u,a]
    rfl

abbrev Reader (X : Type) := Log Bytes X → List (Cell X) → Key Bytes → Snapshot D

/-- Fill the sumcheck message with constant functions of its dummy
prefix. The actual prefix was already available before this read. -/
def pin (i : Test) (z : (S i).message) : (S i).message :=
  match i with
  | .masked => (⟨fun j _ => (z : Rounds F).sent j 0,
      fun j v _ => (z : Rounds F).truth j v 0⟩ : Rounds F)
  | .finalRounds => (fun j _ => (z : Sequence F G 6 1 2) j 0 : Sequence F G 6 1 2)
  | _ => z

def book (reader : Reader D X) : Book S Bytes X :=
  fun pre key i => pin D i (frozenMessage D C (reader pre (ancestors 246 pre key) key) i)

#print axioms playback
#print axioms freeze
end V2.Sound.RO.Exchange
