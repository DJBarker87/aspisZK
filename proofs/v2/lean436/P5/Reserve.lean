import P5.Grammar

open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.Sound.RO.Exchange

/-- Find the earliest state producer. Squeezes never produce states. -/
def producer (l : Trace) (d : Digest) : Option (ℕ × Bytes) :=
  match l with
  | [] => none
  | (x,y)::xs => producer xs d <|>
    if y = d ∧ ¬(33 ≤ x.length ∧ x.length ≤ 35 ∧ x[32]? = some 1)
    then some (xs.length,x) else none

/-- Only the prescribed sequence of empty records and single-byte
advances may draw from the first record's group. The copy group is
registered at the initial root, before the first empty absorption. -/
def back (l : Trace) (start : ℕ) : ℕ → ℕ → Bytes → Option ℕ
  | 0,i,x => do
    if ¬framed x start then none
    else if start = 0 then
      let (j,y) ← producer l (digest x 0)
      match parse y with
      | .ask .copy 0 _ _ _ => some j
      | _ => none
    else some i
  | n+1,_,x => do
    if ¬framed x (start+n+1) then none
    else
      let (_,a) ← producer l (digest x 0)
      if a.drop 32 ≠ [2] then none
      else
        let (j,y) ← producer l (digest a 0)
        back l start n j y

/-- Follow scan advances backwards. For prescribed empty records
two edges lead to the preceding absorption. -/
def locate (l : Trace) (d : Digest) (n : ℕ) : ℕ → Option (ℕ × ℕ × ℕ)
  | 0 => none
  | fuel+1 => do
    let (i,x) ← producer l d
    if x.drop 32 = [2] then locate l (digest x 0) (n+1) fuel
    else
      let r := row x
      if ¬framed x r ∨ (n ≠ 0 ∧ r ≠ 34) then none
      else if r ≤ 3 then return (← back l 0 r i x,r,n)
      else if 6 ≤ r ∧ r ≤ 14 then return (← back l 5 (r-5) i x,r,n)
      else some (i,r,n)

variable {Q : ℕ} (e : Fin orderF ≃ F) (u : User)

def history (i : Fin Q) (w : Words i.val) :=
  byteRun (fun n => u (Q-i.val+n)) i.val [] w

def request (i : Fin Q) (w : Words i.val) := u (Q-i.val-1) (history u i w)

def proposed : Route Q (Reservoir e Q) := fun i w => do
  let x := request u i w
  let (j,r,n) ← locate (history u i w) (digest x 0) 0 8
  let k ← slot e r (x.drop 32) n
  if hj : j < i.val then some (⟨j,hj.trans i.isLt⟩,k) else none

variable {J : Type}

def short (i j : Fin Q) (h : j < i) (w : Words i.val) : Words j.val :=
  fun k => w ⟨k.val,lt_trans k.isLt h⟩

/-- On an invalid graph no two requests can take the same reservation.
Use an ordinary word if a slot was already consumed. -/
def once (g : Route Q J) : Route Q J := fun i w =>
  if ∃ j, ∃ h : j < i, g j (short i j h w) = g i w then none else g i w

theorem origin (g : Route Q J) (i : Fin Q) (w : Words i.val) {k : J}
    (he : once g i w = some k) : g i w = some k := by
  unfold once at he
  split at he
  · contradiction
  · exact he

theorem unused (g : Route Q J) (w : Words Q) (i j : Fin Q) (lt : j < i) (k : J)
    (hi : once g i (past i w) = some k) : once g j (past j w) ≠ some k := by
  intro hj
  have eq := (origin g j _ hj).trans (origin g i _ hi).symm
  unfold once at hi
  rw [if_pos (by exact ⟨j,lt,eq⟩)] at hi
  contradiction

theorem previous {i : Fin Q} {w : Words i.val} {j : Reservoir e Q}
    (hj : once (proposed e u) i w = some j) : j.1 < i := by
  have h := origin _ i w hj
  unfold proposed at h
  dsimp only [bind,Option.bind] at h
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  cases h
  assumption

abbrev Group (Q : ℕ) := Tape (Raw (v2 e)) Q
abbrev Noise (Q : ℕ) := Fin Q → Pad e

def exposed (d : Noise e Q) (w : Group e Q) :=
  answers (once (proposed e u)) (supply e Q (w,d))

/-- The byte oracle answers arbitrary strings, including those that are
not part of the submitted transcript. -/
theorem oracleOffer (d : Noise e Q) (w : Group e Q) (i : Fin Q) :
    exposed e u d w i = (once (proposed e u) i (past i (exposed e u d w))).elim
      (w i).1 (fun j => bundle e ((w j.1).2,d j.1) j.2) :=
  reveal _ _ i (unused _ _ i)

/-- A verifier request can only consume the reserved coordinate. -/
def response (d : Noise e Q) (w : Group e Q) (i : Fin Q) : Option Digest :=
  (once (proposed e u) i (past i (exposed e u d w))).map
    (fun j => bundle e ((w j.1).2,d j.1) j.2)

theorem responseLaw (d : Noise e Q) (w : Group e Q) (i : Fin Q) (y : Digest) :
    response e u d w i = some y ↔
    (once (proposed e u) i (past i (exposed e u d w))).isSome ∧ exposed e u d w i = y := by
  unfold response
  conv => rhs; rhs; lhs; rw [oracleOffer]
  cases once (proposed e u) i (past i (exposed e u d w)) <;> simp

def reads (d : Noise e Q) (w : Group e Q) (i : Fin Q) :=
  parse (request u i (past i (exposed e u d w)))

theorem causal (d : Noise e Q) : Causal (reads e u d) := by
  intro i x y he
  have early (j : Fin Q) (lt : j < i) : exposed e u d x j = exposed e u d y j := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have hp : past j (exposed e u d x) = past j (exposed e u d y) :=
        funext fun l => ih ⟨l.val,l.isLt.trans j.isLt⟩ l.isLt (Nat.lt_trans l.isLt lt)
      rw [oracleOffer,oracleOffer e u d y,hp,he j lt]
      cases h : once (proposed e u) j (past j (exposed e u d y)) with
      | none => rfl
      | some k =>
        simp only [Option.elim_some,he k.1 ((previous e u h).trans lt)]
  have eq : past i (exposed e u d x) = past i (exposed e u d y) :=
    funext fun l => early ⟨l.val,l.isLt.trans i.isLt⟩ l.isLt
  rw [reads,reads,eq]

#print axioms origin
#print axioms unused
#print axioms previous
#print axioms oracleOffer
#print axioms responseLaw
#print axioms causal
end V2.Sound.RO.Exchange
