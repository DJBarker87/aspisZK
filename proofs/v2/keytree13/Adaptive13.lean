import Tree13
import Split13
import ClientTenBound15

noncomputable section
namespace V2.KeysProof.R13
open Aeneas.Std AspisTree13
open ZK3.Campaign.Seeded.Online

inductive Request (D : Type)
  | address (index : U32)
  | change (salt : D)
  | owner (index : U32)
  | viewing
  | tag

inductive Reply (D : Type)
  | key (d : Option D)
  | pair (x : B32 × B32)
  | tag (t : B32)

variable {D I V : Type} (H : Bytes → Bytes → B32) (dk : B32 → D) (own : D → D)
  (encode : D → Bytes) (m : B32)

def rust : Request D → Result (Reply D)
  | .address i => do let z ← nk_addr copySeed (primitives H dk own encode) m i; .ok (.key z)
  | .change s => do let z ← nk_chg copySeed (primitives H dk own encode) m s; .ok (.key (some z))
  | .owner i => do let z ← owner_addr copySeed (primitives H dk own encode) m i; .ok (.key z)
  | .viewing => do let z ← viewing_keys copySeed (primitives H dk own encode) m; .ok (.pair z)
  | .tag => do let z ← tag_key copySeed (primitives H dk own encode) m; .ok (.tag z)

def model (q : Request D) : Reply D :=
  let ps := prkS H (spendRoot H m)
  match q with
  | .address i => .key (if i.val < maxAddress then some (dk (nkSeedAddr H ps i.val)) else none)
  | .change s => .key (some (dk (nkSeedChg H ps (encode s))))
  | .owner i => .key (if i.val < maxAddress then some (ownerAddr H dk own ps i.val) else none)
  | .viewing => .pair (viewBranch H (prkV H (spendRoot H m)))
  | .tag => .tag (tagKey H ps)

theorem answer (q : Request D) : rust H dk own encode m q = .ok (model H dk own encode m q) := by
  obtain ⟨_,_,v,t⟩ := roots H dk own encode m
  cases q <;> simp only [rust, model, address, change, owner, v, t, bind_ok]

/-- Local derivations can depend on earlier keys, external hash replies and payment results.
The two counters charge external queries and proof requests exactly as in Wire.Client. -/
inductive Script (D I V : Type) : Nat → Nat → Type
  | done (v : PMF V) : Script D I V 0 0
  | ask {n r} (b : Sound.RO.Exchange.Bytes) (k : Sound.RO.Digest → Script D I V n r) :
      Script D I V n (r+1)
  | pay {n r} (i : I) (k : Wire.Result → Script D I V n r) : Script D I V (n+1) r
  | derive {n r} (q : Request D) (k : Reply D → Script D I V n r) : Script D I V n r

def compile (oracle : Request D → Reply D) : {n r : Nat} →
    Script D I V n r → Wire.Client I V n r
  | _,_,.done v => .done v
  | _,_,.ask b k => .ask b fun z => compile oracle (k z)
  | _,_,.pay i k => .pay i fun z => compile oracle (k z)
  | _,_,.derive q k => compile oracle (k (oracle q))

/-- Select the unique successful return of the translated call. -/
def translated (q : Request D) : Reply D :=
  Classical.choose (show ∃ a, rust H dk own encode m q = .ok a from ⟨_, answer H dk own encode m q⟩)

theorem adaptive {n r : Nat} (s : Script D I V n r) :
    compile (translated H dk own encode m) s = compile (model H dk own encode m) s := by
  have e : translated H dk own encode m = model H dk own encode m := by
    funext q
    have a := Classical.choose_spec
      (show ∃ a, rust H dk own encode m q = .ok a from ⟨_, answer H dk own encode m q⟩)
    have b := a.symm.trans (answer H dk own encode m q)
    rw [Result.ok.injEq] at b
    exact b
  rw [e]

structure Report (V : Type) where
  output : V
  parts : List Split.Part
  outcomes : List Split.Outcome
  inputs : List Bytes

def disclosure (z : B32 × Report V) :=
  let tk := tagKey H (prkS H (spendRoot H z.1))
  (z.2.output, Split.observe z.2.parts z.2.outcomes, z.2.inputs.map (tag24 H tk))

theorem reportPredecessor (v : Report V) (i : Nat)
    (sent : i + 1 < (Split.observe v.parts v.outcomes).2.2) :
    i < (Split.observe v.parts v.outcomes).2.1 := by
  have gap := (Split.abort v.parts v.outcomes).2.2
  unfold Split.observe at sent ⊢
  dsimp only at sent ⊢
  omega

#print axioms reportPredecessor
#print axioms answer
#print axioms adaptive
end V2.KeysProof.R13
