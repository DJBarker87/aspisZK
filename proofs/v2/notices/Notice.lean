import Std

/- The key tree uses the byte convention of keysproof/KeyTreeModel.lean.
   A fixed-length HKDF expansion takes its first HMAC block. -/
namespace V2.Notice

abbrev Bytes := List Nat
abbrev Seed := Fin 32 → Fin 256
def bytes (s : Seed) := List.ofFn fun i => (s i).val
def ascii (s : String) := s.toList.map Char.toNat
abbrev Hmac := Bytes → Bytes → Seed
def expand (h : Hmac) (k : Seed) (label : Bytes) := h (bytes k) (label ++ [1])

def incoming (h : Hmac) (master : Seed) : Seed :=
  let spend := expand h (h (ascii "aspis:v2:keytree:v1") (bytes master))
    (ascii "aspis:v2:keytree:v1:spend")
  let salt := ascii "aspis:v2:keytree:v1:view-salt"
  let view := expand h (h salt (bytes spend)) (ascii "aspis:v2:keytree:v1:view")
  h salt (bytes view)

def label (handle : Seed) := ascii "aspis:v2:notice:1:key" ++ bytes handle
def noticeKey (h : Hmac) (master handle : Seed) := expand h (incoming h master) (label handle)

theorem distinctInputs (a b : Seed) (hne : a ≠ b) :
    label a ≠ label b ∧ label a ≠ ascii "aspis:v2:keytree:v1:xwing" ∧
    label a ≠ ascii "aspis:v2:keytree:v1:change-envelope" := by
  have len : (label a).length = 53 := by
    simp only [label, bytes, List.length_append, List.length_ofFn]
    decide
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have eq := List.append_cancel_left he
    apply hne
    funext i
    apply Fin.ext
    have hi := congrArg (fun xs : Bytes => xs[i.val]?) eq
    simpa only [bytes, List.getElem?_ofFn, dite_eq_left i.isLt, Option.some.injEq] using hi
  · intro e
    rw [e] at len
    contradiction
  · intro e
    rw [e] at len
    contradiction

/- A malicious mailbox can choose a different page after every public request.
   A poll discloses neither the local matches nor a cursor. The caller supplies
   a common schedule, including skipped ticks, and common transport metadata. -/
structure Request where
  tick : Nat
  metadata : Bytes
  method : String := "GET"
  path : String := "/notices/v1"

def transcript {S : Type} (reply : List Request → Bytes)
    (consume : S → Bytes → S) (localState : S) (history : List Request) :
    List (Nat × Bytes) → List Request
  | [] => history
  | (tick, info) :: rest =>
    let next := history ++ [{tick, metadata := info}]
    transcript reply consume (consume localState (reply next)) next rest

theorem samePolls {S : Type} (reply : List Request → Bytes)
    (consume : S → Bytes → S) (a b : S) (history : List Request) (schedule : List (Nat × Bytes)) :
    transcript reply consume a history schedule = transcript reply consume b history schedule := by
  induction schedule generalizing a b history with
  | nil => rfl
  | cons tick rest ih => cases tick; exact ih _ _ _

/- Losses are numerators in units of 2⁻²⁵⁶. A trial has m equally likely
   random tapes. Count successes of the same adaptive observer on each game. -/
def pairs (n : Nat) := n * (n - 1) / 2
def kem (n d t : Nat) := n * (t + d) * 2^76 + t + n + d
def derive (n t : Nat) := n * t + pairs n * 2^64 + pairs (t+n)
def aead (n d t : Nat) := n * t + 8 * 88 * d * 2^150
def envelope (n d t : Nat) := 2 * kem n d t + derive n t + aead n d t
def prf (q t : Nat) := t + pairs q * 2^64 + pairs (t+q)
def tree (n t : Nat) :=
  prf 1 t + prf 1 t + prf 2 t + prf (2^21+1) t + prf 1 t + prf 1 t + prf (n+2) t

def Close (m x y e : Nat) := x * 2^256 ≤ y * 2^256 + m * e ∧
                              y * 2^256 ≤ x * 2^256 + m * e

theorem Close.join {m x y z e f : Nat} (a : Close m x y e) (b : Close m y z f) :
    Close m x z (e+f) := by
  unfold Close at *
  rw [Nat.mul_add]
  constructor
  · rw [Nat.add_comm (m*e), ← Nat.add_assoc]
    exact Nat.le_trans a.1 (Nat.add_le_add_right b.1 _)
  · rw [← Nat.add_assoc]
    exact Nat.le_trans b.2 (Nat.add_le_add_right a.2 _)

theorem Close.reverse {m x y e : Nat} (a : Close m x y e) : Close m y x e := a.symm

/-- The seven key-tree comparisons use the same random-tape space.
    The last expansion now has two existing children and n invoice children. -/
structure Branch (m n t root leaves : Nat) where
  extracted : Nat
  spending : Nat
  roots : Nat
  spendChildren : Nat
  viewing : Nat
  incomingRoot : Nat
  extractMaster : Close m root extracted (prf 1 t)
  expandSpend : Close m extracted spending (prf 1 t)
  separateRoots : Close m spending roots (prf 2 t)
  expandSpending : Close m roots spendChildren (prf (2^21+1) t)
  expandView : Close m spendChildren viewing (prf 1 t)
  extractView : Close m viewing incomingRoot (prf 1 t)
  expandIncoming : Close m incomingRoot leaves (prf (n+2) t)

theorem Branch.bound {m n t x y : Nat} (h : Branch m n t x y) :
    Close m x y (tree n t) :=
  (((((h.extractMaster.join h.expandSpend).join h.separateRoots).join h.expandSpending).join
    h.expandView).join h.extractView).join h.expandIncoming

/-- Each premise compares adjacent experiments for the whole observable trace.
    The decryption budget includes hostile packets, retries and replays. -/
structure World (m n d t real ideal : Nat) where
  distinct : Nat
  independent : Nat
  randomSecret : Nat
  hiddenKey : Nat
  randomExpansion : Nat
  handles : Close m real distinct (pairs n)
  keyTree : Branch m n t distinct independent
  secrecy : Close m independent randomSecret (kem n d t)
  keyPrivacy : Close m randomSecret hiddenKey (kem n d t)
  kdf : Close m hiddenKey randomExpansion (derive n t)
  payload : Close m randomExpansion ideal (aead n d t)

def cost (n d t : Nat) := pairs n + tree n t + envelope n d t

theorem World.bound {m n d t x i : Nat} (w : World m n d t x i) :
    Close m x i (cost n d t) := by
  have e := ((w.secrecy.join w.keyPrivacy).join w.kdf).join w.payload
  rw [← Nat.two_mul] at e
  exact (w.handles.join w.keyTree.bound).join e

theorem assignmentPrivacy {m n d t x y ideal : Nat}
    (left : World m n d t x ideal) (right : World m n d t y ideal) :
    Close m x y (2 * cost n d t) := by
  rw [Nat.two_mul]
  exact left.bound.join right.bound.reverse

def budget := 2^96 + 2^48

/-- Compare upper expressions, independently of any actual distinguishing advantage.
Even one encapsulation and no decryption queries suffice for the first inequality. -/
theorem termsAtBudget :
    2^(256-128) < kem 1 0 budget ∧
    2^(256-64) < kem (2^20) (2^20) budget ∧
    2^(256-65) < derive (2^20) budget ∧
    2^(256-77) < aead (2^20) (2^20) budget := by
  decide

theorem operatingPoint :
    2 * envelope (2^20) (2^20) budget < 2^(256-61) ∧
    2 * cost (2^20) (2^20) budget < 2^(256-60) := by
  decide

#print axioms distinctInputs
#print axioms samePolls
#print axioms Branch.bound
#print axioms World.bound
#print axioms assignmentPrivacy
#print axioms termsAtBudget
#print axioms operatingPoint
end V2.Notice

namespace V2.Notice

/-- Work charged to the observer. The primitive games also pay the reduction overhead. -/
def work : Nat := 2^96

/-- Numerator for the two assignments of one message, with a KEM loss k in
    units of 2⁻²⁵⁶. The recipient is fixed and there is no opening oracle. -/
def packetAt (t k : Nat) := 2 * (k + derive 1 t + aead 1 0 t)
def packetLoss := packetAt budget

/-- Expand the quadratic term before bounding q² by q · 2^96.
    Charging the full overhead even at q = 1 leaves over 130 bits. -/
theorem packetRange (q : Nat) (pos : 0 < q) (cap : q ≤ work) :
    packetAt (q + 2^48) (kem 1 0 (q + 2^48)) * 2^130 < q * 2^256 := by
  unfold work at cap
  have sq := Nat.mul_le_mul_left q cap
  have pairsBound : pairs (q + 2^48 + 1) ≤ (q * 2^96 + q * (2 * 2^48 + 1) +
      (2^48 + 1) * 2^48) / 2 := by
    unfold pairs
    rw [Nat.add_sub_cancel, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  unfold packetAt kem derive aead
  rw [show pairs 1 = 0 by decide]
  omega

theorem packetBounds :
    2^192 < packetLoss (kem 1 0 budget) ∧
    10^6 * packetLoss (kem 1 0 budget) < 1000002 * 2^192 ∧
    packetLoss (kem 1 0 budget) * 2^159 < work * 2^256 ∧
    2^128 < packetLoss 0 := by
  decide

/- Published single-user comparisons, in the same units. See NOTICE128.md.
   seed is the SHAKE expansion loss per experiment. The other arguments
   are bounds for the reduced algorithms, including their extra work. -/
def viaDH (seed deltaN sdh qG qJ : Nat) :=
  2 * seed + 2 * deltaN + sdh + (qG + qJ + 2)

/-- CRYPTREC-EX-3502-2025, Theorem 4.2. Converting guessing bias to
    acceptance gap doubles both advantages and each additive error. -/
def mlGap (cpa deltaPKE q : Nat) := 3 * cpa + 2 * ((q + 1) * deltaPKE + q)

def viaML (seed cpa prf deltaPKE deltaKEM q : Nat) :=
  2 * seed + 2 * mlGap cpa deltaPKE q + 2 * prf + 2 * deltaKEM

theorem comparisonTerms :
    2^(256-84) < kem 1 0 budget ∧
    2^(256-65) < derive 1 budget ∧
    kem 1 0 budget < viaML 0 0 0 (2^92) 0 budget := by
  decide

/-- Sufficient budgets, not assertions about the strengths of the components.
    The ML route allows separate correctness bounds for K-PKE and ML-KEM. -/
theorem componentBudgets (seed deltaN sdh qG qJ cpa prf deltaPKE deltaKEM q : Nat) :
    (2 * seed + sdh ≤ 2^222 → deltaN ≤ 2^130 → qG + qJ ≤ budget →
       packetLoss (viaDH seed deltaN sdh qG qJ) * 2^128 < work * 2^256) ∧
    (2 * seed + 6 * cpa + 2 * prf ≤ 2^222 → deltaPKE ≤ 2^92 → deltaKEM ≤ 2^92 →
       q ≤ budget → packetLoss (viaML seed cpa prf deltaPKE deltaKEM q) * 2^128 <
         work * 2^256) := by
  have h (k : Nat) (hk : k ≤ 2^222 + 2^191) :
      packetLoss k * 2^128 < work * 2^256 := by
    apply Nat.lt_of_le_of_lt _ (show packetLoss (2^222 + 2^191) * 2^128 < work * 2^256 by decide)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.add_le_add_right hk _) _))
  constructor
  · intro hs hn hq
    apply h
    unfold viaDH
    unfold budget at hq
    omega
  · intro hs hp hk hq
    have he := Nat.mul_le_mul (Nat.add_le_add_right hq 1) hp
    apply h
    unfold viaML mlGap
    unfold budget at he hq
    omega

/-- With m equally likely tapes these inequalities mean
    |x/m − y/m| · 2^bits < work. They also cover equal counts. -/
def WorkBound (m x y bits : Nat) : Prop :=
  x * 2^bits < y * 2^bits + m * work ∧ y * 2^bits < x * 2^bits + m * work

theorem adaptiveWork {m n x y i : Nat} (hm : 0 < m) (hn : n = 1 ∨ n = 2^20)
    (left : World m n (2^20) budget x i) (right : World m n (2^20) budget y i) :
    WorkBound m x y 156 := by
  have bound : 2 * cost n (2^20) budget < 2^196 := by
    rcases hn with rfl | rfl <;> decide
  have step (a b : Nat) (hab : a * 2^256 ≤ b * 2^256 + m * (2 * cost n (2^20) budget)) :
      a * 2^156 < b * 2^156 + m * work := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2^100)
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc,
        show 2^156 * 2^100 = (2^256 : Nat) by decide,
        show work * 2^100 = (2^196 : Nat) by decide]
    exact Nat.lt_of_le_of_lt hab
      (Nat.add_lt_add_of_le_of_lt (Nat.le_refl _) (Nat.mul_lt_mul_of_pos_left bound hm))
  have hc := assignmentPrivacy left right
  exact ⟨step x y hc.1, step y x hc.2⟩

#print axioms packetRange
#print axioms packetBounds
#print axioms comparisonTerms
#print axioms componentBudgets
#print axioms adaptiveWork
end V2.Notice
