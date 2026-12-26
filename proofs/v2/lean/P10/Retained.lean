import P10.Groups
import P9.Session

noncomputable section
namespace V2.ZK.Hybrid.Lazy
open scoped Classical
theorem compareSaved {K S V : Type} {U m a q : ℕ} [NeZero U]
    (h : History K U a) (pg : Program K U m) (s : Session K S V U m q)
    (x : Labels m U) (v : Visible m U) (hv : v = visible s x)
    (clean : Fresh h pg x)
    (entry : ∀ k y, s.saved v k = some y → ∃ i, pg.input i x = some k ∧ x i = y)
    (miss : ∀ j, s.saved v (query h s v j) = none →
      ∀ i, pg.input i x ≠ some (query h s v j)) :
    s.finish (walk s (lookup h pg x) (s.start v) q) = programmed h s x := by
  have eq (j : ℕ) (hj : j ≤ q) :
      walk s (lookup h pg x) ((s).start v) j =
        walk s (retained h s v) ((s).start v) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [walk,walk,ih (by omega)]
      let k := query h s v ⟨j,hj⟩
      have same : lookup h pg x k = retained h s v k := by
        unfold retained lookup
        cases he : (s).saved v k with
        | some y =>
          obtain ⟨i,hi,hy⟩ := entry k y he
          split
          · rename_i u
            rw [clean.1 _ i _ u.choose_spec hi,hy]; rfl
          · rename_i u
            exact (u ⟨i,hi⟩).elim
        | none =>
          split
          · rename_i u
            obtain ⟨i,hi⟩ := u
            exact (miss ⟨j,hj⟩ he i hi).elim
          · rfl
      exact congrArg ((s).update _) same
  have free : ¬∃ j, (s).saved v (h.prior j) ≠ none := by
    rintro ⟨j,hj⟩
    obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp hj
    obtain ⟨i,hi,_⟩ := entry _ y hy
    exact clean.2 i j hi
  rw [programmed,← hv,if_neg free]
  rw [eq q le_rfl,hv]
  rfl
end V2.ZK.Hybrid.Lazy

namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open PMF Sound.RO Sound.RO.Exchange
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096

variable {S V : Type} (p : Public) (d : Digest) (b : Payload) (f : Fin 8 → Frames)
  (r : Continuation S V) (q : ℕ) {a : ℕ} (h : History Bytes radix a)
local notation "s" => session p d b f r q
local notation "pg" => program p d b f
abbrev Events (a q : ℕ) := Exposure a ⊕ Group × Fin q

def eventAt (e : Events a q) (x : AllWords) : Prop :=
  match e with
  | .inl i => riskAt f h i x
  | .inr (g,j) => x (position g) = readField (query h s (Lazy.visible s x) j) g

theorem eventBound (e : Events a q) :
    avg (uniformOfFintype AllWords) (fun x => if eventAt p d b f r q h e x then 1 else 0) ≤
      1/(radix : ℝ) := by
  rcases e with i|⟨g,j⟩
  · exact small f h i
  refine guess (position g) (fun x => readField (query h s (Lazy.visible s x) j) g)
    ?_ _ (fun _ hx => hx)
  intro x y he
  have eq : Lazy.visible s x = Lazy.visible s y := by
    funext i
    by_cases hi : i = position g
    · subst i
      have hid : (s).hide (position g) := concealed g
      simp only [Lazy.visible,hid,if_true]
    simp only [Lazy.visible,he i hi]
  rw [eq]

theorem retainedAgreement (x : AllWords) (ok : ∀ e, ¬eventAt p d b f r q h e x) :
    execute h (full p d b f r q) x = programmed h s x := by
  have clean := fresh p b f h d x (fun i => ok (.inl i))
  obtain ⟨ans,cache⟩ := replay h pg x clean
  simp only [execute,full,ans,cache]
  refine compareSaved h pg s x (projectVisible x) (by funext i; simp only [Lazy.visible,session,projectVisible]; rfl) clean ?_ ?_
  · simp only [session]
    exact publicEntry p d b f x
  intro j he i hi
  let k := query h s (projectVisible x) j
  have priv : ¬ savedSlot i := by
    intro hs
    have e := (retain p d b f x i hs).1.trans hi
    simp only [session,saved] at he
    split at he
    · contradiction
    · rename_i hn
      simp only [session] at e
      exact hn ⟨i,hs,e⟩
  obtain ⟨g,hg⟩ := protectedKey p d b f x i k (by simp only [privatePart,if_neg priv]; exact hi)
  exact ok (.inr (g,j)) hg

/-- Retain all public requests. Group only the subsequent reads, since
the programmed experiment aborts on an earlier public key. -/
theorem groupedAfter :
    Close (experiment (execute h (full p d b f r q)))
      (experiment (programmed h s))
      (↑(internal*(internal+a) + 200*q : ℕ) / (radix : ℝ)) := by
  have size : Fintype.card (Events a q) = internal*(internal+a) + 200*q := by
    simp only [Events,Exposure,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [← size]
  exact sites _ _ _ _ (retainedAgreement p d b f r q h) (eventBound p d b f r q h)

#print axioms eventBound
#print axioms retainedAgreement
#print axioms groupedAfter
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
