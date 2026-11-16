import R1UnifiedSampler

/-! A block-only success test for the literal row-31 scanner. It retains scan
order, duplicate suppression, the draw cap, and boundary detection. No oracle
freshness or acceptance premise is used. -/
set_option autoImplicit false
namespace AspisRefine.AcceptedQuery
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.SamplerWords AspisV8R19.Q22WordScan
open R0C.V3

/-- The terminal accumulator, depending only on squeezed blocks, not advances. -/
def collect : Nat → ScanState → List State → ScanState
  | 0, q, _ => q
  | _+1, q, [] => q
  | n+1, q, b::bs =>
      if q.draws < 64 then
        let r := scan q (words 18 b)
        if r.2 then r.1 else collect n r.1 bs
      else q

/-- Exact successful-sampling condition on the eight squeezed blocks. -/
def GoodBlocks (bs : List State) : Prop :=
  (collect 8 Q22.q0 bs).accepted.length = 22

theorem scanOut_finish (n : Nat) (q : ScanState) (bs xs : List State) (s : State)
    (hx : n ≤ xs.length) :
    (Q22.scanOut n q bs xs s).1 = finish (collect n q bs) := by
  induction n generalizing q bs xs s with
  | zero => rfl
  | succ n ih =>
      cases bs with
      | nil => rfl
      | cons b bs =>
          cases xs with
          | nil => simp at hx
          | cons x xs =>
              simp only [Q22.scanOut, collect]
              split
              · split
                · rfl
                · exact ih _ _ _ _ (by simpa using Nat.le_of_succ_le_succ hx)
              · rfl

theorem scan_nodup (q : ScanState) (ws : List Nat) (hq : q.accepted.Nodup) :
    (scan q ws).1.accepted.Nodup := by
  induction ws generalizing q with
  | nil => exact hq
  | cons w ws ih =>
      simp only [scan]
      split
      · exact hq
      · apply ih
        dsimp only
        by_cases hw : w ∈ q.accepted
        · simpa [keep, hw] using hq
        · simpa [keep, hw] using hq.concat hw

theorem collect_nodup (n : Nat) (q : ScanState) (bs : List State)
    (hq : q.accepted.Nodup) : (collect n q bs).accepted.Nodup := by
  induction n generalizing q bs with
  | zero => exact hq
  | succ n ih =>
      cases bs with
      | nil => exact hq
      | cons b bs =>
          simp only [collect]
          split
          · split
            · exact scan_nodup _ _ hq
            · exact ih _ _ (scan_nodup _ _ hq)
          · exact hq

theorem scan_bounded (q : ScanState) (ws : List Nat) (B : Nat)
    (hq : ∀ x ∈ q.accepted, x < B) (hw : ∀ x ∈ ws, x < B) :
    ∀ x ∈ (scan q ws).1.accepted, x < B := by
  induction ws generalizing q with
  | nil => exact hq
  | cons w ws ih =>
      simp only [scan]
      split
      · exact hq
      · apply ih
        · intro x hx
          dsimp only at hx
          by_cases hm : w ∈ q.accepted
          · exact hq x (by simpa [keep, hm] using hx)
          · simp only [keep, hm, ite_false, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hq x hx
            · exact hw x (by simp)
        · exact fun x hx => hw x (by simp [hx])

theorem collect_bounded (n : Nat) (q : ScanState) (bs : List State)
    (hq : ∀ x ∈ q.accepted, x < 262144) :
    ∀ x ∈ (collect n q bs).accepted, x < 262144 := by
  induction n generalizing q bs with
  | zero => exact hq
  | succ n ih =>
      cases bs with
      | nil => exact hq
      | cons b bs =>
          have hs := scan_bounded q (words 18 b) 262144 hq
            (fun x hx => words_bounded 18 b x hx)
          simp only [collect]
          split
          · split
            · exact hs
            · exact ih _ _ hs
          · exact hq

/-- Exact iff, including distinctness of all 22 returned indices. -/
theorem blocks_success_iff (bs xs : List State) (s : State) (hx : 8 ≤ xs.length) :
    (∃ is, (Q22.scanOut 8 Q22.q0 bs xs s).1 = .ok is ∧
      is.length = 22 ∧ is.Nodup ∧ (∀ x ∈ is, x < 262144)) ↔ GoodBlocks bs := by
  rw [scanOut_finish _ _ _ _ _ hx]
  unfold finish GoodBlocks
  split
  · rename_i h
    exact ⟨fun _ => h, fun _ => ⟨_, rfl, h, collect_nodup _ _ _ (by simp [Q22.q0]),
      collect_bounded _ _ _ (by simp [Q22.q0])⟩⟩
  · simp_all

/-- A singleton containing the only candidate remains a singleton at any cap. -/
theorem scan_repeat_zero (draws n : Nat) :
    (scan ⟨[0], draws⟩ (List.replicate n 0)).1.accepted = [0] := by
  induction n generalizing draws with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, scan]
      split
      · rfl
      · simpa [keep] using ih (draws+1)

theorem zero_words : words 18 (fun _ => 0) = List.replicate 8 0 := by
  unfold words
  have hz : (fun j : Fin 8 => masked 18 (word (fun _ => 0) j)) = fun _ => 0 := by
    funext j
    simp [word, masked_eq_mod]
  rw [hz]
  exact List.ofFn_const 8 0

theorem collect_singleton_zero (n draws : Nat) (bs : List State)
    (hb : ∀ b ∈ bs, b = fun _ => 0) :
    (collect n ⟨[0],draws⟩ bs).accepted = [0] := by
  induction n generalizing draws bs with
  | zero => rfl
  | succ n ih =>
      cases bs with
      | nil => rfl
      | cons b bs =>
          have he := hb b (by simp)
          subst b
          simp only [collect]
          split
          · have ha := scan_repeat_zero draws 8
            rw [← zero_words] at ha
            split
            · exact ha
            · generalize hq : (scan ⟨[0], draws⟩ (words 18 (fun _ => 0))).1 = q at *
              cases q with
              | mk acc d =>
                  dsimp only at ha
                  subst acc
                  exact ih d bs (fun b h => hb b (by simp [h]))
          · rfl

theorem collect_zero_start (n : Nat) (bs : List State) (hb : ∀ b ∈ bs, b = fun _ => 0) :
    (collect (n+1) Q22.q0 ((fun _ => 0)::bs)).accepted = [0] := by
  have hfirst : scan Q22.q0 (words 18 (fun _ => 0)) =
      scan ⟨[0],1⟩ (List.replicate 7 0) := by
    rw [zero_words]
    rfl
  simp only [collect, show Q22.q0.draws < 64 by decide, ite_true, hfirst]
  split
  · exact scan_repeat_zero 1 7
  · have ha := scan_repeat_zero 1 7
    generalize hq : (scan ⟨[0],1⟩ (List.replicate 7 0)).1 = q at *
    cases q with
    | mk acc d =>
        dsimp only at ha
        subst acc
        exact collect_singleton_zero n d bs hb

theorem zero_blocks_error (xs : List State) (s : State) (hx : 8 ≤ xs.length) :
    (Q22.scanOut 8 Q22.q0 (List.replicate 8 (fun _ => 0)) xs s).1 = .error 1 := by
  rw [scanOut_finish _ _ _ _ _ hx]
  have ha := collect_zero_start 7 (List.replicate 7 (fun _ => 0))
    (by intro b hb; exact List.mem_replicate.mp hb |>.2)
  change (collect 8 Q22.q0 (List.replicate 8 (fun _ => 0))).accepted = [0] at ha
  simp only [finish, ha, List.length_singleton, Nat.reduceEqDiff, ite_false]

theorem zero_blocks_not_good : ¬ GoodBlocks (List.replicate 8 (fun _ => 0)) := by
  unfold GoodBlocks
  have ha := collect_zero_start 7 (List.replicate 7 (fun _ => 0))
    (by intro b hb; exact List.mem_replicate.mp hb |>.2)
  change (collect 8 Q22.q0 (List.replicate 8 (fun _ => 0))).accepted = [0] at ha
  rw [ha]
  decide

#print axioms scan_bounded
#print axioms collect_bounded
#print axioms zero_blocks_not_good
#print axioms scanOut_finish
#print axioms scan_nodup
#print axioms collect_nodup
#print axioms blocks_success_iff
#print axioms scan_repeat_zero
#print axioms zero_words
#print axioms collect_singleton_zero
#print axioms collect_zero_start
#print axioms zero_blocks_error
end AspisRefine.AcceptedQuery
