import F2AverageNative

/-! Sequential four-byte fills with an explicit unread suffix. An entropy
failure consumes a call, but produces no usable word. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler
open F2Morning
open M31RetryOutputFiber (Value)
open M31AcceptFiber (Word)
abbrev Raw := List (Option Word)

def addHead {n : Nat} (r : Value) : NativeDigestResult n → NativeDigestResult (n+1)
  | .entropyError => .entropyError
  | .exhausted => .exhausted
  | .returned xs => .returned (Fin.cons r xs)

def readWords : Raw → (n : Nat) → NativeDigestResult n × Raw
  | t, 0 => (.returned Fin.elim0,t)
  | [], _+1 => (.exhausted,[])
  | w::t, n+1 =>
    match nativeWordDecode w with
    | .entropyError => (.entropyError,t)
    | .reject => readWords t (n+1)
    | .accepted r => let y := readWords t n; (addHead r y.1,y.2)

theorem readWords_law (fill : Law (Option Word)) (fuel n : Nat)
    (test : NativeDigestResult n → ℚ) :
    expectation (tapeLaw fill fuel) (fun t => test (readWords (List.ofFn t) n).1) =
      expectation (nativeDigestPrefix (push fill nativeWordDecode) fuel n) test := by
  induction fuel generalizing n with
  | zero =>
    cases n <;> simp only [tapeLaw,expectation_point,List.ofFn_zero,readWords,nativeDigestPrefix]
  | succ fuel ih =>
    cases n with
    | zero =>
      simp only [readWords,expectation_const,nativeDigestPrefix,expectation_point]
    | succ n =>
      simp only [tapeLaw,expectation_bind,expectation_push,List.ofFn_succ,Fin.cons_zero,
        Fin.cons_succ,readWords,nativeDigestPrefix]
      apply congrArg (expectation fill)
      funext w
      cases nativeWordDecode w with
      | entropyError =>
        change expectation _ (fun _ => test .entropyError) = expectation (point .entropyError) test
        rw [expectation_const,expectation_point]
      | reject => exact ih (n+1) test
      | accepted r =>
        change _ = expectation (push (nativeDigestPrefix (push fill nativeWordDecode) fuel n)
          (addHead r)) test
        rw [expectation_push]
        exact ih n (fun y => test (addHead r y))

def rejected (w : Option Word) : Bool :=
  match nativeWordDecode w with
  | .reject => true
  | _ => false

/-- The same suffix survives, so only consumed rejects contribute.
Multiplying the call count by four gives bytes filled on this branch. -/
theorem readWords_consumption (t : Raw) (n : Nat) (xs : Fin n → Value) (rest : Raw)
    (h : readWords t n = (.returned xs,rest)) :
    rest.IsSuffix t ∧ t.length + rest.countP rejected =
      rest.length + n + t.countP rejected := by
  induction t generalizing n with
  | nil => cases n <;> cases h <;> simp
  | cons w t ih =>
    cases n with
    | zero => rw [readWords] at h; cases h; simp
    | succ n =>
      rw [readWords] at h
      cases he : nativeWordDecode w <;> rw [he] at h
      · cases h
      · obtain ⟨hs,hc⟩ := ih (n+1) xs h
        refine ⟨hs.trans (List.suffix_cons _ _),?_⟩
        simp only [List.length_cons,List.countP_cons,rejected,he,ite_true]
        omega
      · cases hy : readWords t n with
        | mk out tail =>
          rw [hy] at h
          cases out with
          | entropyError | exhausted => cases h
          | returned ys =>
            cases h
            obtain ⟨hs,hc⟩ := ih n ys hy
            refine ⟨hs.trans (List.suffix_cons _ _),?_⟩
            dsimp only at hc
            simp [rejected,he]
            omega

#print axioms readWords_law
#print axioms readWords_consumption
end AspisE2E.F2Average
