import F2AverageLiveCursor

/-! Store the exact receipt with its emitted row, retaining repeated
payments and their order. There is no search for matching ciphertexts. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Live
open F2Night F2Morning Native Aeneas.Std
open ManySpend.Multi (CompiledPayment)
open Provider (fault chooseRecord)
abbrev Issued := CompiledPayment × Receipt

variable (H : List U8 → DeliveryDigest)

def issued (es : List Entry) : List Issued :=
  es.filterMap fun e => (e.payment H).map fun c => (c,e.result)

theorem issued_append (l r : List Entry) :
    issued H (l ++ r) = issued H l ++ issued H r := List.filterMap_append

theorem provenance (es : List Entry) (c : CompiledPayment) (r : Receipt)
    (he : (c,r) ∈ issued H es) :
    ∃ e ∈ es, ∃ x, e.proposal = some x ∧ e.result = r ∧ emit H x r = some c := by
  obtain ⟨e,hm,h⟩ := List.mem_filterMap.mp he
  obtain ⟨y,hy,heq⟩ := Option.map_eq_some_iff.mp h
  cases heq
  obtain ⟨x,hx,ho⟩ := Option.bind_eq_some_iff.mp hy
  exact ⟨e,hm,x,hx,rfl,ho⟩

variable (ctrl : Policy) (choose : Propose)

def output (n : Nat) (history : List Receipt) (raw : Tape n) :=
  issued H (walk ctrl choose n history (List.ofFn raw)).1

def high (c : CompiledPayment) :=
  524288 ≤ c.compiled.public_statement.live_snapshot.next_pair_index.val

theorem good (n : Nat) (history : List Receipt) (raw : Tape n) (c : CompiledPayment) (r : Receipt)
    (he : (c,r) ∈ output H ctrl choose n history raw)
    (hi : ¬ high c) : ¬ fault c (chooseRecord c (Provider.replay H (some r))) := by
  obtain ⟨e,hm,x,_,rfl,ho⟩ := provenance H _ c r he
  have hr : e.result ∈ receipts (controller ctrl) n history raw := by
    unfold receipts
    rw [← project ctrl choose]
    exact List.mem_map_of_mem hm
  have hf := campaign_framed ctrl n history (List.ofFn raw) _ hr
  obtain ⟨hw,hs,_,ct,body,heq,hout,hb⟩ := attached_of_emit H x _ c ho (Nat.lt_of_not_ge hi)
  cases heq
  rintro (h|⟨h,hbad⟩)
  · exact h hw
  · exact hbad (Provider.replay_receipt H _ hw hs _ hf ct body hout hb)

def issuedBank (v : List Issued) (j : Fin v.length) :=
  chooseRecord v[j].1 (Provider.replay H (some v[j].2))

theorem exact_issue (n : Nat) (history : List Receipt) (raw : Tape n) :
    let v := output H ctrl choose n history raw
    ∀ j : Fin v.length, fault v[j].1 (issuedBank H v j) → high v[j].1 ∧
      ∀ e ∈ (walk ctrl choose n history (List.ofFn raw)).1,
        e.payment H = some v[j].1 → ¬ slot e v[j].1 := by
  intro v j hf
  have hi : high v[j].1 := by
    by_contra h
    exact good H ctrl choose n history raw _ _ (List.getElem_mem (l := v) j.isLt) h hf
  refine ⟨hi,fun e _ he hs => ?_⟩
  exact (Nat.not_lt_of_ge hi) (live_attachment H e _ he hs).2.1

#print axioms issued_append
#print axioms provenance
#print axioms good
#print axioms exact_issue
end AspisE2E.F2Average.Live
