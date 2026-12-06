import ProgrammedPrefixInvariant

/-! Every ordinal preceding a reached cut has its actual request in the
prefix journal. This attaches ordinal ownership to the reached-call KeyClash
event without replacing that event by all possible unused seeds. -/
set_option autoImplicit false
namespace ManySpend.PrefixRequests
open HonestCall HonestCall.Rev2 ManySpend.CampaignSplice
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

 theorem checked_request (world : World) (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx)
    (r : Request) (st : Store) (ss : SimStore) (H : Q → A) (state : OracleState Q A) :
    Entry.event (.request i r (RP.base.publicOf d.family c r)) ∈
      entries ((pcheckedCall RP world d i c r st ss).runFrom H state).journal := by
  cases world <;> exact List.mem_cons_self

 def Between (lo hi : Nat) (log : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∃ r x, Entry.event (.request i r x) ∈ log

 def atCut (lo : Nat) (log : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) :
    Cut Public Witness Request Publication Q A Ctx Store SimStore → Prop
  | .finished _ => True
  | .selected _ _ _ _ _ _ i _ _ => Between lo i log

 theorem mono {lo : Nat} {l m : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)}
    (incl : ∀ e ∈ l, e ∈ m)
    (cut : Cut Public Witness Request Publication Q A Ctx Store SimStore)
    (h : atCut lo l cut) : atCut lo m cut := by
  cases cut with
  | finished z => trivial
  | selected c r d next st ss i j o =>
    intro a ha hb
    obtain ⟨r,x,hx⟩ := h a ha hb
    exact ⟨r,x,incl _ hx⟩

 theorem step {lo : Nat} {l m : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)}
    (incl : ∀ e ∈ l, e ∈ m) (req : ∃ r x, Entry.event (.request lo r x) ∈ m)
    (cut : Cut Public Witness Request Publication Q A Ctx Store SimStore)
    (h : atCut (lo+1) l cut) : atCut lo m cut := by
  cases cut with
  | finished z => trivial
  | selected c r d next st ss i j o =>
    intro a ha hb
    by_cases eq : a = lo
    · subst a; exact req
    · obtain ⟨r,x,hx⟩ := h a (by omega) hb
      exact ⟨r,x,incl _ hx⟩

 theorem seek_requests (E : Environment Public Witness Publication Q A Ctx Seed)
    (mode : Nat → World) (k : Nat) (d : Draw Secrets Q A Seed) (H : Q → A)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o state,
    let z := (seek RP E mode k d C c st ss i j o).runFrom H state
    atCut i (entries z.journal) z.result := by
  induction C with
  | stop b => intros; trivial
  | ask q next ih =>
    intro c st ss i j o state
    simp only [seek,PTrace.runFrom,entries_inl,entries_append]
    apply mono _ _ (ih _ _ _ _ _ _ _ _)
    intro e he
    exact List.mem_cons_of_mem _ (List.mem_append_right _ he)
  | call r deliver next ih =>
    intro c st ss i j o state
    by_cases eq : i = k
    · simp only [seek,if_pos eq,PTrace.runFrom,atCut,Between]
      intro a ha hb
      omega
    · simp only [seek,if_neg eq,runFrom_bind,PTrace.runFrom,entries_append,entries_inl]
      apply step _ _ _ (ih _ _ _ _ _ _ _ _)
      · intro e he
        exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
      · exact ⟨r,_,List.mem_append_left _ (checked_request RP (mode i) d i c r st ss H state)⟩
  | prove x w next ih =>
    intro c st ss i j o state
    simp only [seek,runFrom_bind,PTrace.runFrom,entries_append,entries_inl]
    apply mono _ _ (ih _ _ _ _ _ _ _ _)
    intro e he
    exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
  | submit code next ih =>
    intro c st ss i j o state
    simp only [seek,runFrom_bind,PTrace.runFrom,entries_append,entries_inl]
    apply mono _ _ (ih _ _ _ _ _ _ _ _)
    intro e he
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ he))
  | advance proposed next ih =>
    intro c st ss i j o state
    simp only [seek,PTrace.runFrom,entries_inl]
    apply mono _ _ (ih _ _ _ _ _ _ _)
    intro e he
    exact List.mem_cons_of_mem _ he

end ManySpend.PrefixRequests
#print axioms ManySpend.PrefixRequests.checked_request
#print axioms ManySpend.PrefixRequests.seek_requests
