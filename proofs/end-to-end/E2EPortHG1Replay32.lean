import E2EPortHG1ReplayHost

namespace AspisE2E.PortH.G1

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Pool AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined30.PortS
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS

set_option autoImplicit false
noncomputable section

variable {R α β : Type} {a b : TerminalSpec}

/-- The only runtime agreement concerns verifier calls recorded in this segment. -/
def ReplyOn32 (a b : TerminalSpec) (segment : List (Entry32 R)) : Prop :=
  ∀ ix infos ans, .verifier (.invoke_for_return_data () () ix infos ans) ∈ segment →
    a.vr.invoke_for_return_data_v1 () ix infos = .ok (ans, ()) →
    b.vr.invoke_for_return_data_v1 () ix infos = .ok (ans, ())

theorem replyOn32_self (sp : TerminalSpec) (segment : List (Entry32 R)) :
    ReplyOn32 sp sp segment := fun _ _ _ _ h => h

/-- Every returning execution appends a segment. On matching replies there,
the second computation has the exact same output value and full log. -/
def Replay32 (a b : TerminalSpec) (x y : Trace32 R α) : Prop :=
  ∀ initial z out, x initial = .ok (z, out) →
    ∃ segment, out = initial ++ segment ∧ (ReplyOn32 a b segment → y initial = .ok (z, out))

theorem Replay32.run {x y : Trace32 R α} (replay : Replay32 a b x y)
    {initial segment : List (Entry32 R)} {z : α}
    (agree : ReplyOn32 a b segment) (h : x initial = .ok (z, initial ++ segment)) :
    y initial = .ok (z, initial ++ segment) := by
  obtain ⟨s, he, hr⟩ := replay _ _ _ h
  exact hr ((List.append_cancel_left he) ▸ agree)

theorem Replay32.bind {m n : Trace32 R α} {f g : α → Trace32 R β}
    (head : Replay32 a b m n) (tail : ∀ v, Replay32 a b (f v) (g v)) :
    Replay32 a b (m >>= f) (n >>= g) := by
  intro initial z out h
  dsimp only [StateT.instMonad, Bind.bind] at h ⊢
  obtain ⟨⟨x, l⟩, hm, ht⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s, hs, hn⟩ := head _ _ _ hm
  obtain ⟨t, ht', hg⟩ := tail x l z out ht
  refine ⟨s ++ t, by rw [ht', hs, List.append_assoc], ?_⟩
  intro agree
  have hn' := hn (fun i xs r hi => agree i xs r (List.mem_append_left t hi))
  simp only [StateT.bind, hn', bind_tc_eq, bind_ok]
  exact hg (fun i xs r hi => agree i xs r (List.mem_append_right s hi))

theorem Replay32.plain {m n : Result α}
    (step : ∀ x, m = .ok x → n = .ok x) :
    Replay32 (R := R) a b (plain32 m) (plain32 n) := by
  intro initial z out h
  unfold plain32 at h ⊢
  obtain ⟨x, hm, he⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective he
  exact ⟨[], (List.append_nil _).symm, fun _ => by rw [step z hm, bind_ok]⟩

theorem Replay32.plain_same {m : Result α} :
    Replay32 (R := R) a b (plain32 m) (plain32 m) :=
  Replay32.plain (fun _ h => h)

theorem Replay32.emit_same {m : Result α} {record : α → Entry32 R} :
    Replay32 a b (emit32 m record) (emit32 m record) := by
  intro initial z out h
  have he := h
  unfold emit32 at he
  obtain ⟨x, _, hx⟩ := bind_ok_inv _ _ _ he
  exact ⟨[record x], (congrArg Prod.snd (Result.ok_injective hx)).symm, fun _ => h⟩

theorem Replay32.lift_same {m : Trace R α} :
    Replay32 a b (liftTrace30 m) (liftTrace30 m) := by
  intro initial z out h
  obtain ⟨s, _, he⟩ := liftTrace30_inv _ _ _ _ h
  exact ⟨s.map liftEntry30, he, fun _ => h⟩

/-- Transfer the stage proof to the native log. The snapshot supplied by
liftTrace30 starts empty, independently of the earlier preparation prefix. -/
theorem verifyTrace32S_replay (a b : TerminalSpec) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1)
    (layout : pair_forest.PairForestSpendLayoutV1) (slot : U64) (self : Unit) :
    Replay32 (R := R) a b (verifyTrace32S a pool accounts inputs layout slot self)
      (verifyTrace32S b pool accounts inputs layout slot self) := by
  rintro initial ⟨result, after⟩ out h
  unfold verifyTrace32S at h ⊢
  obtain ⟨s, hv, he⟩ := liftTrace30_inv _ _ _ _ h
  refine ⟨s.map liftEntry30, he, ?_⟩
  intro agree
  have hs : StageAgreement a b [] s := by
    intro ix infos ans hlog
    apply agree ix infos ans
    rw [hlog]
    exact List.mem_cons_self
  have hr := verifyTraceS_replay a b pool slot [] s accounts inputs layout self after result hs hv
  simp only [liftTrace30, hr, bind_ok, Aeneas.Std.uncurry, he]

#print axioms replyOn32_self
#print axioms Replay32.run
#print axioms verifyTrace32S_replay
end
end AspisE2E.PortH.G1
