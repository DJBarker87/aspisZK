import SharedSound

noncomputable section
namespace V2.Campaign
open Aeneas Aeneas.Std AspisV2 V2.Refine V2.Refine.OnlineProof V2.Refine.Fwd8
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run Meter
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
variable {α : Type} {p : Program α} {l : Reads} {o : Option α} {z : Exchange.Trace}

/-- A boundary immediately after issuing a request, before a response
exists. The list contains only earlier answers. -/
inductive Pending : {α : Type} → Program α → Reads → Parts → Prop where
  | ask (x : Parts) : Pending (.digest x) [] x
  | left {α β} {q : Program α} {f : α → Program β} {r x} :
      Pending q r x → Pending (.seq q f) r x
  | right {α β} {q : Program α} {f : α → Program β} {r s a x} :
      Trail q r (some a) → Pending (f a) s x → Pending (.seq q f) (r ++ s) x
  | step {α β} {f : α → Program (ControlFlow α β)} {a r x} :
      Pending (f a) r x → Pending (.iter f a) r x
  | again {α β} {f : α → Program (ControlFlow α β)} {a b r s x} :
      Trail (f a) r (some (.cont b)) → Pending (.iter f b) s x →
      Pending (.iter f a) (r ++ s) x

theorem Pending.complete {x} (h : Pending p l x) (b : V2.Refine.Block) :
    ∃ o, Trail p (l ++ [(x,b)]) o := by
  induction h with
  | ask => exact ⟨_,.hash _ _⟩
  | left _ ih =>
    obtain ⟨_ | a,t⟩ := ih
    · exact ⟨_,.left t⟩
    · exact ⟨none,by simpa using Trail.seq (f := _) t (.stop _)⟩
  | right t _ ih =>
    obtain ⟨_,u⟩ := ih
    rw [List.append_assoc]
    exact ⟨_,.seq t u⟩
  | @step _ _ f _ _ _ _ ih =>
    obtain ⟨_ | a,t⟩ := ih
    · exact ⟨_,.cut t⟩
    cases a with
    | done => exact ⟨_,.done t⟩
    | cont => exact ⟨none,by simpa using Trail.cont t (.stop _)⟩
  | again t _ ih =>
    obtain ⟨_,u⟩ := ih
    rw [List.append_assoc]
    exact ⟨_,.cont t u⟩

theorem issued_bound {pub s proof d x}
    (h : Pending (Meter.verifier pub s proof d) l x) : l.length + 1 ≤ 1369 := by
  obtain ⟨_,t⟩ := h.complete (fromDigest 0)
  simpa using Meter.prefix_bound t

/-- Each digest extends the current reverse log by arbitrary intervening asks
and the next actual reply. Bind and iteration use the new log and machine value. -/
inductive Play : {α : Type} → Program α → Exchange.Trace → Exchange.Trace → α → Prop where
  | silent {α : Type} {z : Exchange.Trace} (a : α) : Play (.silent (.ok a)) z z a
  | ask (x : Parts) (b : V2.Refine.Block) (other z : Exchange.Trace) :
      Play (.digest x) z ((keyBytes x, value b) :: (other ++ z)) b
  | seq {α β} {q : Program α} {f : α → Program β} {r s t a b} :
      Play q r s a → Play (f a) s t b → Play (.seq q f) r t b
  | done {α β} {f : α → Program (ControlFlow α β)} {a b r s} :
      Play (f a) r s (.done b) → Play (.iter f a) r s b
  | cont {α β} {f : α → Program (ControlFlow α β)} {a a' b r s t} :
      Play (f a) r s (.cont a') → Play (.iter f a') s t b → Play (.iter f a) r t b

theorem Play.ordered {r s a} (h : Play p r s a) :
    ∃ l, Trail p l (some a) ∧ (r.reverse ++ entries l).Sublist s.reverse := by
  induction h with
  | silent => exact ⟨[],.silent _,by simp [entries]⟩
  | ask x b other z =>
    refine ⟨_,.hash _ _,?_⟩
    simp only [List.reverse_cons,List.reverse_append]
    exact (List.sublist_append_left _ _).append_right _
  | seq _ _ ih jh =>
    obtain ⟨l,t,sub⟩ := ih
    obtain ⟨m,u,ord⟩ := jh
    refine ⟨_,.seq t u,?_⟩
    rw [entries,List.map_append,← List.append_assoc]
    exact (sub.append_right _).trans ord
  | done _ ih =>
    obtain ⟨l,t,sub⟩ := ih
    exact ⟨_,.done t,sub⟩
  | cont _ _ ih jh =>
    obtain ⟨l,t,sub⟩ := ih
    obtain ⟨m,u,ord⟩ := jh
    refine ⟨_,.cont t u,?_⟩
    rw [entries,List.map_append,← List.append_assoc]
    exact (sub.append_right _).trans ord

def played (history : Exchange.Trace) (c : Call) :=
  Payment.validate c.pay = some c.pay.toStatement ∧
  PublicMatch c.pub c.slices (publicBytes c.pay c.env) ∧
  StatementMatch c.pub c.pay.toStatement ∧
  ∃ before after last, history = after ++ last ∧
    Play (Meter.verifier c.pub c.slices c.proof c.digest) before last (.Ok ())

theorem scheduled_of_play {c : Call} (h : played z c) : scheduled z c := by
  obtain ⟨val,inp,stmt,before,after,last,rfl,run⟩ := h
  obtain ⟨l,t,sub⟩ := run.ordered
  refine ⟨val,inp,stmt,l,t,?_⟩
  rw [List.reverse_append]
  exact ((List.sublist_append_right _ _).trans sub).trans (List.sublist_append_left _ _)

open V2.ZK V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire

theorem recover_plays {I V : Type} {n Q j k : ℕ} {family : I → PublicPayment}
    {client : Client I V n Q} {v : View I} (ok : realized family client k v)
    (size : j ≤ k) (cs : Fin j → Call)
    (runs : ∀ i, played (Pin3Wire.mapTrace v.1) (cs i) ∧ newInput family v (cs i)) :
    ∃ sw, seen family client sw = v ∧ ∃ b : Fin j → Offer,
      (∀ i, sameInput (cs i) (b i)) ∧
      Pin3.recovered (Q + 1124*n) (sim family client sw).tr_pure_final b := by
  obtain ⟨sw,_,rfl,_,exec⟩ := ok
  exact ⟨sw,rfl,exec j size cs (fun i => ⟨scheduled_of_play (runs i).1,(runs i).2⟩)⟩

#print axioms issued_bound
#print axioms recover_plays
end V2.Campaign
