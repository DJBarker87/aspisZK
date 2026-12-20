import LinkCall
import PrefixBound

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

/-- Retain the host arguments from the refinement's big steps, including
the whole log in the failure cases. -/
theorem execution_trail {ps r} (h : Executes p ps r) :
    ∃ l, l.map Prod.fst = ps ∧ (∀ a, r = .ok a → Trail p l (some a)) ∧
      (∀ e, r = .fail e → Trail p l none) := by
  induction h with
  | silent _ =>
    refine ⟨[], rfl, ?_, fun _ _ => .stop _⟩
    rintro _ ⟨⟩
    exact .silent _
  | @digest p _ b _ _ =>
    refine ⟨[(p,b)], rfl, ?_, by simp⟩
    intro a e
    simp at e
    subst a
    exact .hash _ _
  | seq _ _ ih jh =>
    obtain ⟨l,hl,h,_⟩ := ih
    obtain ⟨r,hr,g,u⟩ := jh
    exact ⟨l ++ r, by rw [List.map_append,hl,hr], fun _ e => .seq (h _ rfl) (g _ e),
      fun _ e => .seq (h _ rfl) (u _ e)⟩
  | abort _ ih =>
    obtain ⟨l,hl,_,h⟩ := ih
    exact ⟨l,hl,by simp,fun _ _ => .left (h _ rfl)⟩
  | done _ ih =>
    obtain ⟨l,hl,h,_⟩ := ih
    refine ⟨l,hl,?_, by simp⟩
    intro a e
    simp at e
    subst a
    exact .done (h _ rfl)
  | cont _ _ ih jh =>
    obtain ⟨l,hl,h,_⟩ := ih
    obtain ⟨r,hr,g,u⟩ := jh
    exact ⟨l ++ r, by rw [List.map_append,hl,hr], fun _ e => .cont (h _ rfl) (g _ e),
      fun _ e => .cont (h _ rfl) (u _ e)⟩
  | error _ ih =>
    obtain ⟨l,hl,_,h⟩ := ih
    exact ⟨l,hl,by simp,fun _ _ => .cut (h _ rfl)⟩

def entries (reads : Reads) : Exchange.Trace :=
  reads.map fun e => (keyBytes e.1,value e.2)

theorem replay_trail (tr : Trail p l o) (cons : TraceConsistent z)
    (sub : ∀ e ∈ l, (keyBytes e.1,value e.2) ∈ z) :
    ∀ a, o = some a → p.run (recordedHandler z) = .ok a := by
  induction tr with
  | stop | left | cut => simp
  | silent => rintro _ ⟨⟩; rfl
  | hash p b =>
    rintro _ ⟨⟩
    have eq : z.lookup (keyBytes p) = some (value b) :=
      lookup_eq_some_of_mem_consistent cons (sub (p,b) (by simp))
    simp only [Program.run,recordedHandler,eq,
      show fromDigest (value b) = b from value_inj (fromDigest_value _)]
  | seq _ _ ih jh =>
    rw [Program.run, ih (fun _ h => sub _ (List.mem_append_left _ h)) _ rfl,bind_ok]
    exact jh (fun _ h => sub _ (List.mem_append_right _ h))
  | done _ ih =>
    rintro _ ⟨⟩
    rw [Program.run, loop, ih sub _ rfl, bind_ok]
  | cont _ _ ih jh =>
    rw [Program.run, loop, ih (fun _ h => sub _ (List.mem_append_left _ h)) _ rfl, bind_ok]
    simpa only [Program.run] using jh (fun _ h => sub _ (List.mem_append_right _ h))

/-- An accepting execution in the shared history. Each read occupies
a distinct position, even on a cache hit. The wire log is newest first. -/
def scheduled (history : Exchange.Trace) (c : Call) :=
  Payment.validate c.pay = some c.pay.toStatement ∧
  PublicMatch c.pub c.slices (publicBytes c.pay c.env) ∧
  StatementMatch c.pub c.pay.toStatement ∧
  ∃ reads, Trail (Meter.verifier c.pub c.slices c.proof c.digest) reads (some (.Ok ())) ∧
    (entries reads).Sublist history.reverse

theorem returned_of_scheduled {c : Call} (cons : TraceConsistent z) (h : scheduled z c) :
    returned z c := by
  obtain ⟨val,inp,stmt,l,tr,order⟩ := h
  refine ⟨val,inp,stmt,?_⟩
  rw [← Meter.dispatch_eq]
  exact replay_trail tr cons
    (fun e he => List.mem_reverse.mp (order.subset (List.mem_map.mpr ⟨e,he,rfl⟩))) _ rfl

#print axioms execution_trail
#print axioms returned_of_scheduled
end V2.Campaign
