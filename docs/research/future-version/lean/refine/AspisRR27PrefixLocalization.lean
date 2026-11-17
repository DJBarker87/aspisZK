import AspisRR26OriginPartition
import AspisRR26VisitAssembly

/-! Prefix-local canonical starts. All suffix reads remain available to
bfollow; only the location of the start is restricted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.KSSelectedScan
variable {Tape O R X M C Y : Type}
attribute [local instance] Classical.propDecidable

/-- A recursive view of starts strictly inside pre, with the full suffix. -/
def PrefixHit (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop) :
    Table Bytes State → List (Bytes × State) → List (Bytes × State) → Prop
  | _, [], _ => False
  | t, (a,v)::rest, after =>
      AspisRR.MarkedMass.Start dec bad t a ((a,v)::(rest ++ after)) ∨
        PrefixHit dec bad (put t a v) rest after

theorem prefixHit_scan (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (pre after : List (Bytes × State)) (t : Table Bytes State) (n : Nat) :
    PrefixHit dec bad t pre after ↔
      ∃ s ∈ scan dec n t (pre ++ after), s.index < n + pre.length ∧ siteHit dec bad s := by
  induction pre generalizing t n with
  | nil =>
      simp only [PrefixHit, List.nil_append, List.length_nil, Nat.add_zero]
      constructor
      · exact False.elim
      · rintro ⟨s,member,small,_⟩
        obtain ⟨pre,_,lower,_⟩ := AspisRR.KSSelectedScan.scan_spec dec n t after s member
        omega
  | cons av rest ih =>
      rcases av with ⟨a,v⟩
      simp only [PrefixHit, List.cons_append, scan, List.mem_append, List.length_cons]
      rw [ih]
      constructor
      · rintro (head | ⟨s,member,small,hit⟩)
        · obtain ⟨fresh,own,pend,g,P,m,c,decoded,follow,badHit⟩ := head
          have gate : t a = none ∧ dec a t ≠ none :=
            ⟨fresh,by rw [decoded]; exact Option.some_ne_none _⟩
          refine ⟨⟨n,t,a,v,rest ++ after⟩,Or.inl ?_,by simp,own,pend,g,P,m,c,decoded,follow,badHit⟩
          simp only [if_pos gate, List.mem_singleton]
        · exact ⟨s,Or.inr member,by omega,hit⟩
      · rintro ⟨s,head | tail,small,hit⟩
        · split_ifs at head with gate
          · have eq := List.mem_singleton.mp head
            subst s
            exact Or.inl ⟨gate.1,hit⟩
          · cases head
        · exact Or.inr ⟨s,tail,by omega,hit⟩

/-- Fold the same chronological updates; no table reset at a boundary. -/
def advance (t : Table Bytes State) (log : List (Bytes × State)) : Table Bytes State :=
  log.foldl (fun tab av => put tab av.1 av.2) t

def OriginHit (origin : Origin) (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (H : Bytes → State) (P : Trace Tape O) (t : Table Bytes State)
    (after : List (Bytes × State)) : Prop :=
  AspisRR.MarkedMass.Hit dec bad (mark (choose origin) P) t
    ((eval H (erase P)).1 ++ after)

/-- Splits origins at a causal Program boundary, preserving completion suffix. -/
theorem originHit_seq (origin : Origin) (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (H : Bytes → State) (P : Trace Tape O) (k : O → Trace Tape R)
    (t : Table Bytes State) (after : List (Bytes × State)) :
    OriginHit origin dec bad H (seq P k) t after ↔
      OriginHit origin dec bad H P t ((eval H (erase (k (eval H (erase P)).2))).1 ++ after) ∨
      OriginHit origin dec bad H (k (eval H (erase P)).2)
        (advance t (eval H (erase P)).1) after := by
  induction P generalizing t with
  | done o => simp only [OriginHit, seq, erase, eval, mark, AspisRR.MarkedMass.Hit,
      advance, List.foldl_nil, false_or]
  | ask actual a next ih =>
      simp only [OriginHit, seq, erase, eval, mark, AspisRR.MarkedMass.Hit,
        erase_seq, eval_bind, List.cons_append, List.append_assoc, advance, List.foldl_cons]
      have step := ih (H a) (put t a (H a))
      simp only [OriginHit, advance, erase_seq, eval_bind, List.append_assoc] at step
      rw [step]
      tauto
  | visit x h r next ih => exact ih t

/-- A uniformly marked ordinary prefix contributes exactly its canonical
prefix starts, followed by the continuation's marked starts. -/
theorem originHit_lift (origin actual : Origin) (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (H : Bytes → State) (P : Program Bytes State O)
    (t : Table Bytes State) (after : List (Bytes × State)) :
    OriginHit origin dec bad H (lift (Tape := Tape) actual P) t after ↔
      actual = origin ∧ PrefixHit dec bad t (eval H P).1 after := by
  induction P generalizing t with
  | done o => simp [OriginHit, lift, mark, erase, eval, AspisRR.MarkedMass.Hit, PrefixHit]
  | ask a next ih =>
      simp only [OriginHit, lift, mark, erase, eval, List.cons_append,
        AspisRR.MarkedMass.Hit, PrefixHit]
      have step := ih (H a) (put t a (H a))
      simp only [OriginHit, erase_lift] at step
      simp only [erase_lift]
      rw [step]
      simp only [choose, decide_eq_true_eq]
      tauto

#check @prefixHit_scan
#print axioms prefixHit_scan
#check @originHit_seq
#print axioms originHit_seq
#check @originHit_lift
#print axioms originHit_lift
end AspisRR.VisitTrace
end
