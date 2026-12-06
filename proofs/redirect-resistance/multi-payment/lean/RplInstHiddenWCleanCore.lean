import RplLawInd
import ProgramFiniteSelection

/-! Truncated clean-run transcript and fiber locality
for withheld calls of `ManySpend.Rpl.provider` (split out for -M5000 headroom). -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
namespace ManySpend.RplHiddenW
open Classical
open scoped BigOperators
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open ManySpend.PublicProvider ManySpend.PublicCampaign ManySpend.FiniteTree

/-! ### 1. CleanTrace and cap-truncated interpreter -/

inductive CleanTrace where
  | done : CleanTrace
  | read : Origin → Bytes → (State → CleanTrace) → CleanTrace
  | program : Nat → Patch Bytes State → CleanTrace → CleanTrace
  | withheldCall : AspisRR.Public → WalletStore → (State → CleanTrace) → CleanTrace

structure CleanRec where
  reads : List Bytes
  patched : List Bytes
  callKInfo : Option (AspisRR.Public × WalletStore × OracleState Bytes State × State)

def runCleanCap : Nat → (Bytes → State) → CleanTrace → OracleState Bytes State → CleanRec
  | 0, _, _, _ => ⟨[], [], none⟩
  | _ + 1, _, .done, _ => ⟨[], [], none⟩
  | cap + 1, H, .read o q next, s =>
    let a := effective s.patches H q
    let r := runCleanCap cap H (next a) { s with reads := (q, o) :: s.reads }
    ⟨q :: r.reads, r.patched, r.callKInfo⟩
  | cap + 1, H, .program owner p next, s =>
    let i := install owner p s
    let r := runCleanCap (cap + 1) H next i.1
    ⟨r.reads, p.map Prod.fst ++ r.patched, r.callKInfo⟩
  | cap + 1, H, .withheldCall x ss next, s =>
    let dig := effective s.patches H x.pubBytes
    let r := runCleanCap cap H (next dig) { s with reads := (x.pubBytes, .requester) :: s.reads }
    ⟨x.pubBytes :: r.reads, r.patched, some (x, ss, s, dig)⟩

theorem runCleanCap_reads_length (cap : Nat) (H : Bytes → State)
    (t : CleanTrace) (s : OracleState Bytes State) :
    (runCleanCap cap H t s).reads.length ≤ cap := by
  induction t generalizing cap s with
  | done => cases cap <;> simp [runCleanCap]
  | read o q next ih =>
    cases cap with
    | zero => simp [runCleanCap]
    | succ cap =>
      simp only [runCleanCap, List.length_cons]
      exact Nat.succ_le_succ (ih (effective s.patches H q) cap _)
  | program owner p next ih =>
    cases cap with
    | zero => simp [runCleanCap]
    | succ cap =>
      simp only [runCleanCap]
      exact ih (cap + 1) _
  | withheldCall x ss next ih =>
    cases cap with
    | zero => simp [runCleanCap]
    | succ cap =>
      simp only [runCleanCap, List.length_cons]
      exact Nat.succ_le_succ (ih (effective s.patches H x.pubBytes) cap _)

theorem effective_eq_of_eq (patches : List (Bytes × State × Nat)) (H1 H2 : Bytes → State)
    (q : Bytes) (hq : H1 q = H2 q) :
    effective patches H1 q = effective patches H2 q := by
  simp only [effective, hq]

theorem runCleanCap_local (cap : Nat) (H1 H2 : Bytes → State)
    (t : CleanTrace) (s : OracleState Bytes State)
    (h : ∀ q ∈ (runCleanCap cap H1 t s).reads, H2 q = H1 q) :
    runCleanCap cap H2 t s = runCleanCap cap H1 t s := by
  induction t generalizing cap s with
  | done => cases cap <;> rfl
  | read o q next ih =>
    cases cap with
    | zero => rfl
    | succ cap =>
      simp only [runCleanCap] at h ⊢
      have hq : H2 q = H1 q := h q List.mem_cons_self
      have heff : effective s.patches H2 q = effective s.patches H1 q :=
        effective_eq_of_eq s.patches H2 H1 q hq
      rw [heff]
      have hrest := ih (effective s.patches H1 q) cap { s with reads := (q, o) :: s.reads }
        (fun q' hq' => h q' (List.mem_cons_of_mem q hq'))
      rw [hrest]
  | program owner p next ih =>
    cases cap with
    | zero => rfl
    | succ cap =>
      simp only [runCleanCap] at h ⊢
      have hrest := ih (cap + 1) (install owner p s).1 h
      rw [hrest]
  | withheldCall x ss next ih =>
    cases cap with
    | zero => rfl
    | succ cap =>
      simp only [runCleanCap] at h ⊢
      have hq : H2 x.pubBytes = H1 x.pubBytes := h x.pubBytes List.mem_cons_self
      have heff : effective s.patches H2 x.pubBytes = effective s.patches H1 x.pubBytes :=
        effective_eq_of_eq s.patches H2 H1 x.pubBytes hq
      rw [heff]
      have hrest := ih (effective s.patches H1 x.pubBytes) cap { s with reads := (x.pubBytes, .requester) :: s.reads }
        (fun q' hq' => h q' (List.mem_cons_of_mem x.pubBytes hq'))
      rw [hrest]

/-- All `D`-addresses touched by `rec` (reads, proposed patches, or pre-call patches). -/
def blockedOf (D : Finset Bytes) (rec : CleanRec) : Finset ↥D :=
  Finset.univ.filter fun q : ↥D =>
    q.val ∈ rec.reads ∨ q.val ∈ rec.patched ∨
    match rec.callKInfo with
    | some (_, _, s_pre, _) => ∃ b owner, (q.val, b, owner) ∈ s_pre.patches
    | none => False

def forbiddenList (rec : CleanRec) : List Bytes :=
  rec.reads ++ rec.patched

theorem install_patches_subset (owner : Nat) (p : Patch Bytes State) (s : OracleState Bytes State) :
    ∀ e ∈ (install owner p s).1.patches, e ∈ s.patches ∨ e.1 ∈ p.map Prod.fst := by
  induction p generalizing s with
  | nil => intro e he; exact Or.inl he
  | cons hd rest ih =>
    intro e he
    simp only [install] at he
    rcases ih _ e he with h1 | h2
    · cases hc : classify s hd.1 <;> simp only [hc] at h1
      · simp only [List.mem_cons] at h1
        rcases h1 with rfl | hs
        · exact Or.inr (List.mem_cons_self)
        · exact Or.inl hs
      · exact Or.inl h1
      · exact Or.inl h1
    · exact Or.inr (List.mem_cons_of_mem hd.1 h2)

theorem runCleanCap_prePatches_in_patched (cap : Nat) (H : Bytes → State)
    (t : CleanTrace) (s : OracleState Bytes State)
    (x : AspisRR.Public) (ss_pre : WalletStore) (s_pre : OracleState Bytes State) (dig : State)
    (hinfo : (runCleanCap cap H t s).callKInfo = some (x, ss_pre, s_pre, dig)) :
    ∀ e ∈ s_pre.patches, e ∈ s.patches ∨ e.1 ∈ (runCleanCap cap H t s).patched := by
  induction t generalizing cap s with
  | done => cases cap <;> simp [runCleanCap] at hinfo
  | read o q next ih =>
    cases cap with
    | zero => simp [runCleanCap] at hinfo
    | succ cap =>
      simp only [runCleanCap] at hinfo ⊢
      exact ih (effective s.patches H q) cap { s with reads := (q, o) :: s.reads } hinfo
  | program owner p next ih =>
    cases cap with
    | zero => simp [runCleanCap] at hinfo
    | succ cap =>
      simp only [runCleanCap] at hinfo ⊢
      intro e he
      rcases ih (cap + 1) (install owner p s).1 hinfo e he with h1 | h2
      · rcases install_patches_subset owner p s e h1 with h3 | h4
        · exact Or.inl h3
        · exact Or.inr (List.mem_append_left _ h4)
      · exact Or.inr (List.mem_append_right _ h2)
  | withheldCall x' ss' next ih =>
    cases cap with
    | zero => simp [runCleanCap] at hinfo
    | succ cap =>
      simp only [runCleanCap, Option.some.injEq, Prod.mk.injEq] at hinfo
      obtain ⟨_, _, rfl, _⟩ := hinfo
      intro e he
      exact Or.inl he

theorem blockedOf_subset_forbiddenList_empty (D : Finset Bytes) (cap : Nat) (H : Bytes → State)
    (t : CleanTrace) :
    let cr := runCleanCap cap H t OracleState.empty
    ∀ q ∈ blockedOf D cr, q.val ∈ forbiddenList cr := by
  intro cr q hq
  unfold blockedOf at hq
  rw [Finset.mem_filter] at hq
  unfold forbiddenList
  rw [List.mem_append]
  rcases hq.2 with hr | hp | hs
  · exact Or.inl hr
  · exact Or.inr hp
  · cases hinfo : cr.callKInfo with
    | none => rw [hinfo] at hs; exact False.elim hs
    | some info =>
      obtain ⟨x, ss_pre, s_pre, dig⟩ := info
      rw [hinfo] at hs
      obtain ⟨b, owner, hmem⟩ := hs
      rcases runCleanCap_prePatches_in_patched cap H t OracleState.empty x ss_pre s_pre dig hinfo
          (q.val, b, owner) hmem with hemp | hpat
      · simp [OracleState.empty] at hemp
      · exact Or.inr hpat

theorem runCleanCap_fiber_iff (D : Finset Bytes) (outside : Bytes → State)
    (cap : Nat) (t : CleanTrace) (s : OracleState Bytes State)
    (rec : CleanRec) (H1 H2 : ↥D → State)
    (hagree : ∀ q ∈ blockedOf D rec, H1 q = H2 q) :
    runCleanCap cap (extendTable D outside H1) t s = rec ↔
    runCleanCap cap (extendTable D outside H2) t s = rec := by
  have heq_reads : ∀ q ∈ rec.reads, extendTable D outside H1 q = extendTable D outside H2 q := by
    intro q hq
    unfold extendTable
    by_cases hm : q ∈ D
    · simp only [dif_pos hm]
      exact hagree ⟨q, hm⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hq⟩)
    · simp only [dif_neg hm]
  constructor
  · intro h1
    rw [← h1]
    exact runCleanCap_local cap (extendTable D outside H1) (extendTable D outside H2) t s
      (fun q hq => (heq_reads q (h1 ▸ hq)).symm)
  · intro h2
    rw [← h2]
    exact runCleanCap_local cap (extendTable D outside H2) (extendTable D outside H1) t s
      (fun q hq => heq_reads q (h2 ▸ hq))

/-! ### 2. Clean campaign trace for `ManySpend.Rpl.provider` -/

def liftProgClean {R : Type} (o : Origin) : Program Bytes State R → (R → CleanTrace) → CleanTrace
  | .done r, k => k r
  | .ask q next, k => .read o q (fun a => liftProgClean o (next a) k)

def extClean {R : Type} (o : Origin) :
    Program Bytes State R → WalletStore → WalletStore → (R × WalletStore × WalletStore → CleanTrace) → CleanTrace
  | .done r, st, ss, k => k (r, st, ss)
  | .ask q next, st, ss, k => .read o q (fun a =>
      extClean o (next a) (observeRead q a st) (observeRead q a ss) k)


end ManySpend.RplHiddenW
end
