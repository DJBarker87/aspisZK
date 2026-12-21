import extract6.Chain

namespace V2Model.Extract6
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Cost V2.Cost.CostM V2.Cost3
open V2Model.B3Replay V2Model.B3
set_option autoImplicit false
set_option maxRecDepth 4096

def bounded (n : ℕ) (x : Exchange.Bytes) : Prop :=
  x.length = 2 + 4*n + 32 ∧
  ∀ i : Fin n, (readU32LeM (x.drop 2) (4*i.val)).val < V2.Sound.p

theorem checked {tag n : ℕ} {x : Exchange.Bytes} (ok : canonical tag n x = true) :
    bounded n x := by
  simp only [canonical,Bool.and_eq_true,beq_iff_eq,checkWordsM,bind_val,tabM_val,
    mk_pure_val,allTrue_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ok.2⟩

theorem rejects_alias {tag n : ℕ} {x : Exchange.Bytes} (i : Fin n)
    (bad : V2.Sound.p ≤ (readU32LeM (x.drop 2) (4*i.val)).val) :
    canonical tag n x ≠ true :=
  fun yes => (Nat.not_lt.mpr bad) ((checked yes).2 i)

theorem wordBounds (i : Fin 2) :
    let idx := (indexByteTraceM (logAt i)).val
    ∃ rc, replay idx (offers i) = some rc ∧ rc.roots.firstDigest = rootAt i ∧
      ∀ u ∈ first, let a := atRoots idx.merkle rc.roots
        bounded 128 (a.first u) ∧ bounded 40 (a.second u) ∧ bounded 40 (a.folded u.1) := by
  obtain ⟨rc,ha,hr,h⟩ := (payments i).2.2.1
  refine ⟨rc,ha,hr,fun u hu => ?_⟩
  have q := h u hu
  simp only [clean,Bool.and_eq_true] at q
  exact ⟨checked q.1.1,checked q.1.2,checked q.2⟩

theorem wrongRoot (i : Fin 2) (d : Digest) (ne : d ≠ rootAt i) :
    ¬ validPaths (indexByteTraceM (logAt i)).val (offers i) d := by
  obtain ⟨rc,a,b,_⟩ := (payments i).2.2.1
  rintro ⟨rc',a',b',_⟩
  have eq := Option.some.inj (a.symm.trans a')
  subst rc'
  exact ne (b'.symm.trans b)

theorem noOtherSpend (i : Fin 2) (e : SpendEntryB3) (bad : ¬ Spend e.pub e.wit) :
    entry (logAt i) i ≠ some e := by
  intro hit
  obtain ⟨got,ok⟩ := (payments i).2.2.2
  exact bad (Option.some.inj (got.symm.trans hit) ▸ ok)

#print axioms rejects_alias
#print axioms wordBounds
#print axioms wrongRoot
#print axioms noOtherSpend
end V2Model.Extract6
