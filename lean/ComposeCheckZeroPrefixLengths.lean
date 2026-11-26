import ComposeCheckZeroDrawAddresses

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open PVSim PVSim.Causal PVSim.Prelude PVSim.ConsumerBridge
open PTOP.ComposeWidths35P
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Pure constructor census, independent of every concrete byte address. -/
theorem extra_kind_not_short (P : Nat) (h33 : P ≠ 33) (h39 : P ≠ 39) (f : ExtraFrame) :
    length35 P (extraKind35 f) ≠ 33 ∧ length35 P (extraKind35 f) ≠ 39 := by
  cases f with
  | statement p => exact ⟨h33, h39⟩
  | expand src seed k => cases src <;> simp [extraKind35, length35]
  | precommit p v d n => simp only [extraKind35, length35]; omega
  | maskSeed b d n r => simp [extraKind35, length35]
  | sourceSeed b d n r => simp [extraKind35, length35]
  | attemptBinding b d n => simp [extraKind35, length35]
  | dSeed a s => simp [extraKind35, length35]
  | salt a n tag i seed => simp [extraKind35, length35]

theorem extra_not_short (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (hlen33 : x.pubBytes.length ≠ 33) (hlen39 : x.pubBytes.length ≠ 39)
    (f : ExtraFrame) (op : PublicOperands35 x f) :
    f.address.length ≠ 33 ∧ f.address.length ≠ 39 := by
  have hl := (extra_shape35 x guard f op).1
  have hk := extra_kind_not_short x.pubBytes.length hlen33 hlen39 f
  exact ⟨fun h => hk.1 (hl.symm.trans h),fun h => hk.2 (hl.symm.trans h)⟩

/-- None of the actual sampled prelude's reads can be one of the six
semantic addresses. Public length 39 is explicitly excluded; 33 is already
excluded by the public guard but kept named here for a pure length statement. -/
theorem prelude_reads_not_short (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (hlen33 : x.pubBytes.length ≠ 33) (hlen39 : x.pubBytes.length ≠ 39)
    (variant : Fin 256) (w : Witness) (coins : Coins) (enc : Encoder480)
    (available : Fin 16 → Bool) (store : Store) (H : Hash) :
    ∀ av ∈ (eval H (preludeCode ⟨x,variant⟩ w coins enc available store)).1,
      av.1.length ≠ 33 ∧ av.1.length ≠ 39 := by
  intro av hav
  rw [preludeCode_eval] at hav
  change av ∈ reads H (prelude ⟨x,variant⟩ w coins H (eraseEncoder enc) available store).trace at hav
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hav
  have hop := prelude_operands ⟨x,variant⟩ w coins H (eraseEncoder enc) available store f hf
  have hop' : PublicOperands35 x f := by
    cases f <;> exact hop
  exact extra_not_short x guard hlen33 hlen39 f hop'

/-- The programmed semantic triples therefore preserve the entire sampled
prelude, including its Ready, salts, reservation and chronological trace. -/
theorem programmed_prelude_unchanged (x : AspisRR.Public) (guard : sourcePublicCheck x = true)
    (hlen33 : x.pubBytes.length ≠ 33) (hlen39 : x.pubBytes.length ≠ 39)
    (variant : Fin 256) (w : Witness) (coins : Coins) (enc : Encoder480)
    (available : Fin 16 → Bool) (store : Store) (H K : Hash)
    (unchanged : ∀ b, b.length ≠ 33 → b.length ≠ 39 → K b = H b) :
    eval K (preludeCode ⟨x,variant⟩ w coins enc available store) =
      eval H (preludeCode ⟨x,variant⟩ w coins enc available store) := by
  apply eval_agree8
  intro av hav
  obtain ⟨h33,h39⟩ := prelude_reads_not_short x guard hlen33 hlen39 variant w coins enc available store H av hav
  exact unchanged av.1 h33 h39

#print axioms extra_kind_not_short
#print axioms extra_not_short
#print axioms prelude_reads_not_short
#print axioms programmed_prelude_unchanged
end PTOP.ComposeCheckZero
end
