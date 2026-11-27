import AspisOwnerDerive44

/-! Round 44, part 2. Class (d): the physical facts of a call tree that contains NO Pool call and may
contain Token-program calls (as roots or as CPIs of a foreign program).

The Token program's own atoms are never examined: a successful Token call is summarized once, exactly
as in `TokenEffects4`. What keeps the vault credited-or-unchanged is the adopted SPL-LEGACY-EXEC21 /
RUNTIME-CUSTODY21 projections already assembled as `RawRules16` (round 16):

* `rawCustody16`: a successful Token call on the clean live vault either packs amount/state only
  (`PackedEffect11`, owner and configuration unchanged) or the Pool's PDA signed;
* `rawAuthority16`: an encoded positive debit of the clean vault needs the PDA as a signer (the clean
  initial configuration has no delegate and no close authority: `Clean`, `custodyConfigurationBytes`
  compares delegate, delegated amount, close authority and owner with the initial image);
* `rawOrigin16`: the PDA is a signer only under a Pool ancestor;
* `rawForeignWrite16` and the RuntimeOwnerChange8 projection at every atom.

With no Pool call below the root, no ancestor is the Pool, so the PDA never signs: every Token call is
the packed alternative with zero debit. `tree44` proves, by induction on the tree, `Endpoints4`,
`Frames4`, `Nested4`, `TokenEffects4`, `Scope4` for the vault and that the configuration bytes and the
live state byte are preserved from the tree's entry to its exit.

Hypotheses of `tree44` (classes in the record): the adopted complete-trace relation `Raw6` (wiring and
the source of the Token call's `exec` equation), the SPL amount-effect row `amountEffect3 exec token`,
`AllCallsSucceeded` (adopted error-abort row, committed transaction), `RawRules16` (adopted rows
projected at each node), `AmountDomain6` (Token calls are made on an Initialized non-native image),
`Canonical11` and `Initial11` (named initial domain), `NoPool44`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix44
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix43
attribute [local instance] Classical.propDecidable

/-- No call in the tree is addressed to the Pool (Token calls are allowed). -/
def NoPool44 (pool : solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom _ _ => True
  | .seq a b => NoPool44 pool a ∧ NoPool44 pool b
  | .call ix _ _ _ _ _ body => ix.program_id ≠ pool ∧ NoPool44 pool body

def IsCall44 : Execution21 → Prop
  | .call .. => True
  | _ => False

theorem packed_width44 (before after : account_write.AccountCopyV1) (effect : PackedEffect11 before after) :
    after.copied_data.deref.val.length = 165 := by
  obtain ⟨_, head, oa, na, d, t, os, ns, hl, ol, nl, dl, tl, _, a⟩ := effect
  rw [a]
  simp [packed11, hl, nl, dl, tl]

theorem tree44 (writes : Writes6) (exec : Exec6) (pool token pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (initialization : ∃ mint, Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token) (e : Execution21) :
    ∀ (cur : solana_pubkey.Pubkey) (anc : List solana_pubkey.Pubkey),
      (cur ≠ token ∨ IsCall44 e) → pool ∉ anc → NoPool44 pool e → AllCallsSucceeded e →
      Raw6 writes exec e → AmountDomain6 token key e →
      RawRules16 pool token pda initial cur anc e →
      custodyConfigurationBytes (e.pre key) = custodyConfigurationBytes initial → Live11 (e.pre key) →
      Endpoints4 pool token anc e ∧ Frames4 pool token key anc e ∧ Nested4 pool token anc e ∧
      TokenEffects4 pool token key anc e ∧ Scope4 pool token key anc e ∧
      custodyConfigurationBytes (e.post key) = custodyConfigurationBytes initial ∧
      Live11 (e.post key) := by
  have initialOwner : initial.copied_owner = token := initialization.choose_spec.1
  induction e with
  | atom b a =>
    intro cur anc hcur hpool np ab valid dom rules entry live
    have hcur' : cur ≠ token := by
      rcases hcur with h | h
      · exact h
      · exact absurd h (by simp [IsCall44])
    have own : (b key).copied_owner = token := (congrArg Prod.fst entry).trans initialOwner
    have data : (a key).copied_data = (b key).copied_data := rules.1 key own hcur'
    have owner : (a key).copied_owner = (b key).copied_owner :=
      owner_kept_live44 cur key b a rules.2 live
    refine ⟨trivial, data, trivial, trivial, trivial, ?_, ?_⟩
    · change custodyConfigurationBytes (a key) = _
      have : custodyConfigurationBytes (a key) = custodyConfigurationBytes (b key) := by
        simp only [custodyConfigurationBytes, owner, data]
      exact this.trans entry
    · change Live11 (a key)
      change Live11 (b key) at live
      unfold Live11 stateByte11 at *
      rw [data]; exact live
  | seq x y ihx ihy =>
    intro cur anc hcur hpool np ab valid dom rules entry live
    have hcur' : cur ≠ token ∨ IsCall44 x := by
      rcases hcur with h | h
      · exact Or.inl h
      · exact absurd h (by simp [IsCall44])
    have hcur'' : cur ≠ token ∨ IsCall44 y := by
      rcases hcur with h | h
      · exact Or.inl h
      · exact absurd h (by simp [IsCall44])
    have first := ihx cur anc hcur' hpool np.1 ab.1 valid.1 dom.1 rules.1 entry live
    have link : x.post = y.pre := valid.2.2
    have second := ihy cur anc hcur'' hpool np.2 ab.2 valid.2.1 dom.2 rules.2
      (by rw [← link]; exact first.2.2.2.2.2.1) (by rw [← link]; exact first.2.2.2.2.2.2)
    exact ⟨⟨link, first.1, second.1⟩, ⟨first.2.1, second.2.1⟩, ⟨first.2.2.1, second.2.2.1⟩,
      ⟨first.2.2.2.1, second.2.2.2.1⟩, ⟨first.2.2.2.2.1, second.2.2.2.2.1⟩,
      second.2.2.2.2.2.1, second.2.2.2.2.2.2⟩
  | call ix infos signers b a success body ih =>
    intro cur anc hcur hpool np ab valid dom rules entry live
    obtain ⟨hs, abb⟩ := ab
    subst hs
    obtain ⟨notPool, npb⟩ := np
    obtain ⟨ordinary, custody, authority, origin, _, bodyRules⟩ := rules
    have absent : pda ∉ signers := fun signed => hpool (origin signed)
    have postEq : (Execution21.call ix infos signers b a true body).post = a := by
      simp [Execution21.post]
    have domT : (ix.program_id = token → NonNative3 token (b key)) ∧ AmountDomain6 token key body := by
      simpa [AmountDomain6] using dom
    have entry' : custodyConfigurationBytes (b key) = custodyConfigurationBytes initial := entry
    have live' : Live11 (b key) := live
    by_cases isToken : ix.program_id = token
    · have nn : NonNative3 token (b key) := domT.1 isToken
      have packedOrSigned := custody canonical initialization key isToken rfl live' entry'
        (ordinary isToken rfl)
      rcases packedOrSigned with packed | signed
      · have execEq : exec ix b = some a := valid.1
        obtain ⟨op, decoded, effect⟩ := spl (ix, anc) b a key isToken nn execEq
        have width := packed_width44 _ _ packed.1
        refine ⟨fun _ h => absurd isToken h, fun _ h => absurd isToken h,
          ⟨fun h => absurd h notPool, fun _ h => absurd isToken h⟩,
          ⟨fun _ _ => ⟨nn, width, op, decoded, effect⟩, fun _ h => absurd isToken h⟩,
          ⟨fun _ _ op' decoded' => ⟨fun hp => absurd hp hpool, fun _ => ?_⟩,
            fun _ h => absurd isToken h⟩, ?_, ?_⟩
        · by_contra h
          exact absent (authority canonical initialization key anc op' isToken rfl entry'
            (ordinary isToken rfl) nn decoded' (by omega))
        · rw [postEq]; exact (packed_effect_custody11 _ _ packed.1).trans entry'
        · rw [postEq]; exact packed.2
      · exact absurd signed absent
    · have bodyPre : body.pre = b := valid.2.2.1
      have bodyPost : body.post = a := valid.2.2.2
      have hcurBody : ix.program_id ≠ token ∨ IsCall44 body := Or.inl isToken
      have nextNoPool : pool ∉ anc ++ [ix.program_id] := by
        simp [hpool, Ne.symm notPool]
      have child := ih ix.program_id (anc ++ [ix.program_id]) hcurBody nextNoPool npb abb valid.2.1
        domT.2 (bodyRules rfl isToken notPool) (by rw [bodyPre]; exact entry')
        (by rw [bodyPre]; exact live')
      rw [bodyPost] at child
      exact ⟨fun _ _ _ => ⟨bodyPre, bodyPost, child.1⟩, fun _ _ _ => child.2.1,
        ⟨fun h => absurd h notPool, fun _ _ => child.2.2.1⟩,
        ⟨fun h => absurd h isToken, fun _ _ _ => child.2.2.2.1⟩,
        ⟨fun h => absurd h isToken, fun _ _ _ => child.2.2.2.2.1⟩,
        by rw [postEq]; exact child.2.2.2.2.2.1, by rw [postEq]; exact child.2.2.2.2.2.2⟩

#print axioms packed_width44
#print axioms tree44
end AspisRefine.BorrowFix44
end
