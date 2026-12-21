import d1route.Family
import d1route.ExternalCert

noncomputable section
namespace V2Model.D1Route.PathModel
open FG Redirect3 V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3
open V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open V2Model.D1Inst.Chain (keys)
open V2Model.D1Route.ExternalCert
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {h n r k : ℕ} {I V : Type}

/-- Canonical inventory of all notes in `L` owned by any honest key in `x`,
using `Path.external c.salt` so notes created by external or adversarial spenders
are represented without requiring the external spender's key to lie in `Keys h`. -/
def externalInventory (L : CampaignLedger) (x : Keys h) : List (Note h) :=
  (notes L).flatMap fun c =>
    (List.finRange h).filterMap fun j =>
      if c.owner = owner (x j) then some ⟨.external c.salt, j, c.origin⟩ else none

theorem externalInventory_registered (L : CampaignLedger) (x : Keys h) :
    Registered x L (externalInventory L x) := by
  constructor
  · intro b hb
    obtain ⟨c, hc, hb'⟩ := List.mem_flatMap.mp hb
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hb'
    split at hj
    · rename_i hown
      cases hj
      exact ⟨c, hc, rfl, rfl, hown⟩
    · cases hj
  · intro c hc j hown
    refine ⟨⟨.external c.salt, j, c.origin⟩, ?_, rfl, rfl, rfl⟩
    exact List.mem_flatMap.mpr ⟨c, hc, List.mem_filterMap.mpr
      ⟨j, List.mem_finRange j, by simp [hown]⟩⟩

theorem registered_append_external (L : CampaignLedger) (x : Keys h) (req : List (Note h))
    (hreq : ∀ b ∈ req, b.backed d1 x L) :
    Registered x L (req ++ externalInventory L x) := by
  have base := externalInventory_registered L x
  constructor
  · intro b hb
    rcases List.mem_append.mp hb with hr | he
    · exact hreq b hr
    · exact base.present b he
  · intro c hc j hown
    obtain ⟨b, hb, h⟩ := base.complete c hc j hown
    exact ⟨b, List.mem_append_right _ hb, h⟩

/-- Any D1 campaign whose requested spends are backed and whose inventory contains
`externalInventory` satisfies `D1Route.Registry` and `D1.Complete`, including when
external or adversarial spenders transfer notes to honest keys. -/
theorem registry_of_external_inventory (g : Game d1 I V h n r k) (W : Wallet g)
    (p : Pin.Pool g)
    (backedReq : ∀ z, (recovery g W).ok z.1 z.2 →
      ∀ j ∈ (view g (recovery g W) z).2, (g.spend z.1 j).backed d1 z.1 (ledger g W p z))
    (invEq : ∀ z, (recovery g W).ok z.1 z.2 →
      g.inventory z.1 (view g (recovery g W) z) = externalInventory (ledger g W p z) z.1) :
    Registry g W p ∧
    ∀ reg : Registry g W p, D1.Complete g (recovery g W) (history g W p reg) := by
  have reg : Registry g W p := by
    intro z ok
    rw [targets, invEq z ok]
    refine registered_append_external (ledger g W p z) z.1 _ ?_
    intro b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    exact backedReq z ok j hj
  exact ⟨reg, fun _ z ok => (reg z ok).complete⟩

theorem pinRegistry_of_external_inventory (g : Game d1 I V h n r k) (W : Pin.Wallet g)
    (p : Pin.Pool g)
    (backedReq : ∀ z, (Pin.recovery g W).ok z.1 z.2 →
      ∀ j ∈ (view g (Pin.recovery g W) z).2, (g.spend z.1 j).backed d1 z.1 (Pin.ledger g W p z))
    (invEq : ∀ z, (Pin.recovery g W).ok z.1 z.2 →
      g.inventory z.1 (view g (Pin.recovery g W) z) = externalInventory (Pin.ledger g W p z) z.1) :
    Pin.Registry g W p := by
  have reg : ∀ z, (Pin.recovery g W).ok z.1 z.2 →
      Registered z.1 (Pin.ledger g W p z) (targets g z.1 (view g (Pin.recovery g W) z)) := by
    intro z ok
    rw [targets, invEq z ok]
    refine registered_append_external (Pin.ledger g W p z) z.1 _ ?_
    intro b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    exact backedReq z ok j hj
  exact ⟨fun z ok => (reg z ok).present, fun z ok => (reg z ok).complete⟩

/-! ## External-transfer followed by honest spend (two-hop chain) -/

structure ExternalLinks (x : Keys 1) (ext spend : SpendEntry) : Prop where
  extTransfer : ext.pub.kind = .privateTransfer
  extSpender : ext.wit.sk ≠ x 0
  extRecipient : ext.wit.recipientOwner = owner (x 0)
  spendKind : spend.pub.kind = .withdrawal
  spendKey : spend.wit.sk = x 0
  spendSalt : spend.wit.salt = ext.wit.recipientSalt
  spendChangeOwner : spend.wit.changeOwner = owner (x 0)

def receivedFromExternal (ext : SpendEntry) : Note 1 :=
  ⟨Path.received d1 ext.wit.sk ext.wit.salt true, 0, .transferRecipient 0⟩

def changeAfterExternal (ext : SpendEntry) : Note 1 :=
  ⟨.output (receivedFromExternal ext).path 0 false, 0, .spendChange 1⟩

def extChangeNote (ext : SpendEntry) : Note 1 :=
  ⟨.external ext.wit.changeSalt, 0, .spendChange 0⟩

def externalChainInventory (x : Keys 1) (ext : SpendEntry) : List (Note 1) :=
  if ext.wit.changeOwner = owner (x 0) then
    [changeAfterExternal ext, extChangeNote ext]
  else
    [changeAfterExternal ext]

theorem externalChain_registered {x : Keys 1} {ext spend : SpendEntry}
    (h : ExternalLinks x ext spend) (ok : LedgerValid (profile d1) ⟨[], [ext, spend]⟩) :
    Registered x ⟨[], [ext, spend]⟩ ([receivedFromExternal ext] ++ externalChainInventory x ext) := by
  have first : ProfileSpendRelation (profile d1) ext.pub ext.wit := ok.spendsValid 0 (by simp)
  have second : ProfileSpendRelation (profile d1) spend.pub spend.wit := ok.spendsValid 1 (by simp)
  have recSalt : ext.wit.recipientSalt = (receivedFromExternal ext).path.salt d1 x :=
    first.2.2 h.extTransfer
  have chSalt : spend.wit.changeSalt = (changeAfterExternal ext).path.salt d1 x := by
    rw [second.2.1, h.spendKey, h.spendSalt, recSalt]
    rfl
  have extChSalt : ext.wit.changeSalt = (extChangeNote ext).path.salt d1 x := rfl
  have extra : extChangeNote ext ∈ externalChainInventory x ext ↔ ext.wit.changeOwner = owner (x 0) := by
    have ne : extChangeNote ext ≠ changeAfterExternal ext := by
      intro eq
      have h0 : NoteOrigin.spendChange 0 = NoteOrigin.spendChange 1 := congrArg Note.origin eq
      cases h0
    unfold externalChainInventory
    split <;> simp [ne] <;> assumption
  have chMem : changeAfterExternal ext ∈ externalChainInventory x ext := by
    unfold externalChainInventory; split <;> simp
  have members (q : Note 1) : q ∈ [receivedFromExternal ext] ++ externalChainInventory x ext →
      q = receivedFromExternal ext ∨ q = changeAfterExternal ext ∨
        (q = extChangeNote ext ∧ ext.wit.changeOwner = owner (x 0)) := by
    unfold externalChainInventory
    split <;> simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] <;> tauto
  constructor
  · intro q hq
    unfold Note.backed
    simp only [notes, createdNotes, List.zipIdx_cons, List.zipIdx_nil, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, h.extTransfer, h.spendKind, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases members q hq with rfl | rfl | ⟨rfl, own⟩
    · exact ⟨_, Or.inl rfl, rfl, recSalt, h.extRecipient⟩
    · exact ⟨_, Or.inr (Or.inr rfl), rfl, chSalt, h.spendChangeOwner⟩
    · exact ⟨_, Or.inr (Or.inl rfl), rfl, extChSalt, own⟩
  · intro c hc j own
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [notes, createdNotes, List.zipIdx_cons, List.zipIdx_nil, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, h.extTransfer, h.spendKind, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨receivedFromExternal ext, by simp, rfl, rfl, recSalt.symm⟩
    · exact ⟨extChangeNote ext, List.mem_append_right _ (extra.mpr own), rfl, rfl, extChSalt.symm⟩
    · exact ⟨changeAfterExternal ext, List.mem_append_right _ chMem, rfl, rfl, chSalt.symm⟩

/-! ## Concrete external-transfer instance refuting the external-transfer obstruction -/

def extReceived : Note 1 := receivedFromExternal extSpend

def extGame : Game d1 Empty Unit 1 0 0 0 where
  start := Unit
  initialView _ := ()
  wallet _ i := Empty.elim i
  spend _ i := Empty.elim i
  recipient i := Empty.elim i
  plaintext _ i := Empty.elim i
  strategy _ := .done (PMF.pure ())
  submit _ _ _ i := Fin.elim0 i
  accept := V2.Campaign.Pin3.accepts 0
  inventory x _ := if x = keys then [extReceived] else []
  serial _ i := Empty.elim i
  limit := by norm_num

private def emptySeedLaw (R : Finset V2.Sound.RO.Exchange.Bytes) :
    PMF (V2.MultiRho3.Randomness R 0) :=
  (V2.ZK3.uniformOfFintype (V2.ZK3.Campaign.Deferred.Table R)).bind fun t =>
    (V2.ZK3.uniformOfFintype (Fin 0 → V2.Sound.RO.Digest)).bind fun x => PMF.pure (t, x)

def extPinWallet : Pin.Wallet extGame where
  verifier := rfl
  data _ i := Empty.elim i
  geom _ i := Empty.elim i
  link _ i := Empty.elim i
  seeds _ := emptySeedLaw _
  entropy _ := rfl
  masked _ i := Empty.elim i

def extRouteWallet : Wallet extGame where
  verifier := rfl
  value _ i := Empty.elim i
  data _ i := Empty.elim i
  geom _ i := Empty.elim i
  link _ i := Empty.elim i
  input _ i := Empty.elim i
  seeds _ := emptySeedLaw _
  entropy _ := rfl
  masked _ i := Empty.elim i

def extPool : Pin.Pool extGame where
  deposits _ _ := []
  positions _ _ := ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
  slots x _ := if x = keys then [.inl extSpend] else []
  prior x _ e he := by
    by_cases hx : x = keys
    · rw [ite_eq_left hx] at he
      simp only [List.mem_singleton, Sum.inl.injEq] at he
      rw [he]
      exact extSpendValid
    · rw [ite_eq_right hx] at he
      simp at he
  accepted x _ i hi := by
    by_cases hx : x = keys
    · rw [ite_eq_left hx] at hi
      simp at hi
    · rw [ite_eq_right hx] at hi
      simp at hi
  markers x _ := by
    by_cases hx : x = keys
    · rw [ite_eq_left hx]; simp
    · rw [ite_eq_right hx]; simp

theorem extTargetsAtKeys (v : V2.Campaign.View Empty) :
    targets extGame keys v = [extReceived] := by
  have hnil : v.2 = [] := by
    cases h : v.2 with
    | nil => rfl
    | cons i _ => exact Empty.elim i
  simp [targets, extGame, hnil]

theorem extRegisteredAt (x : Keys 1) (v : V2.Campaign.View Empty) :
    Registered x ⟨[], (extPool.slots x v).map fun s => match s with | .inl e => e | .inr i => Fin.elim0 i⟩
      (targets extGame x v) := by
  have hnil : v.2 = [] := by
    cases h : v.2 with
    | nil => rfl
    | cons i _ => exact Empty.elim i
  by_cases hx : x = keys
  · subst hx
    have htar : targets extGame keys v = [extReceived] := extTargetsAtKeys v
    rw [htar]
    change Registered keys ⟨[], [extSpend]⟩ [extReceived]
    have hkind : extSpend.pub.kind = .privateTransfer := rfl
    constructor
    · intro b hb
      rw [List.mem_singleton.mp hb]
      unfold Note.backed
      simp only [notes, createdNotes, List.zipIdx_cons, List.zipIdx_nil, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, hkind, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨_, Or.inl rfl, rfl, extRecipientSaltEq, extRecipientOwnerEq⟩
    · intro c hc j own
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp only [notes, createdNotes, List.zipIdx_cons, List.zipIdx_nil, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, hkind, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨extReceived, List.mem_singleton_self _, rfl, rfl, extRecipientSaltEq.symm⟩
      · exact absurd own extChangeOwnerNe
  · have htar : targets extGame x v = [] := by simp [targets, extGame, hnil, hx]
    rw [htar]
    have hsp : extPool.slots x v = [] := by simp [extPool, hx]
    rw [hsp]
    constructor
    · intro b hb; simp at hb
    · intro c hc; simp [notes, createdNotes] at hc

theorem extPinRegistry : Pin.Registry extGame extPinWallet extPool := by
  have h : ∀ z, Registered z.1 (Pin.ledger extGame extPinWallet extPool z)
      (targets extGame z.1 (view extGame (Pin.recovery extGame extPinWallet) z)) := by
    intro z
    have hle : Pin.ledger extGame extPinWallet extPool z =
        ⟨[], (extPool.slots z.1 (view extGame (Pin.recovery extGame extPinWallet) z)).map
          fun s => match s with | .inl e => e | .inr i => Fin.elim0 i⟩ := by
      unfold Pin.ledger
      dsimp only
      congr 1
      apply List.map_congr_left
      intro s _
      cases s with
      | inl e => rfl
      | inr i => exact Fin.elim0 i
    rw [hle]
    exact extRegisteredAt z.1 _
  exact ⟨fun z _ => (h z).present, fun z _ => (h z).complete⟩

theorem extRouteRegistry : Registry extGame extRouteWallet extPool := by
  intro z _
  have hle : ledger extGame extRouteWallet extPool z =
      ⟨[], (extPool.slots z.1 (view extGame (recovery extGame extRouteWallet) z)).map
        fun s => match s with | .inl e => e | .inr i => Fin.elim0 i⟩ := by
    unfold ledger
    dsimp only
    congr 1
    apply List.map_congr_left
    intro s _
    cases s with
    | inl e => rfl
    | inr i => exact Fin.elim0 i
  rw [hle]
  exact extRegisteredAt z.1 _

theorem extD1Complete :
    D1.Complete extGame (recovery extGame extRouteWallet)
      (history extGame extRouteWallet extPool extRouteRegistry) :=
  fun z ok => (extRouteRegistry z ok).complete

/-- The concrete external transfer recipient note in `extPool` refutes the precondition `hnot`
of `probe_registry_refuted_by_external_transfer` while satisfying `Pin.Registry`,
`D1Route.Registry`, and `D1.Complete`. -/
theorem external_transfer_refutes_obstruction (sw : Live.Tape 0 0) :
    let z : Sample 1 0 0 := (keys, sw)
    let c : CreatedNote :=
      { origin := .transferRecipient 0
        owner := extSpend.wit.recipientOwner
        value := extSpend.wit.outputValue
        assetId := extSpend.pub.assetId
        salt := extSpend.wit.recipientSalt
        commitment := recipientCommitment24 modelPoseidon24Ops extSpend.pub extSpend.wit }
    c ∈ notes (Pin.ledger extGame extPinWallet extPool z) ∧
    c.owner = owner (z.1 0) ∧
    extSpend.wit.sk ≠ z.1 0 ∧
    c.salt = d1 true extSpend.wit.sk extSpend.wit.salt ∧
    Pin.Registry extGame extPinWallet extPool ∧
    Registry extGame extRouteWallet extPool ∧
    ¬ (∀ b ∈ targets extGame z.1 (view extGame (Pin.recovery extGame extPinWallet) z),
      b.path.salt d1 z.1 ≠ c.salt) := by
  refine ⟨?_, extRecipientOwnerEq, extSpenderNe, extRecipientSaltEq,
    extPinRegistry, extRouteRegistry, ?_⟩
  · have hle : Pin.ledger extGame extPinWallet extPool (keys, sw) = ⟨[], [extSpend]⟩ := by
      simp [Pin.ledger, extPool, Pin.entry]
    rw [hle]
    have hkind : extSpend.pub.kind = .privateTransfer := rfl
    simp [notes, createdNotes, hkind]
  · intro hnot
    have mem : extReceived ∈ targets extGame keys
        (view extGame (Pin.recovery extGame extPinWallet) (keys, sw)) := by
      rw [extTargetsAtKeys]
      exact List.mem_singleton_self _
    exact hnot extReceived mem extRecipientSaltEq.symm

/-- Direct negation of the claim that an external transfer to an honest key refutes
`Pin.Registry` (and identically `D1Route.Registry` and `D1.Complete`). -/
theorem not_refuted_by_external_transfer :
    ¬ (∀ (g : Game d1 Empty Unit 1 0 0 0) (W : Pin.Wallet g) (p : Pin.Pool g)
      (z : Sample 1 0 0) (c : CreatedNote),
      c ∈ notes (Pin.ledger g W p z) → c.owner = owner (z.1 0) →
      (∃ sk s, sk ≠ z.1 0 ∧ c.salt = d1 true sk s) → ¬ Pin.Registry g W p) := by
  intro claim
  obtain ⟨sw, _⟩ := (simWorldLaw V2.Cost2.v2EquivF_comp 0 0).support_nonempty
  obtain ⟨hc, hown, hne, hsalt, hreg, _, _⟩ := external_transfer_refutes_obstruction sw
  exact claim extGame extPinWallet extPool (keys, sw) _ hc hown
    ⟨extSpend.wit.sk, extSpend.wit.salt, hne, hsalt⟩ hreg

#print axioms externalInventory_registered
#print axioms registered_append_external
#print axioms registry_of_external_inventory
#print axioms pinRegistry_of_external_inventory
#print axioms externalChain_registered
#print axioms extPinRegistry
#print axioms extRouteRegistry
#print axioms extD1Complete
#print axioms external_transfer_refutes_obstruction
#print axioms not_refuted_by_external_transfer
end V2Model.D1Route.PathModel
