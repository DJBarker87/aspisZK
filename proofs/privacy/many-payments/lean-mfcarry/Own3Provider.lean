import Own3Proto
import MultiProvider

/-! Repaired statement-indexed provider (`Own3.provider`).
Differs from `MultiTable.provider` ONLY in `base.relation`, `base.relationDecidable`,
`base.witnessValid`, `base.allowedWitness`, and `base.witnessValid_added`:
for EVERY statement `x : AspisRR.Public`, `base.relation x w` checks
`ManySpend.Relation` at `protoOf x` (refusing with `False` when `protoOf x = none`),
instead of falling back to `(rows fallback).protocol`.
On every table row `x = (rows i).publicInput`, `base.relation` and `base.witnessValid`
are proved equal to `MultiTable.provider`'s. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
open Classical

namespace ManySpend.Own3

open V1Close ManySpend.OnePayment ManySpend.Multi ManySpend.MultiTable ManySpend.Own2
open PTOP.R2L PTOP.Satisfier
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2 ManySpend.AdaptivePublic

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

local notation "Wire" => ManySpend2.AspisPublication.Publication

section Own3Provider

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

/-- Statement-derived witness validity: checks `ManySpend.WitnessValid` against
`x`'s own protocol `P` from `protoOf x` (and `False` if `protoOf x = none`). -/
def ownWitnessValid (protoOf : AspisRR.Public → Option (PublicProtocol pivot F E))
    (x : AspisRR.Public) (w : ManySpend.Witness F) : Prop :=
  match protoOf x with
  | some P => ManySpend.WitnessValid pivot P.g P.base (protocolLayout P) P.words P.tower P.terminal x w
  | none => False

/-- Statement-derived relation: checks `ManySpend.Relation` (public shape,
typed witness columns, and `witnessValidClear_added` against `x`'s own `P.terminal`)
when `protoOf x = some P`, and `False` when `protoOf x = none`. -/
def ownRelation (protoOf : AspisRR.Public → Option (PublicProtocol pivot F E))
    (x : AspisRR.Public) (w : ManySpend.Witness F) : Prop :=
  match protoOf x with
  | some P => ManySpend.Relation pivot P.g P.base (protocolLayout P) P.words P.tower P.terminal x w
  | none => False

/-- Agreement of `protoOf` with the finite honest table `rows` on every table row's
statement, so honest allowed requests satisfy the repaired relation/witnessValid. -/
structure ProtoTableAgree {m : Nat}
    (rows : Fin m → Multi.Row pivot F E)
    (protoOf : AspisRR.Public → Option (PublicProtocol pivot F E)) : Prop where
  witnessValid_eq : ∀ (i : Fin m) (w : ManySpend.Witness F),
    ownWitnessValid protoOf (rows i).publicInput w =
      let P := (rows i).protocol
      ManySpend.WitnessValid pivot P.g P.base (protocolLayout P) P.words P.tower P.terminal
        (rows i).publicInput w
  relation_eq : ∀ (i : Fin m) (w : ManySpend.Witness F),
    ownRelation protoOf (rows i).publicInput w =
      let P := (rows i).protocol
      ManySpend.Relation pivot P.g P.base (protocolLayout P) P.words P.tower P.terminal
        (rows i).publicInput w

variable {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (distinct : Function.Injective (fun i => (rows i).publicInput))
variable (protoOf : AspisRR.Public → Option (PublicProtocol pivot F E))
variable (hagree : ProtoTableAgree rows protoOf)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
    (exposed : Wire → List Bytes)

/-- Repaired provider: identical to `MultiTable.provider` on every field except
`base.relation`, `base.relationDecidable`, `base.witnessValid`, `base.allowedWitness`,
and `base.witnessValid_added`, which use `ownRelation protoOf` / `ownWitnessValid protoOf`. -/
def provider : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit
    WalletStore WalletStore (MultiTable.Seed rows) PC50 (MultiTable.SimSample rows) where
  base := {
    publicOf := fun _ _ r => r.publicInput
    allowed := fun _ r => Allowed (Multi.schedulePolicy rows entry) r
    allowedDecidable := fun _ _ => Classical.propDecidable _
    wellFormed := fun x => sourcePublicCheck x = true
    relation := ownRelation protoOf
    relationDecidable := fun _ _ => Classical.propDecidable _
    fixedFamily := fun _ w => ∃ n, Multi.scheduleFamily rows entry n = w
    witnessFor := fun _ _ r => Multi.scheduleFamily rows entry r.note
    witnessFromFamily := fun _ _ r _ => ⟨r.note, rfl⟩
    allowedWellFormed := fun _ _ _ h => h.1
    allowedWitness := fun _ _ r h => by
      have hpub : r.publicInput = (rows (entry r.note)).publicInput := h.2
      have hlu : Multi.lookup rows fallback r.publicInput = entry r.note := by
        rw [hpub]; exact Multi.lookup_entry rows fallback distinct (entry r.note)
      have hty := side.familyTyped r h
      have hval := side.familyValid r h
      rw [hlu] at hty hval
      rw [hpub, hagree.relation_eq (entry r.note) (Multi.scheduleFamily rows entry r.note)]
      exact ⟨by rw [← hpub]; exact h.1, hty, by rw [← hpub]; exact hval⟩
    witnessValid := ownWitnessValid protoOf
    allocationTotal := fun _ r =>
      let row := rows (Multi.lookup rows fallback r.publicInput)
      PTOP.ComposeCheckZero.allocation_total_added row.aw row.ae
    witnessValid_added := fun _ _ r h => by
      have hpub : r.publicInput = (rows (entry r.note)).publicInput := h.2
      have hlu : Multi.lookup rows fallback r.publicInput = entry r.note := by
        rw [hpub]; exact Multi.lookup_entry rows fallback distinct (entry r.note)
      have hval := side.familyValid r h
      rw [hlu] at hval
      rw [hpub, hagree.witnessValid_eq (entry r.note) (Multi.scheduleFamily rows entry r.note)]
      rw [← hpub]; exact hval
    allocation_total_added := fun _ r h => side.allocation r h
    observeRead := observeRead
    simObserveRead := observeRead
    initial := initial
    simInitial := simInitial
    sampler := fun _ _ _ _ st seed => .done (seed.realCoins, st)
    code := fun i c r x w pc st seed =>
      let j := Multi.lookup rows fallback x
      let row := rows j
      let P := row.protocol
      PublicProvider.nativeCode pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain row.aw row.ae serialize
        i c r x w pc st (Multi.projectSeed (MultiTable.protocols rows) j seed)
    simulate := (MultiTable.phases rows fallback serialize).forget
    publicationStatement := ManySpend2.AspisPublication.Publication.statement
    cost := cost
    charges := charges }
  simulateP := MultiTable.phases rows fallback serialize
  exposed := exposed

theorem provider_coherent :
    (provider rows fallback entry side distinct protoOf hagree initial simInitial cost charges serialize exposed).Coherent :=
  rfl

/-- On every table row `x = (rows i).publicInput`, `Own3.provider.base.relation`
equals `MultiTable.provider.base.relation`. -/
theorem provider_relation_on_table (i : Fin m) (w : ManySpend.Witness F) :
    (provider rows fallback entry side distinct protoOf hagree initial simInitial cost charges serialize exposed).base.relation
        (rows i).publicInput w =
      (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed).base.relation
        (rows i).publicInput w := by
  dsimp only [provider, MultiTable.provider]
  rw [Multi.lookup_entry rows fallback distinct i]
  exact hagree.relation_eq i w

/-- On every table row `x = (rows i).publicInput`, `Own3.provider.base.witnessValid`
equals `MultiTable.provider.base.witnessValid`. -/
theorem provider_witnessValid_on_table (i : Fin m) (w : ManySpend.Witness F) :
    (provider rows fallback entry side distinct protoOf hagree initial simInitial cost charges serialize exposed).base.witnessValid
        (rows i).publicInput w =
      (MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed).base.witnessValid
        (rows i).publicInput w := by
  dsimp only [provider, MultiTable.provider]
  rw [Multi.lookup_entry rows fallback distinct i]
  exact hagree.witnessValid_eq i w

end Own3Provider

/-- For any finite compiled schedule and any `ownEffects`, `ownProtoOf ownEffects`
agrees with `compiledRows schedule` on every table row. -/
theorem ownProtoOf_compiled_tableAgree
    (schedule : List CompiledPayment) (ownEffects : Compile.SourceEffects) :
    ProtoTableAgree (compiledRows schedule) (Own2.ownProtoOf ownEffects) where
  witnessValid_eq := fun i w => by
    obtain ⟨hproto, hw, _⟩ := ownProtoOf_compiled_relation_eq ownEffects schedule[i]
    dsimp only [ownWitnessValid, compiledRows]
    rw [hproto]
    exact hw w
  relation_eq := fun i w => by
    obtain ⟨hproto, _, hr⟩ := ownProtoOf_compiled_relation_eq ownEffects schedule[i]
    dsimp only [ownRelation, compiledRows]
    rw [hproto]
    exact hr w

end ManySpend.Own3
end

#print axioms ManySpend.Own3.provider_coherent
#print axioms ManySpend.Own3.provider_relation_on_table
#print axioms ManySpend.Own3.provider_witnessValid_on_table
#print axioms ManySpend.Own3.ownProtoOf_compiled_tableAgree
