import RplB4Defs
import AspisRRTableB4Tree

/-! Abstract slot system (`tbl6`): `CoreInfo`, `coreSlotSys`, and the path-mapping helper
`coreSlotSys_mkPath`. Depends on the campaign run only through the three table functions
`info`, `priorReads`, and `earlierPatches`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TableCore

open HonestCall HonestCall.Rev2
open V1Close
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open ManySpend ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.Root ManySpend.Rpl.Root2 ManySpend.Rpl.Root3 ManySpend.Rpl.B4
open AspisRR.TableB4

/-- Per-table publication metadata extracted by a run: `(j, pub, replay, before)`. -/
abbrev CoreInfo :=
  Fin PTOP.CallLawPivot.K × PVSim.Causal.Publication × List (Bytes × State) × ManySpend.Rpl.TreeReader

/-- Abstract raw-oracle `CallSlotSystem D` parameterized solely by `info`, `priorReads`,
and `earlierPatches`. Literally `rplSlotSys` with those three functions as variables. -/
def coreSlotSys (D : Finset Bytes) (defaultState : State)
    (info : (↥D → State) → Option CoreInfo)
    (priorReads earlierPatches : (↥D → State) → List Bytes) :
    CallSlotSystem D where
  priorReads := priorReads
  earlierPatches := earlierPatches
  slotId table p h :=
    match info table with
    | none => h.val
    | some (_, pub, _, _) =>
      if hpos : 0 < pub.openings.length then
        let t : Fin 3 := ⟨p.val / 22, by have := p.isLt; unfold pathsPerCall at this; omega⟩
        let qIdx := (p.val % 22) % pub.openings.length
        let o := opening (pub.openings[qIdx]'(Nat.mod_lt _ hpos)) t
        Nat.pair t.val (Nat.pair h.val (o.position / 2 ^ h.val))
      else h.val
  sib table p h :=
    match info table with
    | none => 0
    | some (_, pub, _, before) =>
      if hpos : 0 < pub.openings.length then
        let t : Fin 3 := ⟨p.val / 22, by have := p.isLt; unfold pathsPerCall at this; omega⟩
        let qIdx := (p.val % 22) % pub.openings.length
        let o := opening (pub.openings[qIdx]'(Nat.mod_lt _ hpos)) t
        treeValT (tableLookup defaultState table) pub before h.val t (sibIdxT (o.position / 2 ^ h.val))
      else 0
  side table p h :=
    match info table with
    | none => true
    | some (_, pub, _, _) =>
      if hpos : 0 < pub.openings.length then
        let t : Fin 3 := ⟨p.val / 22, by have := p.isLt; unfold pathsPerCall at this; omega⟩
        let qIdx := (p.val % 22) % pub.openings.length
        let o := opening (pub.openings[qIdx]'(Nat.mod_lt _ hpos)) t
        decide ((o.position / 2 ^ h.val) % 2 = 0)
      else true
  childAddr table p h :=
    let pr := priorReads table
    let ep := earlierPatches table
    match info table with
    | none =>
      recChildAddrT defaultState table (dummyAddrT D (pr ++ ep)) (fun _ => 0) (fun _ => true) h.val h.isLt
    | some (_, pub, _, before) =>
      if hpos : 0 < pub.openings.length then
        let t : Fin 3 := ⟨p.val / 22, by have := p.isLt; unfold pathsPerCall at this; omega⟩
        let qIdx := (p.val % 22) % pub.openings.length
        let o := opening (pub.openings[qIdx]'(Nat.mod_lt _ hpos)) t
        let a0 := AspisRR.Fixed.saltedLeafAddress o.leaf.tag o.leaf.payload o.leaf.salt
        recChildAddrT defaultState table a0
          (fun h' => treeValT (tableLookup defaultState table) pub before h'.val t (sibIdxT (o.position / 2 ^ h'.val)))
          (fun h' => decide ((o.position / 2 ^ h'.val) % 2 = 0))
          h.val h.isLt
      else
        recChildAddrT defaultState table (dummyAddrT D (pr ++ ep)) (fun _ => 0) (fun _ => true) h.val h.isLt

/-- Map a published `(t₁, q₁ ∈ pub.openings)` to a slot path `p₁ : Fin pathsPerCall` whose
`childAddr`, `nodeAddrAt`, and `slotId` match `treeNodeAddrT` and `Nat.pair` at every level. -/
theorem coreSlotSys_mkPath
    (D : Finset Bytes) (defaultState : State)
    (info : (↥D → State) → Option CoreInfo)
    (priorReads earlierPatches : (↥D → State) → List Bytes)
    (table : ↥D → State)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication)
    (replay : List (Bytes × State)) (before : ManySpend.Rpl.TreeReader)
    (hinfo : info table = some (j, pub, replay, before))
    (hcoh : LeafCoherent pub) (hlen22 : pub.openings.length ≤ 22)
    (t₁ : Fin 3) (q₁ : PVSim.Causal.QueryOpening8) (hq₁ : q₁ ∈ pub.openings) :
    let S := coreSlotSys D defaultState info priorReads earlierPatches
    ∃ p₁ : Fin pathsPerCall,
      (∀ h₁ : Fin levelsPerCall,
        S.childAddr table p₁ h₁ =
          treeNodeAddrT (tableLookup defaultState table) pub before h₁.val t₁ ((opening q₁ t₁).position / 2 ^ h₁.val)) ∧
      (∀ h₁ : Fin levelsPerCall,
        S.nodeAddrAt defaultState table p₁ h₁ =
          treeNodeAddrT (tableLookup defaultState table) pub before (h₁.val + 1) t₁ ((opening q₁ t₁).position / 2 ^ (h₁.val + 1))) ∧
      (∀ h₁ : Fin levelsPerCall,
        S.slotId table p₁ h₁ =
          Nat.pair t₁.val (Nat.pair h₁.val ((opening q₁ t₁).position / 2 ^ h₁.val))) := by
  intro S
  have hpos : 0 < pub.openings.length := List.length_pos_of_mem hq₁
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hq₁
  have hidx22 : idx < 22 := lt_of_lt_of_le hidx_lt hlen22
  let p₁ : Fin pathsPerCall := ⟨t₁.val * 22 + idx, by unfold pathsPerCall; have := t₁.isLt; omega⟩
  have ht₁_eq : (⟨p₁.val / 22, by have := p₁.isLt; unfold pathsPerCall at this; omega⟩ : Fin 3) = t₁ := by
    apply Fin.ext; dsimp [p₁]; omega
  have hmod_eq : (p₁.val % 22) % pub.openings.length = idx := by
    have h1 : p₁.val % 22 = idx := by dsimp [p₁]; omega
    rw [h1, Nat.mod_eq_of_lt hidx_lt]
  have hq₁_eq : pub.openings[(p₁.val % 22) % pub.openings.length]'(Nat.mod_lt _ hpos) = q₁ := by
    simpa [hmod_eq] using hidx_eq
  have hca : ∀ h₁ : Fin levelsPerCall,
      S.childAddr table p₁ h₁ =
        treeNodeAddrT (tableLookup defaultState table) pub before h₁.val t₁ ((opening q₁ t₁).position / 2 ^ h₁.val) := by
    intro h₁
    dsimp only [S, coreSlotSys]; rw [hinfo]; simp only [hpos, ↓reduceDIte]
    have hrec := recChildAddrT_eq_treeNodeAddr defaultState table pub before t₁ q₁ hq₁ hcoh h₁.val h₁.isLt
    simpa [ht₁_eq, hq₁_eq] using hrec
  refine ⟨p₁, hca, ?_, ?_⟩
  · intro h₁
    unfold CallSlotSystem.nodeAddrAt
    rw [hca h₁, ← treeValT_eq_lookup_treeNodeAddr (tableLookup defaultState table) pub before hcoh t₁ q₁ hq₁ h₁.val]
    have hsib : S.sib table p₁ h₁ =
        treeValT (tableLookup defaultState table) pub before h₁.val t₁ (sibIdxT ((opening q₁ t₁).position / 2 ^ h₁.val)) := by
      dsimp only [S, coreSlotSys]; rw [hinfo]; simp only [hpos, ↓reduceDIte, ht₁_eq, hq₁_eq]
    have hside : S.side table p₁ h₁ = decide (((opening q₁ t₁).position / 2 ^ h₁.val) % 2 = 0) := by
      dsimp only [S, coreSlotSys]; rw [hinfo]; simp only [hpos, ↓reduceDIte, ht₁_eq, hq₁_eq]
    rw [hsib, hside]
    simp only [treeNodeAddrT]
    have hdiv : (opening q₁ t₁).position / 2 ^ (h₁.val + 1) = ((opening q₁ t₁).position / 2 ^ h₁.val) / 2 := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    rw [hdiv]
    by_cases hpar : ((opening q₁ t₁).position / 2 ^ h₁.val) % 2 = 0
    · have h1 : 2 * (((opening q₁ t₁).position / 2 ^ h₁.val) / 2) = (opening q₁ t₁).position / 2 ^ h₁.val := by omega
      have h2 : 2 * (((opening q₁ t₁).position / 2 ^ h₁.val) / 2) + 1 = sibIdxT ((opening q₁ t₁).position / 2 ^ h₁.val) := by
        unfold sibIdxT; simp [hpar]; omega
      rw [if_pos (by simp [hpar]), h2, h1]
    · have h1 : 2 * (((opening q₁ t₁).position / 2 ^ h₁.val) / 2) = sibIdxT ((opening q₁ t₁).position / 2 ^ h₁.val) := by
        unfold sibIdxT; simp [hpar]; omega
      have h2 : 2 * (((opening q₁ t₁).position / 2 ^ h₁.val) / 2) + 1 = (opening q₁ t₁).position / 2 ^ h₁.val := by omega
      rw [if_neg (by simp [hpar]), h2, h1]
  · intro h₁
    dsimp only [S, coreSlotSys]; rw [hinfo]; simp only [hpos, ↓reduceDIte, ht₁_eq, hq₁_eq]
    have ht₁_val : p₁.val / 22 = t₁.val := congrArg Fin.val ht₁_eq
    rw [ht₁_val]

/-- Leaf address of a `childOf (openingPathAt 18 ...)` opening in `replacePublication`. -/
theorem openingLeaf_childOf_replace (tr : ManySpend.Rpl.TreeReader)
    (qElt : PVSim.Causal.QueryOpening8) (t : Fin 3) :
    openingLeaf (childOf (openingPathAt 18 (opening
      (PVSim.Causal.QueryOpening8.mk qElt.query
        (replaceOpening tr 0 qElt.c1)
        (replaceOpening tr 1 qElt.c2)
        (replaceOpening tr 2 qElt.folded)) t))) =
    AspisRR.Fixed.saltedLeafAddress (opening qElt t).leaf.tag
      (opening qElt t).leaf.payload (opening qElt t).leaf.salt := by
  have hchild : ∀ {A D : Type} {n : Nat} (op : AspisRR.BlitzB2cW2.Opening A D (n + 1)),
      openingLeaf (childOf op) = openingLeaf op := by
    intro A D n op; cases op <;> rfl
  have hpath : ∀ (a : Bytes) (sibs : Nat → State) (n pos : Nat),
      openingLeaf (ManySpend.Rpl.B2c.path a sibs n pos) = a := by
    intro a sibs n
    induction n with
    | zero => intro pos; rfl
    | succ m ih => intro pos; simp only [ManySpend.Rpl.B2c.path]; split_ifs <;> exact ih _
  have hopen : ∀ (t' : Fin 3),
      opening (PVSim.Causal.QueryOpening8.mk qElt.query
        (replaceOpening tr 0 qElt.c1)
        (replaceOpening tr 1 qElt.c2)
        (replaceOpening tr 2 qElt.folded)) t' =
      replaceOpening tr t' (opening qElt t') := by
    intro t'; fin_cases t' <;> rfl
  rw [hopen t, hchild]
  exact hpath _ _ 18 _

end AspisRR.TableCore

#check @AspisRR.TableCore.coreSlotSys
#check @AspisRR.TableCore.coreSlotSys_mkPath
#print axioms AspisRR.TableCore.coreSlotSys_mkPath
#check @AspisRR.TableCore.openingLeaf_childOf_replace
#print axioms AspisRR.TableCore.openingLeaf_childOf_replace
