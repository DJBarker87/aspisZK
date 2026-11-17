import AspisCampaignNullifier

/-! Explicit finite collision finder for the model campaign. No resistance
assumption, source refinement, or STATE invariant is asserted. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.Nullifier.Reduction
open FS FS2 AspisR1 AspisR1.SpendRelation AspisV8R15.ExactTowerBase
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
attribute [local instance] Classical.propDecidable

attribute [local irreducible] R0P.ownerKey R0P.noteCommitment R0P.nullifierHash

abbrev Key := Fin 8 → M31Exact
/-- Ordered 18-field input pk || value || asset || salt. The product is an
injective encoding of those fields, with no integer-value alias information. -/
abbrev NoteInput := Key × M31Exact × M31Exact × Key

def noteInput (p : Public) (w : Wspend) : NoteInput :=
  (R0P.ownerKey w.sk, (w.inputValue.val : M31Exact), p.assetId, w.salt)

/-- Domain-tagged inputs to the concrete sponge instances. Owner: domain
0x4153_0001, length 8. Note: domain 0x4153_0003, length 18. -/
inductive Input where
  | owner (sk : Key)
  | note (fields : NoteInput)

def domain : Input → M31Exact
  | .owner _ => 0x4153_0001
  | .note _ => 0x4153_0003

/-- Unpadded field sequence; spongeInit also commits the length. Note absorption
is pk; (value, asset, salt[0..6)); (salt[6..8), 0,0,0,0,0,0). -/
def words : Input → List M31Exact
  | .owner sk => List.ofFn sk
  | .note t => List.ofFn t.1 ++ [t.2.1, t.2.2.1] ++ List.ofFn t.2.2.2

def hash : Input → R0P.Digest M31Exact
  | .owner sk => R0P.ownerKey sk
  | .note t => R0P.noteCommitment t.1 t.2.1 t.2.2.1 t.2.2.2

theorem hash_noteInput (p : Public) (w : Wspend) :
    hash (.note (noteInput p w)) = note p w := by
  unfold hash noteInput note
  rfl

/-- Equal serialized field inputs imply equal structured inputs. -/
theorem words_injective : Function.Injective words := by
  intro a b h
  cases a with
  | owner x =>
    cases b with
    | owner y => exact congrArg Input.owner (List.ofFn_injective h)
    | note y =>
      have hl := congrArg List.length h
      simp [words] at hl
  | note x =>
    cases b with
    | owner y =>
      have hl := congrArg List.length h
      simp [words] at hl
    | note y =>
      change (List.ofFn x.1 ++ [x.2.1, x.2.2.1]) ++ List.ofFn x.2.2.2 =
        (List.ofFn y.1 ++ [y.2.1, y.2.2.1]) ++ List.ofFn y.2.2.2 at h
      have hp := List.append_inj_left h (by simp)
      have hs := List.ofFn_injective (List.append_inj_right h (by simp))
      have hk := List.ofFn_injective (List.append_inj_left hp (by simp))
      have hv := List.append_inj_right hp (by simp)
      have he : x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 := by simpa using hv
      exact congrArg Input.note (Prod.ext hk (Prod.ext he.1 (Prod.ext he.2 hs)))

abbrev Collision := Input × Input
/-- Distinct full inputs in the same domain, equal eight-field outputs. -/
def Valid (c : Collision) : Prop :=
  c.1 ≠ c.2 ∧ domain c.1 = domain c.2 ∧ hash c.1 = hash c.2

theorem valid_encoded (c : Collision) (h : Valid c) :
    words c.1 ≠ words c.2 ∧ domain c.1 = domain c.2 ∧ hash c.1 = hash c.2 :=
  ⟨fun e => h.1 (words_injective e), h.2⟩

abbrev Opening := Public × Wspend

def candidates (a b : Opening) : List Collision :=
  [(.note (noteInput a.1 a.2), .note (noteInput b.1 b.2)),
   (.owner a.2.sk, .owner b.2.sk)]

theorem noteInput_ne (p q : Public) (w z : Wspend)
    (h : ¬(R0P.ownerKey w.sk = R0P.ownerKey z.sk ∧
      (w.inputValue.val : M31Exact) = (z.inputValue.val : M31Exact) ∧
      p.assetId = q.assetId ∧ w.salt = z.salt)) : noteInput p w ≠ noteInput q z := by
  simpa only [ne_eq, noteInput, Prod.mk.injEq] using h

theorem note_valid (x y : NoteInput) (hn : x ≠ y)
    (he : hash (.note x) = hash (.note y)) : Valid (.note x, .note y) :=
  ⟨fun e => hn (Input.note.inj e), rfl, he⟩

theorem owner_valid (x y : Key) (hn : x ≠ y)
    (he : R0P.ownerKey x = R0P.ownerKey y) : Valid (.owner x, .owner y) :=
  ⟨fun e => hn (Input.owner.inj e), rfl, he⟩

theorem collision_candidate (p q : Public) (w z : Wspend)
    (h : NoteCommitmentCollision p q w z ∨ OwnerKeyCollision w z) :
    ∃ c ∈ candidates (p,w) (q,z), Valid c := by
  rcases h with h | h
  · refine ⟨(.note (noteInput p w), .note (noteInput q z)), List.mem_cons_self, ?_⟩
    apply note_valid _ _ (noteInput_ne p q w z h.2)
    exact (hash_noteInput p w).trans (h.1.trans (hash_noteInput q z).symm)
  · exact ⟨(.owner w.sk, .owner z.sk), List.mem_cons_of_mem _ List.mem_cons_self,
      owner_valid w.sk z.sk h.1 h.2⟩

/-- One extractor invocation for an existing accepted position, using exactly
its private coordinate. Parse and extraction use the same recorded view. -/
def opening (D : LiteralByteProtocol.Decoder) {k : Nat}
    (items : List Submission) (coins : PrivateCoins k) (i : Fin k) : Option Opening := do
  let item ← items[i.val]?
  if item.verdict then
    let view := extractionView D item
    let w ← RawRecordedPublicSpendExtractorBin.extract view (coins i)
    let p ← RawCutWordsFromRunPublicValidBin.runDecodedPublic view
    pure (p,w)
  else none

def openings (D : LiteralByteProtocol.Decoder) {k : Nat}
    (items : List Submission) (coins : PrivateCoins k) : List Opening :=
  (List.ofFn (opening D items coins)).filterMap id

theorem opening_mem (D : LiteralByteProtocol.Decoder) {k : Nat}
    (items : List Submission) (coins : PrivateCoins k) (i : Fin k)
    (a : Submission) (p : Public) (w : Wspend)
    (ha : items[i.val]? = some a) (aa : a.verdict = true)
    (ea : Extracted D a (coins i) p w) :
    (p,w) ∈ openings D items coins := by
  have ho : opening D items coins i = some (p,w) := by
    simp [opening, ha, aa, ea.1, ea.2]
  simp only [openings, List.mem_filterMap, List.mem_ofFn]
  exact ⟨some (p,w), ⟨i, ho⟩, rfl⟩

/-- Deterministic finite first-valid scan; no choice of a collision witness. -/
def scan : List Collision → Option Collision
  | [] => none
  | c :: cs => if Valid c then some c else scan cs

theorem scan_complete (cs : List Collision) (h : ∃ c ∈ cs, Valid c) :
    ∃ c, scan cs = some c ∧ Valid c := by
  induction cs with
  | nil => simpa using h
  | cons a cs ih =>
    by_cases ha : Valid a
    · exact ⟨a, by simp [scan, ha], ha⟩
    · have ht : ∃ c ∈ cs, Valid c := by
        rcases h with ⟨c, hc, hv⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact False.elim (ha hv)
        · exact ⟨c,hc,hv⟩
      simpa [scan, ha] using ih ht

def findCollision (os : List Opening) : Option Collision :=
  scan (os.flatMap (fun a => os.flatMap (candidates a)))

/-- Offline extraction is materialized once, before pair enumeration. -/
def finish (D : LiteralByteProtocol.Decoder) {k : Nat}
    (items : List Submission) (coins : PrivateCoins k) : Option Collision :=
  let os := openings D items coins
  findCollision os

theorem reuse_outputs_collision (D : LiteralByteProtocol.Decoder) {k : Nat}
    (items : List Submission) (coins : PrivateCoins k) (h : NoteReuse D items coins) :
    ∃ c, finish D items coins = some c ∧ Valid c := by
  rcases h with ⟨i,j,_,a,b,p,q,w,z,ha,hb,aa,ab,ea,eb,same,different⟩
  have ma := opening_mem D items coins i a p w ha aa ea
  have mb := opening_mem D items coins j b q z hb ab eb
  obtain ⟨c,mc,hc⟩ := collision_candidate p q w z
    (reuse_collision p q w z (extracted_relation D a (coins i) p w ea)
      (extracted_relation D b (coins j) q z eb) same different)
  apply scan_complete
  exact ⟨c, List.mem_flatMap.mpr ⟨(p,w),ma,
    List.mem_flatMap.mpr ⟨(q,z),mb,mc⟩⟩, hc⟩

/-- B(s): execute s once with the campaign's shared oracle, then perform the
finite offline extraction/scan with independent campaign coins. -/
def B (D : LiteralByteProtocol.Decoder) (s : Strategy) {k : Nat}
    (coins : PrivateCoins k) : Program Bytes State (Option Collision) :=
  bind (run D s []) (fun v => .done (finish D v.2 coins))

/-- Exact oracle-query trace equality, including duplicates and rejections. -/
theorem B_trace (D : LiteralByteProtocol.Decoder) (s : Strategy) {k : Nat}
    (coins : PrivateCoins k) (H : Bytes → State) :
    (eval H (B D s coins)).1 = (eval H (run D s [])).1 := by
  simp [B, eval_bind, eval]

theorem B_output (D : LiteralByteProtocol.Decoder) (s : Strategy) {k : Nat}
    (coins : PrivateCoins k) (H : Bytes → State) :
    (eval H (B D s coins)).2 = finish D (eval H (run D s [])).2.2 coins := by
  simp [B, eval_bind, eval]

theorem B_succeeds (D : LiteralByteProtocol.Decoder) (s : Strategy) {k : Nat}
    (coins : PrivateCoins k) (H : Bytes → State)
    (h : NoteReuse D (eval H (run D s [])).2.2 coins) :
    ∃ c, (eval H (B D s coins)).2 = some c ∧ Valid c := by
  rw [B_output]
  exact reuse_outputs_collision D _ coins h

/-- No live oracle surcharge for offline extraction or collision search. -/
theorem B_query_budget (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) (coins : PrivateCoins k) (H : Bytes → State) :
    (eval H (B D s coins)).1.length ≤ Q + 1111 * k := by
  rw [B_trace]
  exact (issued_budget D s H []).trans
    (Nat.add_le_add (budget H).1 (Nat.mul_le_mul_left 1111 (budget H).2))

/-- Exact number of extractor invocations in the materialized openings pass:
one for each accepted existing coordinate; the other coordinates cost none. -/
def extractionCalls {k : Nat} (items : List Submission) : Nat :=
  ((List.ofFn (fun i : Fin k => (items[i.val]?).any (fun a => a.verdict))).filter id).length

theorem extractionCalls_le (k : Nat) (items : List Submission) :
    extractionCalls (k := k) items ≤ k := by
  exact (List.length_filter_le _ _).trans (by simp)

/-- Pushforward of the SAME lazy campaign law and independent private mean.
No independent oracle experiment or probability assumption is substituted. -/
def successProbability (D : LiteralByteProtocol.Decoder) (s : Strategy) (k : Nat) : ℚ :=
  eventProbability D s k (fun items coins => ∃ c, finish D items coins = some c ∧ Valid c)

theorem noteReuse_le_success (D : LiteralByteProtocol.Decoder) (s : Strategy) (k : Nat) :
    noteReuseProbability D s k ≤ successProbability D s k := by
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  apply mean_mono
  intro coins
  exact indicator_mono (reuse_outputs_collision D _ coins)

theorem failure_nonneg (D : LiteralByteProtocol.Decoder) (s : Strategy) (k : Nat) :
    0 ≤ failureProbability D s k := by
  calc
    0 = lazyMean (run D s []) emptyTable (fun _ => (0 : ℚ)) := (lazyMean_const _ _ _).symm
    _ ≤ failureProbability D s k := AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _
      (fun _ => campaignFailureMass_nonneg D k _)

attribute [local irreducible] failureProbability noteReuseProbability
  successProbability Terminal.candidateRhs

/-- Explicit collision reduction with the unchanged round-7 campaign bound. -/
theorem reduction_bound (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) :
    noteReuseProbability D s k ≤ Terminal.candidateRhs Q k + successProbability D s k := by
  have hn := failure_nonneg D s k
  have bound := Round7.failureProbability_bound D s Q k budget
  exact (noteReuse_le_success D s k).trans
    ((le_add_of_nonneg_left hn).trans (add_le_add bound (le_refl (successProbability D s k))))

#check @hash_noteInput
#check @words_injective
#check @valid_encoded
#check @B_succeeds
#check @B_query_budget
#check @extractionCalls_le
#check @noteInput_ne
#check @note_valid
#check @owner_valid
#check @collision_candidate
#check @opening_mem
#check @scan_complete
#check @reuse_outputs_collision
#check @B_trace
#check @B_output
#check @noteReuse_le_success
#check @failure_nonneg
#check @reduction_bound
#print axioms hash_noteInput
#print axioms words_injective
#print axioms valid_encoded
#print axioms B_succeeds
#print axioms B_query_budget
#print axioms extractionCalls_le
#print axioms noteInput_ne
#print axioms note_valid
#print axioms owner_valid
#print axioms collision_candidate
#print axioms opening_mem
#print axioms scan_complete
#print axioms reuse_outputs_collision
#print axioms B_trace
#print axioms B_output
#print axioms noteReuse_le_success
#print axioms failure_nonneg
#print axioms reduction_bound
end AspisCampaign.Nullifier.Reduction
end
