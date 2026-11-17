Round 6 — exact statements and audits


docs/research/future-version/lean/refine/AspisVaultTraceComplete6.lean SHA256 0c9b1f1af586e1ed1219fc28889968d093b50d5d07ef39e54bc2d96fccc5dc6e

   1 import AspisVaultReceiptGap5
   2 import AspisVaultConservationStatement4
   3 
   4 /-! RUNTIME-CUSTODY21, adopted complete-trace paragraph, verbatim:
   5 
   6 The ordered instruction/CPI/write trace is complete and faithful to validator
   7 execution, including every writable-account effect and success/failure result.
   8 Nested failed calls roll back to their entry states. Top-level instruction
   9 failure aborts instruction effects. Full transaction endpoints also contain
  10 fee effects and, for validated durable-nonce transactions, the retained nonce
  11 advance. These runtime preprocessing and rollback effects must instantiate
  12 `atom before entry` and `rollback before entry tentative rolledBack` in the
  13 new relation; no claim that failed physical post-state equals original pre-state
  14 is made.
  15 
  16 This projection relates two RAW trees, not receipts or an amount equation.
  17 `validator` must be the actual complete validator tree, with the same raw write
  18 and instruction interpretations. Its physical instantiation remains a release
  19 obligation. Equality includes all atoms, call bodies, outcomes and endpoints.
  20 EntryOwner and RuntimeAtomic6 remain named and pending.
  21 -/
  22 noncomputable section
  23 namespace AspisRefine.Pool.VaultCons.Trace6
  24 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  25 attribute [local instance] Classical.propDecidable
  26 
  27 abbrev Exec6 := solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState
  28 abbrev Writes6 := PhysicalAccountState → PhysicalAccountState → Prop
  29 
  30 def Invoke6 (exec : Exec6) (ix : solana_instruction.Instruction)
  31     (_ : Slice solana_account_info.AccountInfo) (_ : List solana_pubkey.Pubkey)
  32     (b a : PhysicalAccountState) (success : Bool) (_ : Execution21) : Prop :=
  33   if success then exec ix b = some a else True
  34 
  35 /-- Raw validator relation, including writes, recursive endpoints and errors.
  36 The relation is separately instantiated, not inferred from endpoint rows. -/
  37 def Raw6 (writes : Writes6) (exec : Exec6) (e : Execution21) : Prop :=
  38   e.Valid writes (Invoke6 exec)
  39 
  40 end AspisRefine.Pool.VaultCons.Trace6
  41 namespace AspisX2
  42 open AspisRefine.Payment AspisRefine.Pool.VaultCons.Trace6
  43 
  44 def _root_.AspisContracts.RUNTIME_CUSTODY21.traceComplete6
  45     (writes : Writes6) (exec : Exec6) (validator observed : Execution21) : Prop :=
  46   observed = validator ∧ Raw6 writes exec validator
  47 end AspisX2
  48 namespace AspisRefine.Pool.VaultCons.Trace6
  49 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  50 attribute [local instance] Classical.propDecidable
  51 
  52 /-- Data only. Paths distinguish identical repeated instructions; ancestors
  53 are outermost first and exclude the current instruction. -/
  54 structure Occurrence6 where
  55   path : List Nat
  56   receipt : Receipt1
  57   before : PhysicalAccountState
  58   after : PhysicalAccountState
  59 
  60 /-- Entry order. A failed enclosing call suppresses its WHOLE subtree from
  61 committed effects. The raw contract still retains that subtree and its result. -/
  62 def occurrences6 (path : List Nat) (ancestors : List solana_pubkey.Pubkey) :
  63     Execution21 → List Occurrence6
  64   | .atom _ _ => []
  65   | .seq a b => occurrences6 (path ++ [0]) ancestors a ++ occurrences6 (path ++ [1]) ancestors b
  66   | .call ix _ _ b a success body => if success then
  67       ⟨path,(ix,ancestors),b,a⟩ :: occurrences6 (path ++ [0]) (ancestors ++ [ix.program_id]) body
  68     else []
  69 
  70 def touches6 (key : solana_pubkey.Pubkey) (o : Occurrence6) : Prop :=
  71   ∃ m ∈ o.receipt.1.accounts.val, m.pubkey = key
  72 
  73 def vaultOccurrences6 (key : solana_pubkey.Pubkey) (e : Execution21) : List Occurrence6 :=
  74   (occurrences6 [] [] e).filter (fun o => touches6 key o)
  75 
  76 /-- This is precisely the Receipt1 list accepted by the unchanged round-4
  77 statement. Positions and duplicate instructions are retained by List.map. -/
  78 def receipts6 (key : solana_pubkey.Pubkey) (e : Execution21) : List Receipt1 :=
  79   (vaultOccurrences6 key e).map Occurrence6.receipt
  80 
  81 def flagged6 (pool key : solana_pubkey.Pubkey) (e : Execution21) : List (Receipt1 × Bool) :=
  82   (receipts6 key e).map (fun r => (r,decide (pool ∈ r.2)))
  83 
  84 /-- COMPLETE ordered positional projection, stronger than set equality:
  85 no permutation, deduplication or ancestor replacement is permitted. -/
  86 theorem complete_ordered6 (writes : Writes6) (exec : Exec6)
  87     (validator observed : Execution21)
  88     (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator observed)
  89     (key : solana_pubkey.Pubkey) :
  90     vaultOccurrences6 key observed =
  91       (occurrences6 [] [] validator).filter (fun o => touches6 key o) ∧
  92     receipts6 key observed = (vaultOccurrences6 key validator).map Occurrence6.receipt := by
  93   rcases complete with ⟨rfl,_⟩
  94   exact ⟨rfl,rfl⟩
  95 
  96 theorem pool_ancestry6 (pool key : solana_pubkey.Pubkey) (e : Execution21)
  97     (r : Receipt1) (flag : Bool) (member : (r,flag) ∈ flagged6 pool key e) :
  98     flag = true ↔ pool ∈ r.2 := by
  99   obtain ⟨s,_,eq⟩ := List.mem_map.mp member
 100   cases eq
 101   simp
 102 
 103 theorem failed_subtree6 (path : List Nat) (ancestors : List solana_pubkey.Pubkey)
 104     (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
 105     (signers : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (body : Execution21) :
 106     occurrences6 path ancestors (.call ix infos signers b a false body) = [] := rfl
 107 
 108 /-- Raw instruction effects for every occurrence, with the SAME exec as the
 109 complete-trace row. No extra per-occurrence source-success premise is needed. -/
 110 theorem occurrence_exec6 (writes : Writes6) (exec : Exec6) (e : Execution21)
 111     (valid : Raw6 writes exec e) (path : List Nat)
 112     (ancestors : List solana_pubkey.Pubkey) (o : Occurrence6)
 113     (member : o ∈ occurrences6 path ancestors e) :
 114     exec o.receipt.1 o.before = some o.after := by
 115   induction e generalizing path ancestors with
 116   | atom b a => simp [occurrences6] at member
 117   | seq a b ia ib =>
 118     rcases List.mem_append.mp member with ha | hb
 119     · exact ia valid.1 _ _ ha
 120     · exact ib valid.2.1 _ _ hb
 121   | call ix infos signers b a success body ih =>
 122     cases success with
 123     | false => simp [occurrences6] at member
 124     | true =>
 125       rcases List.mem_cons.mp member with eq | later
 126       · subst o; exact valid.1
 127       · exact ih valid.2.1 _ _ later
 128 
 129 /-- G1 applied to every selected Token occurrence on its EXISTING domain.
 130 Frozen-input coverage is deliberately not asserted. -/
 131 theorem occurrence_amountEffect6 (writes : Writes6) (exec : Exec6)
 132     (validator observed : Execution21)
 133     (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator observed)
 134     (token key : solana_pubkey.Pubkey)
 135     (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
 136     (o : Occurrence6) (member : o ∈ vaultOccurrences6 key observed)
 137     (program : o.receipt.1.program_id = token)
 138     (domain : NonNative3 token (o.before key)) :
 139     ∃ op, instructionOp3 o.receipt = some op ∧ RawEffect3 op key (o.before key) (o.after key) := by
 140   have raw : Raw6 writes exec observed := complete.1.symm ▸ complete.2
 141   exact spl o.receipt o.before o.after key program domain
 142     (occurrence_exec6 writes exec observed raw [] [] o (List.mem_filter.mp member).1)
 143 
 144 /-- Scoped effect fold. Atoms are raw WRITE effects; successful invocations
 145 fold their full child execution. Failed invocations return their ENTRY state,
 146 without folding any tentative child effect into the enclosing execution.
 147 This does not add inclusive parent deltas to child deltas (double counting).
 148 The raw source effect at a successful call is exec ix entry, as proved above. -/
 149 def EffectFold6 (writes : Writes6) : Execution21 → PhysicalAccountState → PhysicalAccountState → Prop
 150   | .atom _ _, b, a => writes b a
 151   | .seq x y, b, a => ∃ mid, EffectFold6 writes x b mid ∧ EffectFold6 writes y mid a
 152   | .call _ _ _ _ _ success body, b, a =>
 153       if success then EffectFold6 writes body b a else a = b
 154 
 155 theorem endpoint_fold6 (writes : Writes6) (exec : Exec6) (e : Execution21)
 156     (valid : Raw6 writes exec e) : EffectFold6 writes e e.pre e.post := by
 157   induction e with
 158   | atom b a => exact valid
 159   | seq a b ia ib =>
 160     exact ⟨a.post,ia valid.1,valid.2.2 ▸ ib valid.2.1⟩
 161   | call ix infos signers b a success body ih =>
 162     cases success with
 163     | false => exact rfl
 164     | true =>
 165       have h := ih valid.2.1
 166       rw [valid.2.2.1,valid.2.2.2] at h
 167       exact h
 168 
 169 /-- Amount endpoint is the observation of the same raw effect fold. This is
 170 an endpoint reconstruction, NOT the D/W/U conservation equation. RawEffect3
 171 for every successful Token occurrence is supplied by occurrence_amountEffect6.
 172 A flat sum/classification and Frozen coverage belong to later composition. -/
 173 theorem endpoint_amount_fold6 (writes : Writes6) (exec : Exec6)
 174     (validator observed : Execution21)
 175     (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator observed)
 176     (key : solana_pubkey.Pubkey) :
 177     ∃ endpoint, EffectFold6 writes observed observed.pre endpoint ∧
 178       endpoint = observed.post ∧ vaultAmount1 (endpoint key) = vaultAmount1 (observed.post key) := by
 179   exact ⟨observed.post,endpoint_fold6 writes exec observed (complete.1.symm ▸ complete.2),rfl,rfl⟩
 180 
 181 /-- Domain of the EXISTING G1 projection, at every committed Token call.
 182 This is a caller/domain obligation, not Frozen coverage or an effect premise. -/
 183 def AmountDomain6 (token key : solana_pubkey.Pubkey) : Execution21 → Prop
 184   | .atom _ _ => True
 185   | .seq a b => AmountDomain6 token key a ∧ AmountDomain6 token key b
 186   | .call ix _ _ b _ success body => if success then
 187       (ix.program_id = token → NonNative3 token (b key)) ∧ AmountDomain6 token key body
 188     else True
 189 
 190 /-- Relational amount-effect fold. Inclusive Token effects summarize their
 191 scope once; other programs expand to their ordered children and raw WRITE
 192 steps. All descendants remain in receipts6 and receive their own G1 audit.
 193 This scope rule avoids adding inclusive parent effects to child effects.
 194 Deletion remains none, rather than silently becoming a surviving zero. -/
 195 def AmountFold6 (writes : Writes6) (token key : solana_pubkey.Pubkey)
 196     (ancestors : List solana_pubkey.Pubkey) : Execution21 → Option Nat → Option Nat → Prop
 197   | .atom _ _, input, output => ∃ b a, writes b a ∧
 198       vaultAmount1 (b key) = input ∧ vaultAmount1 (a key) = output
 199   | .seq x y, input, output => ∃ mid, AmountFold6 writes token key ancestors x input mid ∧
 200       AmountFold6 writes token key ancestors y mid output
 201   | .call ix _ _ _ _ success body, input, output =>
 202       if success then
 203         if ix.program_id = token then
 204           ∃ op b a, instructionOp3 (ix,ancestors) = some op ∧
 205             RawEffect3 op key b a ∧ vaultAmount1 b = input ∧ vaultAmount1 a = output
 206         else AmountFold6 writes token key (ancestors ++ [ix.program_id]) body input output
 207       else output = input
 208 
 209 /-- Endpoint AMOUNT equals the scoped fold of G1 effects and raw writes.
 210 No D/W/U equation or unmatched-debit exclusion is assumed or concluded. -/
 211 theorem amount_effect_fold6 (writes : Writes6) (exec : Exec6)
 212     (token key : solana_pubkey.Pubkey)
 213     (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
 214     (e : Execution21) (valid : Raw6 writes exec e)
 215     (domain : AmountDomain6 token key e) (ancestors : List solana_pubkey.Pubkey) :
 216     AmountFold6 writes token key ancestors e
 217       (vaultAmount1 (e.pre key)) (vaultAmount1 (e.post key)) := by
 218   induction e generalizing ancestors with
 219   | atom b a => exact ⟨b,a,valid,rfl,rfl⟩
 220   | seq a b ia ib =>
 221     refine ⟨vaultAmount1 (a.post key),ia valid.1 domain.1 ancestors,?_⟩
 222     have result := ib valid.2.1 domain.2 ancestors
 223     rw [valid.2.2] at *
 224     exact result
 225   | call ix infos signers b a success body ih =>
 226     cases success with
 227     | false => exact rfl
 228     | true =>
 229       by_cases program : ix.program_id = token
 230       · obtain ⟨op,decoded,effect⟩ := spl (ix,ancestors) b a key program
 231           (domain.1 program) valid.1
 232         simp only [AmountFold6, ite_true, program, Execution21.pre, Execution21.post]
 233         exact ⟨op,b key,a key,decoded,effect,rfl,rfl⟩
 234       · have result := ih valid.2.1 domain.2 (ancestors ++ [ix.program_id])
 235         rw [valid.2.2.1,valid.2.2.2] at result
 236         simpa only [AmountFold6, ite_true, if_neg program, Execution21.pre, Execution21.post] using result
 237 
 238 /-- Round-4 observations, indexed by transaction and then root occurrence.
 239 The record carries no balance assertion and does not alter Root13.events. -/
 240 def observations6 (key : solana_pubkey.Pubkey)
 241     (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13) : Observations1 :=
 242   ts.map (fun t => t.2.map (fun r => receipts6 key r.1))
 243 
 244 theorem observations_shape6 (key : solana_pubkey.Pubkey)
 245     (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13) :
 246     (observations6 key ts).length = ts.length ∧
 247     ∀ t ∈ ts, (t.2.map (fun r => receipts6 key r.1)).length = t.2.length := by
 248   constructor
 249   · simp only [observations6, List.length_map]
 250   · intro t _; simp only [List.length_map]
 251 
 252 /-- Positional transaction bridge to the exact lists accepted by Statement4.
 253 The complete-tree row is required for EACH actual root; the endpoint-only
 254 CommittedTrace13 package is reused, never claimed to imply completeness. -/
 255 theorem transaction_receipts6 (writes : Writes6) (exec : Exec6)
 256     (pool system token mint pda key : solana_pubkey.Pubkey)
 257     (initial : account_write.AccountCopyV1)
 258     (t : AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
 259     (source : AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13
 260       pool system token mint pda key initial t)
 261     (validators : List Execution21)
 262     (complete : List.Forall₂
 263       (AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec) validators t.1.instructions) :
 264     t.2.map (fun r => receipts6 key r.1) = validators.map (receipts6 key) := by
 265   have helper : ∀ xs ys, List.Forall₂
 266       (AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec) xs ys → ys = xs := by
 267     intro xs ys h
 268     induction h with
 269     | nil => rfl
 270     | cons h _ ih => exact congrArg₂ List.cons h.1 ih
 271   have equal := helper _ _ complete
 272   rw [← equal,source.2.1,List.map_map]
 273   rfl
 274 
 275 /-- Combined root G2 projection. The adopted raw trace and SPL contracts are
 276 explicit; AmountDomain6 repeats exactly the existing G1 input domain. -/
 277 theorem g2_6 (writes : Writes6) (exec : Exec6)
 278     (validator observed : Execution21)
 279     (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator observed)
 280     (pool token key : solana_pubkey.Pubkey)
 281     (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
 282     (domain : AmountDomain6 token key observed) :
 283     receipts6 key observed = receipts6 key validator ∧
 284     (∀ r flag, (r,flag) ∈ flagged6 pool key observed → (flag = true ↔ pool ∈ r.2)) ∧
 285     AmountFold6 writes token key [] observed
 286       (vaultAmount1 (observed.pre key)) (vaultAmount1 (observed.post key)) := by
 287   exact ⟨congrArg (receipts6 key) complete.1,
 288     fun r flag mem => pool_ancestry6 pool key observed r flag mem,
 289     amount_effect_fold6 writes exec token key spl observed (complete.1.symm ▸ complete.2) domain []⟩
 290 
 291 /-- Inhabited without any source-success, amount or custody hypothesis. -/
 292 theorem satisfier6 (state : PhysicalAccountState) (exec : Exec6) :
 293     AspisContracts.RUNTIME_CUSTODY21.traceComplete6 Eq exec (.atom state state) (.atom state state) :=
 294   ⟨rfl,rfl⟩
 295 
 296 /-- The round-5 endpoint-indistinguishable bodies are distinguished by the
 297 complete-tree contract. This does not assert either synthetic tree is actual. -/
 298 theorem two_children_violator6 (writes : Writes6) (exec : Exec6)
 299     (ix first second : solana_instruction.Instruction)
 300     (infos : Slice solana_account_info.AccountInfo)
 301     (b mid a : PhysicalAccountState) :
 302     ¬ AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec
 303       (.call ix infos [] b a true (.atom b a))
 304       (.call ix infos [] b a true (ReceiptGap5.twoChildren first second infos b mid a)) := by
 305   intro h
 306   have impossible := Execution21.call.inj h.1
 307   cases impossible.2.2.2.2.2.2
 308 
 309 set_option pp.fullNames true
 310 set_option pp.piBinderNames true
 311 #check @complete_ordered6
 312 #check @pool_ancestry6
 313 #check @failed_subtree6
 314 #check @occurrence_exec6
 315 #check @occurrence_amountEffect6
 316 #check @endpoint_fold6
 317 #check @endpoint_amount_fold6
 318 #check @amount_effect_fold6
 319 #check @observations_shape6
 320 #check @transaction_receipts6
 321 #check @g2_6
 322 #check @satisfier6
 323 #check @two_children_violator6
 324 #print axioms complete_ordered6
 325 #print axioms pool_ancestry6
 326 #print axioms failed_subtree6
 327 #print axioms occurrence_exec6
 328 #print axioms occurrence_amountEffect6
 329 #print axioms endpoint_fold6
 330 #print axioms endpoint_amount_fold6
 331 #print axioms amount_effect_fold6
 332 #print axioms observations_shape6
 333 #print axioms transaction_receipts6
 334 #print axioms g2_6
 335 #print axioms satisfier6
 336 #print axioms two_children_violator6
 337 end AspisRefine.Pool.VaultCons.Trace6
 338 end

docs/research/future-version/lean/refine/contracts/RUNTIME_CUSTODY21_traceComplete6.lean SHA256 dad576962861bc4092a191ed7363143807407d54235e65423d023a2cde555ad9

   1 import AspisVaultTraceComplete6
   2 /-! Keyed facade. Definition and verbatim adopted paragraph are in
   3 AspisVaultTraceComplete6, avoiding X21 read-only contracts-directory shadowing.
   4 No new trust. EntryOwner and RuntimeAtomic6 remain named and pending. -/
   5 #print AspisContracts.RUNTIME_CUSTODY21.traceComplete6
   6 #print axioms AspisContracts.RUNTIME_CUSTODY21.traceComplete6
   7 
   8 /-! RUNTIME-CUSTODY21, adopted complete-trace paragraph, verbatim:
   9 
  10 The ordered instruction/CPI/write trace is complete and faithful to validator
  11 execution, including every writable-account effect and success/failure result.
  12 Nested failed calls roll back to their entry states. Top-level instruction
  13 failure aborts instruction effects. Full transaction endpoints also contain
  14 fee effects and, for validated durable-nonce transactions, the retained nonce
  15 advance. These runtime preprocessing and rollback effects must instantiate
  16 `atom before entry` and `rollback before entry tentative rolledBack` in the
  17 new relation; no claim that failed physical post-state equals original pre-state
  18 is made.
  19 
  20 -/

FINAL TRACE STDOUT
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
0c9b1f1af586e1ed1219fc28889968d093b50d5d07ef39e54bc2d96fccc5dc6e  /home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultTraceComplete6.lean
/home/dombarker/project-offloads/future-version-20261111/p0/vcons/AspisVaultTraceComplete6.lean:236:43: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
AspisRefine.Pool.VaultCons.Trace6.complete_ordered6 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (validator observed : AspisRefine.Payment.Execution21)
  (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator observed)
  (key : solana_pubkey.Pubkey),
  AspisRefine.Pool.VaultCons.Trace6.vaultOccurrences6 key observed =
      List.filter (fun o => Decidable.decide (AspisRefine.Pool.VaultCons.Trace6.touches6 key o))
        (AspisRefine.Pool.VaultCons.Trace6.occurrences6 [] [] validator) ∧
    AspisRefine.Pool.VaultCons.Trace6.receipts6 key observed =
      List.map AspisRefine.Pool.VaultCons.Trace6.Occurrence6.receipt
        (AspisRefine.Pool.VaultCons.Trace6.vaultOccurrences6 key validator)
AspisRefine.Pool.VaultCons.Trace6.pool_ancestry6 : ∀ (pool key : solana_pubkey.Pubkey)
  (e : AspisRefine.Payment.Execution21) (r : AspisRefine.Pool.VaultCons.Receipt1) (flag : Bool)
  (member : (r, flag) ∈ AspisRefine.Pool.VaultCons.Trace6.flagged6 pool key e), flag = Bool.true ↔ pool ∈ r.2
AspisRefine.Pool.VaultCons.Trace6.failed_subtree6 : ∀ (path : List ℕ) (ancestors : List solana_pubkey.Pubkey)
  (ix : AspisX2.solana_instruction.Instruction) (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers : List solana_pubkey.Pubkey) (b a : AspisX2.PhysicalAccountState) (body : AspisRefine.Payment.Execution21),
  AspisRefine.Pool.VaultCons.Trace6.occurrences6 path ancestors
      (AspisRefine.Payment.Execution21.call ix infos signers b a Bool.false body) =
    []
AspisRefine.Pool.VaultCons.Trace6.occurrence_exec6 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (e : AspisRefine.Payment.Execution21)
  (valid : AspisRefine.Pool.VaultCons.Trace6.Raw6 writes exec e) (path : List ℕ) (ancestors : List solana_pubkey.Pubkey)
  (o : AspisRefine.Pool.VaultCons.Trace6.Occurrence6)
  (member : o ∈ AspisRefine.Pool.VaultCons.Trace6.occurrences6 path ancestors e),
  exec o.receipt.1 o.before = Option.some o.after
AspisRefine.Pool.VaultCons.Trace6.occurrence_amountEffect6 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (validator observed : AspisRefine.Payment.Execution21)
  (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator observed)
  (token key : solana_pubkey.Pubkey) (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
  (o : AspisRefine.Pool.VaultCons.Trace6.Occurrence6)
  (member : o ∈ AspisRefine.Pool.VaultCons.Trace6.vaultOccurrences6 key observed)
  (program : o.receipt.1.program_id = token) (domain : AspisRefine.Pool.VaultCons.NonNative3 token (o.before key)),
  ∃ op,
    AspisRefine.Pool.VaultCons.instructionOp3 o.receipt = Option.some op ∧
      AspisRefine.Pool.VaultCons.RawEffect3 op key (o.before key) (o.after key)
AspisRefine.Pool.VaultCons.Trace6.endpoint_fold6 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (e : AspisRefine.Payment.Execution21)
  (valid : AspisRefine.Pool.VaultCons.Trace6.Raw6 writes exec e),
  AspisRefine.Pool.VaultCons.Trace6.EffectFold6 writes e e.pre e.post
AspisRefine.Pool.VaultCons.Trace6.endpoint_amount_fold6 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (validator observed : AspisRefine.Payment.Execution21)
  (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator observed)
  (key : solana_pubkey.Pubkey),
  ∃ endpoint,
    AspisRefine.Pool.VaultCons.Trace6.EffectFold6 writes observed observed.pre endpoint ∧
      endpoint = observed.post ∧
        AspisRefine.Pool.VaultCons.vaultAmount1 (endpoint key) =
          AspisRefine.Pool.VaultCons.vaultAmount1 (observed.post key)
AspisRefine.Pool.VaultCons.Trace6.amount_effect_fold6 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (token key : solana_pubkey.Pubkey)
  (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token) (e : AspisRefine.Payment.Execution21)
  (valid : AspisRefine.Pool.VaultCons.Trace6.Raw6 writes exec e)
  (domain : AspisRefine.Pool.VaultCons.Trace6.AmountDomain6 token key e) (ancestors : List solana_pubkey.Pubkey),
  AspisRefine.Pool.VaultCons.Trace6.AmountFold6 writes token key ancestors e
    (AspisRefine.Pool.VaultCons.vaultAmount1 (e.pre key)) (AspisRefine.Pool.VaultCons.vaultAmount1 (e.post key))
AspisRefine.Pool.VaultCons.Trace6.observations_shape6 : ∀ (key : solana_pubkey.Pubkey)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13),
  List.length (AspisRefine.Pool.VaultCons.Trace6.observations6 key ts) = ts.length ∧
    ∀ t ∈ ts, (List.map (fun r => AspisRefine.Pool.VaultCons.Trace6.receipts6 key r.1) t.2).length = t.2.length
AspisRefine.Pool.VaultCons.Trace6.transaction_receipts6 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system token mint pda key : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (t : AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (source : AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13 pool system token mint pda key initial t)
  (validators : List AspisRefine.Payment.Execution21)
  (complete : List.Forall₂ (AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec) validators t.1.instructions),
  List.map (fun r => AspisRefine.Pool.VaultCons.Trace6.receipts6 key r.1) t.2 =
    List.map (AspisRefine.Pool.VaultCons.Trace6.receipts6 key) validators
AspisRefine.Pool.VaultCons.Trace6.g2_6 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (validator observed : AspisRefine.Payment.Execution21)
  (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator observed)
  (pool token key : solana_pubkey.Pubkey) (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
  (domain : AspisRefine.Pool.VaultCons.Trace6.AmountDomain6 token key observed),
  AspisRefine.Pool.VaultCons.Trace6.receipts6 key observed = AspisRefine.Pool.VaultCons.Trace6.receipts6 key validator ∧
    (∀ (r : AspisRefine.Pool.VaultCons.Receipt1) (flag : Bool),
        (r, flag) ∈ AspisRefine.Pool.VaultCons.Trace6.flagged6 pool key observed → (flag = Bool.true ↔ pool ∈ r.2)) ∧
      AspisRefine.Pool.VaultCons.Trace6.AmountFold6 writes token key [] observed
        (AspisRefine.Pool.VaultCons.vaultAmount1 (observed.pre key))
        (AspisRefine.Pool.VaultCons.vaultAmount1 (observed.post key))
AspisRefine.Pool.VaultCons.Trace6.satisfier6 : ∀ (state : AspisX2.PhysicalAccountState)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6),
  AspisContracts.RUNTIME_CUSTODY21.traceComplete6 Eq exec (AspisRefine.Payment.Execution21.atom state state)
    (AspisRefine.Payment.Execution21.atom state state)
AspisRefine.Pool.VaultCons.Trace6.two_children_violator6 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (ix first second : AspisX2.solana_instruction.Instruction)
  (infos : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (b mid a : AspisX2.PhysicalAccountState),
  ¬AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec
      (AspisRefine.Payment.Execution21.call ix infos [] b a Bool.true (AspisRefine.Payment.Execution21.atom b a))
      (AspisRefine.Payment.Execution21.call ix infos [] b a Bool.true
        (AspisRefine.Pool.VaultCons.ReceiptGap5.twoChildren first second infos b mid a))
'AspisRefine.Pool.VaultCons.Trace6.complete_ordered6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Trace6.pool_ancestry6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Trace6.failed_subtree6' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Trace6.occurrence_exec6' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Trace6.occurrence_amountEffect6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Trace6.endpoint_fold6' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Trace6.endpoint_amount_fold6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Trace6.amount_effect_fold6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Trace6.observations_shape6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Trace6.transaction_receipts6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.Pool.VaultCons.Trace6.g2_6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Trace6.satisfier6' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Pool.VaultCons.Trace6.two_children_violator6' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]

FINAL CONTRACT STDOUT
/home/dombarker/project-offloads/future-version-20261111/state-rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/rekey/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vault/objs-x21:/home/dombarker/project-offloads/future-version-20261111/p0/vcons/objs-x21:/home/dombarker/project-offloads/future-version-20261111/x21env/joint/out:/home/dombarker/project-offloads/future-version-20261111/x20/aeneas-objs:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
dad576962861bc4092a191ed7363143807407d54235e65423d023a2cde555ad9  /home/dombarker/project-offloads/future-version-20261111/p0/vcons/contracts/RUNTIME_CUSTODY21_traceComplete6.lean
def AspisContracts.RUNTIME_CUSTODY21.traceComplete6 : AspisRefine.Pool.VaultCons.Trace6.Writes6 →
  AspisRefine.Pool.VaultCons.Trace6.Exec6 → AspisRefine.Payment.Execution21 → AspisRefine.Payment.Execution21 → Prop :=
fun writes exec validator observed =>
  observed = validator ∧ AspisRefine.Pool.VaultCons.Trace6.Raw6 writes exec validator
'AspisContracts.RUNTIME_CUSTODY21.traceComplete6' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
