import StopPositions

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
set_option maxRecDepth 4096

/-- Oracle relabelling matching `Pin3Wire.mapTrace (Refine.history H ks)`. -/
def pin3H (H : Bytes → Block) : Bytes → Block := H ∘ Pin3Wire.swapHeader

/-- Key-list relabelling matching `Pin3Wire.mapTrace (Refine.history H ks)`. -/
def pin3Ks (ks : List Bytes) : List Bytes := ks.map Pin3Wire.swapHeader

theorem pin3Ks_length (ks : List Bytes) : (pin3Ks ks).length = ks.length :=
  List.length_map _

theorem pin3H_of_len_ne {H : Bytes → Block} {k : Bytes}
    (h1 : k.length ≠ 2142) (h2 : k.length ≠ 2139) :
    pin3H H k = H k := by
  simp [pin3H, Pin3Wire.swapHeader_of_len_ne h1 h2]

theorem mapTrace_history (H : Bytes → Block) (ks : List Bytes) :
    Pin3Wire.mapTrace (Refine.history H ks) = Refine.history (pin3H H) (pin3Ks ks) := by
  unfold Pin3Wire.mapTrace Refine.history pin3H pin3Ks
  rw [← List.map_reverse (f := Pin3Wire.swapHeader), List.map_map, List.map_map]
  apply List.map_congr_left
  intro k _
  simp [event, Pin3Wire.swapHeader_involutive]

theorem requestAt_pin3Ks {ks : List Bytes} {n : ℕ} {k : Bytes}
    (hr : RequestAt ks n k) (h1 : k.length ≠ 2142) (h2 : k.length ≠ 2139) :
    RequestAt (pin3Ks ks) n k := by
  obtain ⟨pre, post, rfl, rfl⟩ := hr
  refine ⟨pin3Ks pre, pin3Ks post, ?_, List.length_map _⟩
  simp [pin3Ks, Pin3Wire.swapHeader_of_len_ne h1 h2]

theorem retryTest_mapTrace {t : Trace} {d : Digest} {out : Fin 3 → Fin 16}
    (h : RetryTest t d out) : RetryTest (Pin3Wire.mapTrace t) d out := by
  intro i j hle
  obtain ⟨u, hu, hiff⟩ := h i j hle
  refine ⟨u, ?_, hiff⟩
  unfold retryWord at hu ⊢
  have hlen : (octets d ++ [1, i.val.toUInt8, j.val.toUInt8]).length = 35 := by
    simp [octets]
  rw [Pin3Wire.mapTrace_lookup_fixed t (Pin3Wire.swapHeader_of_len_ne (by omega) (by omega))]
  exact hu

theorem truncated_mapTrace (t : Trace) (d : Digest) (last : Fin 8) :
    truncated (Pin3Wire.mapTrace t) d last = truncated t d last := by
  have hst : ∀ (n : ℕ), scanState (Pin3Wire.mapTrace t) d n = scanState t d n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      unfold scanState
      rw [ih]
      unfold advance
      have hlen : (octets (scanState t d k) ++ [2]).length = 33 := by simp [octets]
      rw [Pin3Wire.mapTrace_lookup_fixed t (Pin3Wire.swapHeader_of_len_ne (by omega) (by omega))]
  funext j
  unfold truncated
  split_ifs
  · unfold scanWord
    rw [hst j.val]
    have hlen : (octets (scanState t d j.val) ++ [1]).length = 33 := by simp [octets]
    exact Pin3Wire.mapTrace_lookup_fixed t (Pin3Wire.swapHeader_of_len_ne (by omega) (by omega))
  · rfl

theorem scanTest_mapTrace {t : Trace} {d : Digest} {last : Fin 8} {q : Keys}
    (h : ScanTest t d last q) : ScanTest (Pin3Wire.mapTrace t) d last q := by
  obtain ⟨set, hs, hsame⟩ := h
  refine ⟨set, ?_, hsame⟩
  rw [truncated_mapTrace]
  exact hs

theorem merge_mapTrace {t : Trace} {u : Locations} {data : Fin 21 → Bytes}
    {root : Digest} {a : Layers} (h : Merge t u data root a) :
    Merge (Pin3Wire.mapTrace t) u data root a := by
  refine ⟨h.range, fun j => ?_, fun n hn i hi => ?_, h.top⟩
  · obtain ⟨hl, hmem⟩ := h.leaves j
    have hfix : Pin3Wire.swapHeader (data j) = data j := by
      rcases hl with ⟨h1, _⟩ | ⟨h2, _⟩ <;>
        exact Pin3Wire.swapHeader_of_len_ne (by omega) (by omega)
    refine ⟨hl, ?_⟩
    rw [← hfix]
    exact List.mem_map.mpr ⟨(data j, a 0 (u j)), hmem, rfl⟩
  · have hmem := h.parents n hn i hi
    have hlen : (branch (a n (2 * i)) (a n (2 * i + 1))).length = 66 := by
      simp [branch, octets]
    have hfix : Pin3Wire.swapHeader (branch (a n (2 * i)) (a n (2 * i + 1))) =
        branch (a n (2 * i)) (a n (2 * i + 1)) :=
      Pin3Wire.swapHeader_of_len_ne (by omega) (by omega)
    rw [← hfix]
    exact List.mem_map.mpr ⟨(branch (a n (2 * i)) (a n (2 * i + 1)), a (n + 1) i), hmem, rfl⟩

def RecordOf (H : Bytes → Block) (ks : List Bytes) (x claims data : Bytes) (q : Keys)
    (l : List (Fin (pin3Ks ks).reverse.length))
    (log : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l) :=
  ∃ s z, l.length ≤ 91 ∧
    parseProof (Refine.history (pin3H H) (pin3Ks ks)) (script log) (Pin3Wire.swapMagic x) claims s data = some z ∧
    StopsValid basisF (Refine.history (pin3H H) (pin3Ks ks)) (script log) s ∧
    ScanTest (Refine.history (pin3H H) (pin3Ks ks))
      (absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log) 34) s.scan q

theorem absorbed_mapTrace {Q : ℕ} (t : Trace) (k : Script Q) (r : ℕ) :
    absorbed (Pin3Wire.mapTrace t) k r = absorbed t k r := by
  unfold absorbed
  exact Pin3Wire.mapTrace_output t (k (stageOf r).1 (stageOf r).2).pos

theorem stopsValid_mapTrace {Q : ℕ} {t : Trace} {k : Script Q} {s : Stops}
    (h : StopsValid basisF t k s) : StopsValid basisF (Pin3Wire.mapTrace t) k s := by
  refine ⟨fun i j hle => ?_, ?_⟩
  · have h1 := h.1 i j hle
    rw [absorbed_mapTrace]
    obtain ⟨u, hu, hiff⟩ := h1
    refine ⟨u, ?_, hiff⟩
    unfold retryWord at hu ⊢
    have hlen : (octets (absorbed t k 27) ++ [1, i.val.toUInt8, j.val.toUInt8]).length = 35 := by
      simp [octets]
    rw [Pin3Wire.mapTrace_lookup_fixed t (Pin3Wire.swapHeader_of_len_ne (by omega) (by omega))]
    exact hu
  · obtain ⟨set, hset⟩ := h.2
    refine ⟨set, ?_⟩
    rw [absorbed_mapTrace, truncated_mapTrace]
    exact hset

theorem input_eq_of_mapTrace {Q : ℕ} {t : Trace} {a b : Fin Q}
    (h : input (Pin3Wire.mapTrace t) a = input (Pin3Wire.mapTrace t) b) :
    input t a = input t b := by
  rw [Pin3Wire.mapTrace_input, Pin3Wire.mapTrace_input] at h
  exact Pin3Wire.swapHeader_injective h

def castScript {m n : ℕ} (h : m = n) (j : Script m) : Script n := h ▸ j

theorem castScript_parseProof {m n : ℕ} (h : m = n) (t : Trace) (j : Script m)
    (x claims : Bytes) (s : Stops) (pubBytes : Bytes) :
    parseProof t (castScript h j) x claims s pubBytes = parseProof t j x claims s pubBytes := by
  cases h; rfl

theorem castScript_input {m n : ℕ} (h : m = n) (t : Trace) (j : Script m) (st : Test) (idx : ℕ) :
    input t (castScript h j st idx).pos = input t (j st idx).pos := by
  cases h; rfl

theorem castScript_output {m n : ℕ} (h : m = n) (t : Trace) (j : Script m) (st : Test) (idx : ℕ) :
    output t (castScript h j st idx).pos = output t (j st idx).pos := by
  cases h; rfl

theorem castScript_absorbed {m n : ℕ} (h : m = n) (t : Trace) (j : Script m) (r : ℕ) :
    absorbed t (castScript h j) r = absorbed t j r := by
  cases h; rfl

theorem castScript_stopsValid {m n : ℕ} (h : m = n) (t : Trace) (j : Script m) (s : Stops) :
    StopsValid basisF t (castScript h j) s ↔ StopsValid basisF t j s := by
  cases h; rfl

theorem castScript_step {m n : ℕ} (h : m = n) (t : Trace) (j : Script m)
    (x claims : Bytes) (s : Stops) (st : Digest) (r : ℕ) :
    Sequential.step t (castScript h j) x claims s st r = Sequential.step t j x claims s st r := by
  cases h; rfl

theorem source_rows {H : Bytes → Block} {x claims : Bytes} {p : PreparedF5W24}
    {ks pre mid post : List Bytes} {z : Digest} (valid : wireChecks x)
    (order : ks = pre ++ mid ++ post) (prepared : PreparedAt H x p pre)
    (nm : mid.length = 21)
    (finish : ∀ (stops : Stops) (j : Script ks.reverse.length),
      (j .finalBatch 0).pos.val = pre.length →
      (∀ i < 6, (j .finalRounds i).pos.val = pre.length + 3 + 3*i) →
      (List.range' 49 7).foldlM (Sequential.step (history H ks) j x claims stops)
        (value p.state) = some z)
    (pubBytes : Bytes) (len : pubBytes.length = 2037)
    (first : ks.head? = some (Pin3Wire.pin3Header ++ pubBytes ++ slice x 16 32)) :
    ∃ l log, RecordOf H ks x claims pubBytes p.queries l log := by
  obtain ⟨init,tagged,last,rest,s,eq,nt,chain,seg,np,ev⟩ := prepared
  change pre.length = preparedSize s at np
  have size : preparedSize s + 21 ≤ ks.length := by
    rw [order,List.length_append,List.length_append,nm,np]; omega
  obtain ⟨j,pos,_⟩ := make_positions s ks.reverse.length (by simpa using size)
    (fun _ _ => (0,0,[]))
  have save := pos
  obtain ⟨start,early,slots,f,r⟩ := pos
  have head : ks.head? = some init := by rw [order,eq]; rfl
  have rows₁ := chain.steps claims s ks [init] (rest ++ mid ++ post)
    (by simp [order,eq]) j (fun i _ hi => early i hi)
  have rows₂ := seg claims ks (init :: tagged) (mid ++ post) (by simp [order,eq]) j
    (by rw [List.length_cons,nt]; exact slots)
  rw [← np] at f r
  have parsed := parse_rows H x claims ks s j init last p.state z valid head start rows₁ rows₂
    (finish s j f r) pubBytes len (Option.some.inj (head.symm.trans first))
  rw [Pin3Wire.pin3ParseProof_eq_parseProof, mapTrace_history] at parsed
  have hlenEq : ks.reverse.length = (pin3Ks ks).reverse.length := by simp [pin3Ks]
  let j' : Script (pin3Ks ks).reverse.length := castScript hlenEq j
  have parsed' : parseProof (Refine.history (pin3H H) (pin3Ks ks)) j'
      (Pin3Wire.swapMagic x) claims s pubBytes = some z := by
    rw [castScript_parseProof]; exact parsed
  obtain ⟨l,k,short,same,ok⟩ := recorded_parse (e := basisF) parsed'
  let sk : Script (pin3Ks ks).reverse.length := script k
  let k0 : Script ks.reverse.length := castScript hlenEq.symm sk
  have same0 : ∀ p ∈ (.copy,0)::rows.map stageOf,
      input (Refine.history H ks) (k0 p.1 p.2).pos =
      input (Refine.history H ks) (j p.1 p.2).pos := by
    intro q hq
    have hq' : input (Refine.history (pin3H H) (pin3Ks ks)) (sk q.1 q.2).pos =
        input (Refine.history (pin3H H) (pin3Ks ks)) (j' q.1 q.2).pos := same q hq
    rw [← mapTrace_history, ← castScript_input hlenEq.symm _ sk,
        castScript_input hlenEq _ j] at hq'
    exact input_eq_of_mapTrace hq'
  obtain ⟨hsv0, hsc0⟩ := stops_at ev (order.trans (List.append_assoc ..)) save same0
  have hsv : StopsValid basisF (Refine.history (pin3H H) (pin3Ks ks)) sk s := by
    rw [← mapTrace_history, ← castScript_stopsValid hlenEq.symm]
    exact stopsValid_mapTrace hsv0
  have hsc : ScanTest (Refine.history (pin3H H) (pin3Ks ks))
      (absorbed (Refine.history (pin3H H) (pin3Ks ks)) sk 34) s.scan p.queries := by
    rw [← mapTrace_history, ← castScript_absorbed hlenEq.symm, absorbed_mapTrace]
    exact scanTest_mapTrace hsc0
  exact ⟨l, k, s, z, short, ok, hsv, hsc⟩

#print axioms source_rows
end
end V2.Refine.OnlineProof
