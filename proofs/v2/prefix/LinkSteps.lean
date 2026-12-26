import Interleaved

noncomputable section
namespace V2.Campaign.Links
open Aeneas Aeneas.Std AspisV2 V2.Refine V2.Refine.OnlineProof V2.Refine.Fwd8
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Redirect
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
local notation "B" => V2.Refine.Block
variable {H : Bytes → B} {z : Exchange.Trace} {pub : Bytes} {a b c : B} {ks ls : List Bytes}


def Known (z : Exchange.Trace) (pub : Bytes) (a : B) :=
  ∃ k, Linked z pub k ∧ (k,value a) ∈ z

def All (z : Exchange.Trace) (pub : Bytes) (ks : List Bytes) :=
  ∀ x ∈ ks, Linked z pub x

def Flow (H : Bytes → B) (a b : B) (ks : List Bytes) :=
  ∀ ⦃z pub⦄, Known z pub a → TraceContains z (value ∘ H) ks →
    All z pub ks ∧ Known z pub b

theorem append {d : Bytes → Digest} (h : TraceContains z d (ks ++ ls)) :
    TraceContains z d ks ∧ TraceContains z d ls :=
  ⟨fun x hx => h x (List.mem_append_left _ hx),fun x hx => h x (List.mem_append_right _ hx)⟩

theorem join (h : All z pub ks) (g : All z pub ls) : All z pub (ks ++ ls) :=
  fun x hx => (List.mem_append.mp hx).elim (h x) (g x)

theorem Flow.thenDo (h : Flow H a b ks) (g : Flow H b c ls) : Flow H a c (ks ++ ls) := by
  intro z pub seen t
  obtain ⟨l,r⟩ := append t
  obtain ⟨u,v⟩ := h seen l
  obtain ⟨w,x⟩ := g v r
  exact ⟨join u w,x⟩

theorem single {x : Bytes}
    (link : ∀ {z pub}, Known z pub a → Linked z pub x) : Flow H a (H x) [x] := by
  intro z pub prev t
  have hx := link prev
  exact ⟨by simpa [All] using hx,x,hx,t _ List.mem_cons_self⟩

theorem successor (h : Known z pub a) (f : Bytes)
    (ne : 32 + f.length ≠ 66)
    (short : 32 + f.length ≠ Pin3Wire.pin3Header.length + 2037 + 32)
    (short2 : 32 + f.length ≠ header.length + 2037 + 32) :
    Linked z pub (octets (value a) ++ f) := by
  obtain ⟨x,prev,read⟩ := h
  refine .child prev read
    (by simpa only [List.length_append, octets, List.length_ofFn] using short)
    (by simpa only [List.length_append, octets, List.length_ofFn] using short2) ?_
  have size : (octets (value a) ++ f).length ≠ 66 := by
    simpa only [List.length_append,octets,List.length_ofFn] using ne
  rw [ite_eq_right size,digest_head]

theorem small (h : Known z pub a) (f : Bytes) (hf : f.length ≤ 4) :
    Linked z pub (octets (value a) ++ f) :=
  successor h f (by omega)
    (by rw [Pin3Wire.pin3Header_length]; omega)
    (by rw [Pin3Wire.header_length]; omega)

theorem framedFlow {x claims f : Bytes} {i : ℕ} (hi : i ≤ 55)
    (hf : frameBytes x claims i = some f) :
    Flow H a (H (octets (value a) ++ f)) [octets (value a) ++ f] := by
  have len := V2.SimSound.framed_len_props (frame_shape hi hf (value a)).1
  simp only [List.length_append,octets,List.length_ofFn] at len
  have hne2142 : 32 + f.length ≠ Pin3Wire.pin3Header.length + 2037 + 32 := by
    rw [Pin3Wire.pin3Header_length]
    unfold frameBytes at hf
    cases hsp : shape i with
    | none => rw [hsp] at hf; cases hf
    | some p =>
      rcases p with ⟨tag, n⟩
      simp only [hsp, Option.bind_eq_bind, Option.bind_some] at hf
      by_cases hc : (i ≤ 27 → slice x (recordOffset i) 5 = tag ++ le32 n) ∧
          (Sequential.pieces x claims i n).length = n ∧
          (i ≠ 4 → if i = 33 then wordsOK ((Sequential.pieces x claims i n).drop 32) 240
                   else wordsOK (Sequential.pieces x claims i n) n)
      · rw [ite_eq_left hc, Option.some.injEq] at hf
        subst hf
        have hfl : (([0, (160 + i).toUInt8] ++ (tag ++ le32 n) ++ Sequential.pieces x claims i n).length) =
            2 + tag.length + 4 + n := by
          simp only [List.length_append, List.length_cons, List.length_nil, le32, hc.2.1]; omega
        rw [hfl]
        interval_cases i <;> simp [shape] at hsp <;> rcases hsp with ⟨rfl, rfl⟩ <;> decide
      · rw [ite_eq_right hc] at hf; cases hf
  exact single fun h => successor h _ len.2.1 hne2142 len.2.2.2.2.1

theorem advance {x : Bytes} (h : Flow H a (H x) [x])
    (extra : ∀ {z pub}, Known z pub (H x) → All z pub ks) :
    Flow H a (H (suffix (H x) 2)) ([x] ++ (ks ++ [suffix (H x) 2])) := by
  apply h.thenDo
  intro z pub prev log
  obtain ⟨_,last⟩ := append log
  have ha : Flow H (H x) (H (suffix (H x) 2)) [suffix (H x) 2] :=
    single fun h => small h [2] (by decide)
  obtain ⟨all,seen⟩ := ha prev last
  exact ⟨join (extra prev) all,seen⟩

theorem ordinary {x : Bytes} (h : Flow H a (H x) [x]) :
    Flow H a (H (suffix (H x) 2)) [x,suffix (H x) 1,suffix (H x) 2] := by
  apply advance (ks := [suffix (H x) 1]) h
  intro z pub prev
  simpa only [suffix,All,List.mem_singleton,forall_eq] using small prev [1] (by decide)

theorem taggedRows {x : Bytes} {i n : ℕ} (h : TaggedChain H x i n a b ks) :
    Flow H a b ks := by
  induction h with
  | empty => exact fun _ _ h _ => ⟨by simp [All],h⟩
  | more i lt valid can _ ih =>
    exact (ordinary (framedFlow (a := _) (H := H) (by exact lt.le.trans (by decide))
      (tagged_frame x [] i lt.le valid can))).thenDo ih

theorem blocks (H : Bytes → B) (n : ℕ) (a : B) :
    Flow H a (afterBlocks H n a) (queryCalls H n a) := by
  induction n generalizing a with
  | zero => exact fun _ _ h _ => ⟨by simp [All,queryCalls],h⟩
  | succ n ih =>
    have h : Flow H a (H (suffix a 2)) [suffix a 1,suffix a 2] := by
      intro z pub seen t
      have l : Linked z pub (suffix a 1) := small seen [1] (by decide)
      have r : Linked z pub (suffix a 2) := small seen [2] (by decide)
      exact ⟨by simp [All,l,r],_,r,t _ (by simp)⟩
    rw [afterBlocks, queryCalls]
    exact h.thenDo (ih _)

theorem seed (H : Bytes → B) (a : B) : Flow H a (H (seedKey a)) [seedKey a] := by
  apply single
  rintro z pub ⟨x,prev,read⟩
  have len : (seedKey a).length = 66 := by
    simp [seedKey,V2.SimSound.reseed_length,octets]
  refine .child prev read (by rw [Pin3Wire.pin3Header_length]; omega) (by rw [Pin3Wire.header_length]; omega) ?_
  rw [ite_eq_left len]
  simpa only [seedKey,List.append_nil, V2.SimSound.reseed_length] using
    V2.ZK.Hybrid.Lazy.Forest.recover Exchange.reseed [] (value a)

#print axioms taggedRows
#print axioms blocks
#print axioms seed

theorem outside {x : Bytes} {data : Slice U8} (u v w : U8)
    (fr : frameBytes x [] 27 = some ([0,187] ++ bytes data.val)) :
    let k := row27 a data
    let d := H k
    Flow H a (H (stateKey d u v w)) (k :: (retries d u v w ++ [stateKey d u v w])) := by
  intro k d
  have first : Flow H a d [k] := by
    unfold d k row27
    rw [List.append_assoc]
    exact framedFlow (by decide) fr
  apply first.thenDo (ls := retries d u v w ++ [stateKey d u v w])
  intro z pub h t
  have aux (i : U8) (n : ℕ) : All z pub (attempts d i n) := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact small h [1,byte i,j.toUInt8] (by simp)
  have last : Linked z pub (stateKey d u v w) :=
    small h [2,byte u,byte v,byte w] (by simp)
  exact ⟨join (join (join (aux _ _) (aux _ _)) (aux _ _)) (by simp [All,last]),
    _,last,t _ (List.mem_append_right _ List.mem_cons_self)⟩

theorem affine (h : Known z pub a) : All z pub (affineCalls a) := by
  intro k hk
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl
  · exact small h [1,(j+1).toUInt8,0] (by simp)
  · exact small h [1,(j+1).toUInt8,1] (by simp)

theorem double (h : Known z pub a) : All z pub (doubleCalls a) := by
  intro k hk
  simp only [doubleCalls,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl
  · exact small h [1,0] (by simp)
  · exact small h [1,1] (by simp)

#print axioms outside
end V2.Campaign.Links
