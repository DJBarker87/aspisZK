import Scan9
import Events8
noncomputable section
namespace V2.Coupling.R3.Scan
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine4 f5w24_verify
open ZK3 ZK3.Honest ZK3.Hybrid.Lazy ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 320000
attribute [local irreducible] Online.body Online.next MultiRho3.logOf stops
  TranscriptF5.queries
local notation "e₀" => Cost2.v2EquivF_comp

variable (H : MultiRho3.Hash) (c : Request) (w : Coins) (l : Log) (i : Fin 8)
  (law : ∀ b, l b = (Online.next e₀ c w l b).map (fun k => (k,H k)))
  (hl : live e₀ w l i) (circle : circles e₀ (challenges (replies l i)).1.1 ≠ none)
local notation "x₀" => (replies l i)
local notation "O" => (Coupling.block ∘ H)
include law hl circle

private theorem reply (m : Fin 245) (lt : m.val < 221) (key : Bytes)
    (h : Online.transcript e₀ c w l i m = some key) : x₀ m = H key := by
  have ready := Wire.TrialHash.enabledAll e₀ x₀ circle m.val
  have need : needed e₀ w l i m.val :=
    ⟨hl,ready.1,ready.2,fun z => by omega,fun z => by omega⟩
  rw [replies,Online.answer,law,Online.next,ite_eq_left need,h]
  rfl

def position (n : ℕ) := Fin.ofNat 245 (204+2*n)

theorem step (k : Fin 8) (hk : k ≤ (stops e₀ x₀).scan) (a : ℕ) (ha : a = 1 ∨ a = 2) :
    x₀ (Fin.ofNat 245 (204+2*k.val+a)) =
      H (octets (x₀ (position k.val)) ++ [a.toUInt8]) := by
  let m := Fin.ofNat 245 (204+2*k.val+a)
  have mv : m.val = 204+2*k.val+a := Nat.mod_eq_of_lt (by omega)
  have par : parentAt (stops e₀ x₀) m.val = (position k.val).val := by
    rw [mv]
    rcases ha with rfl|rfl <;> fin_cases k <;> rfl
  have op : operation (stops e₀ x₀) m.val = .readAt [a.toUInt8] := by
    rw [mv]
    have eq : operation (stops e₀ x₀) (204+2*k.val+a) =
        (if k.val ≤ (stops e₀ x₀).scan.val then Op.readAt [a.toUInt8] else .skip) := by
      rcases ha with rfl|rfl <;> fin_cases k <;> rfl
    rw [eq,ite_eq_left (Fin.le_def.mp hk)]
  apply reply H c w l i law hl circle m (by omega)
  rw [Schedule8.packetAt,Schedule8.parentKey,dite_eq_right (show m.val ≠ 0 by omega),op]
  have idx : (⟨parentAt (stops e₀ x₀) m.val,(Forest.Derivation.Extended.Schedule.backwards (stops e₀ x₀) m.val (by omega)).trans m.isLt⟩ : Fin 245) =
      position k.val := Fin.ext par
  rw [idx]; rfl

omit law hl circle in
private theorem after (n : ℕ) (d : Block) : queryAfterBlocks O (n+1) d =
    O (octets (value (queryAfterBlocks O n d)) ++ [2]) := by
  induction n generalizing d with
  | zero => rw [queryAfterBlocks,queryAfterBlocks,queryAfterBlocks]
  | succ n ih => rw [queryAfterBlocks,ih]; rfl

variable (st : TranscriptF5 Unit) (data : Slice U8) (state : value st.state = replies l i 203)
  (msg : bytes data.val = Online.body c w l i 34 2560) (len : data.val.length = 2560)
local notation "d₀" => (O (transcriptAbsorbKey st.state 34#u8 data))

include state msg len in
private theorem base : x₀ (position 0) = value d₀ := by
    rw [Function.comp_apply,roundtrip]
    refine reply H c w l i law hl circle (position 0) (by decide) _ ?_
    rw [Schedule8.packetAt,show operation (stops e₀ x₀) (position 0).val = .absorb 34 from rfl,
      show Schedule8.parentKey l i (position 0) = x₀ 203 from rfl,Schedule8.packet,
      show shape 34 = some ([],2560) from rfl]
    simp only [Option.map_some,transcriptAbsorbKey,transcriptFrame,state,len,msg,
      List.append_assoc]
    rfl

#print axioms base
#print axioms after
include state msg len in
theorem cursor (n : ℕ) (h : n ≤ (stops e₀ x₀).scan.val+1) :
    x₀ (position n) = value (queryAfterBlocks O n d₀) := by
  have start := base H c w l i law hl circle st data state msg len
  induction n with
  | zero => rw [queryAfterBlocks,start]
  | succ n ih =>
    let j : Fin 8 := ⟨n,by omega⟩
    have s := step H c w l i law hl circle j (show n ≤ (stops e₀ x₀).scan.val by omega)
      2 (.inr rfl)
    rw [after,Function.comp_apply,roundtrip,← ih (by omega)]
    rw [position,show 204+2*(n+1) = 204+2*n+2 by omega]
    exact s

#print axioms cursor
include state msg len in
theorem used (k : Fin 8) (hk : k ≤ (stops e₀ x₀).scan) :
    x₀ (number (.inr (.inl k))) = fill O d₀ (number (.inr (.inl k))) := by
  have prev := cursor H c w l i law hl circle st data state msg len k.val (by omega)
  rw [atBlock,Function.comp_apply,roundtrip,← prev]
  have idx : number (.inr (.inl k)) = Fin.ofNat 245 (204+2*k.val+1) := by
    apply Fin.ext
    rw [number,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega)]
    change 205+2*k.val = _
    omega
  rw [idx]
  exact step H c w l i law hl circle k hk 1 (.inl rfl)

include state msg len in
theorem query :
    let run := TranscriptF5.queries (pureDigest32 O) st 34#u8 data
    match chooseSet (challenges x₀).1.2 with
    | none => run = .ok (.Err .Transcript,{st with state := queryAfterBlocks O 8 d₀})
    | some _ => ∃ u : QueryKeys, ∃ last : Fin 8,
        run = .ok (.Ok u,{st with state := queryAfterBlocks O (last.val+1) d₀}) ∧
        u.val = List.ofFn (fun j => lineIndex (Wire.indices l i j)) := by
  exact decision O (pureDigest32 O) st (pureDigest32_spec _) 34#u8 data (by omega) e₀ l i
    (used H c w l i law hl circle st data state msg len)

#print axioms step
#print axioms used
#print axioms query
end V2.Coupling.R3.Scan
