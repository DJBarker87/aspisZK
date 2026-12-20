import Simul
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic

open V2.Sound.RO.Exchange.Strict

def seedKey (state : Block) := reseed ++ octets (value state)

theorem reseed_call (H : Bytes → Block) (h : SHA H) (state : Block) (s : SolanaDigest) :
    TranscriptF5.new sha s state .S2 = Result.ok ⟨H (seedKey state),s⟩ := by
  have call (parts : Slice (Slice U8)) :
      SolanaDigest.Insts.Aspis_coreDigestDigest32.digest s parts = Result.ok (H (keyBytes parts)) := h parts
  simp only [TranscriptF5.new,aspis_r1_cost_probe.transport.Variant.tag,bind_lift,bind_ok,
    call,seedKey,octets_value]
  simp only [keyBytes,Array.val_to_slice,Array.make_val,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc]
  rfl

def retries (d : Block) (a b c : U8) :=
  attempts d 0#u8 (a.val+1) ++ attempts d 1#u8 (b.val+1) ++ attempts d 2#u8 (c.val+1)

def LastDraw (stops : Stops) (a b c : U8) :=
  (stops.outside 0).val = a.val ∧ (stops.outside 1).val = b.val ∧ (stops.outside 2).val = c.val

theorem retry_present (H : Bytes → Block) (d : Block) (a b c : U8)
    (keys : List Bytes) (recorded : ∀ k ∈ retries d a b c, k ∈ keys)
    (stops : Stops) (last : LastDraw stops a b c) :
    ∀ i : Fin 3, ∀ n ≤ (stops.outside i).val,
      presentHash (keys.map (event H)) (value d) [1,i.val.toUInt8,n.toUInt8] = true := by
  intro i n hn
  suffices he : octets (value d) ++ [1,i.val.toUInt8,n.toUInt8] ∈ retries d a b c by
    rw [presentHash,lookup_event H keys _ (recorded _ he)]
    rfl
  have ok (k x : U8) (lt : n ≤ x.val) :
      attemptKey d k n ∈ attempts d k (x.val+1) :=
    List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),rfl⟩
  unfold retries
  fin_cases i
  · exact List.mem_append_left _ (List.mem_append_left _ (ok 0#u8 a (hn.trans_eq last.1)))
  · exact List.mem_append_left _ (List.mem_append_right _ (ok 1#u8 b (hn.trans_eq last.2.1)))
  · exact List.mem_append_right _ (ok 2#u8 c (hn.trans_eq last.2.2))

#print axioms reseed_call
#print axioms retry_present
end
end V2.Refine
