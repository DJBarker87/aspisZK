import StateExtract
import QueryPosition
import Row27
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open f5w24_format f5w24_verify
noncomputable section

theorem semantic_start : OFF_SEMANTIC = Result.ok 16#usize := by
  rw [OFF_SEMANTIC,OFF_HEADER,HEADER_BYTES]
  exact usize_add_result _ _ _ rfl

theorem semantic_end : Usize.wrapping_add 16#usize 8024#usize = 8040#usize := by
  apply UScalar.eq_of_val_eq
  rw [Usize.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (UScalar.hSize 8040#usize)

theorem row27_start : Usize.wrapping_sub 8024#usize (Usize.wrapping_add 5#usize
    (Usize.wrapping_mul (Usize.wrapping_mul 4#usize COLS) F_BYTES)) = 5619#usize := by
  rw [COLS,F_BYTES,wrapping_product 4#usize 30#usize 120#usize rfl,wrapping_product _ _ 2400#usize rfl]
  have eq : Usize.wrapping_add 5#usize 2400#usize = 2405#usize := by
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_add_val_eq]
    exact Nat.mod_eq_of_lt (UScalar.hSize 2405#usize)
  rw [eq]
  apply UScalar.eq_of_val_eq
  rw [Usize.wrapping_sub_val_eq]
  simp only [UScalar.ofNatCore_val_eq]
  have : 8024 < UScalar.size .Usize := UScalar.hSize 8024#usize
  rw [show 8024 + (UScalar.size .Usize - 2405) = 5619 + UScalar.size .Usize by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem tail_record (x : Bytes) (b tail : Slice U8) (len : b.val.length = 8024)
    (wire : bytes b.val = slice x 16 8024)
    (read : semanticTail b 5619#usize = Result.ok tail) :
    bytes tail.val = rowRecord x 27#u8 := by
  obtain ⟨t,ev,eq⟩ := padding_tail b 5619#usize (by simp [len])
  have same : t = tail := by rw [← Result.ok.injEq,← ev]; exact read
  subst t
  rw [eq,bytes,List.map_drop,← bytes,wire,slice,List.drop_take,List.drop_drop]
  rfl

def SemanticWindow (H : Bytes → Block) (x : Bytes) (ks : List Bytes)
    (tail : Slice U8) (last : Block) (vals : alloc.vec.Vec Quintic) :=
  ∃ init rows data,
    ks = init :: rows ∧ rows.length = 81 ∧ TaggedChain H x 0 27 (H init) last rows ∧
    bytes tail.val = rowRecord x 27#u8 ∧ Decoded data 120 vals ∧
    ∀ claims, bytes data.val = pieces x claims 27 2400 ∧
      frameBytes x claims 27 = some ([0,187] ++ bytes tail.val)

theorem semantic_window {H : Bytes → Block} (h : SHA H)
    (b sem tail : Slice U8) (s : SolanaDigest) (len : b.val.length = 65372)
    (wire : sectionAt b 16#usize 8040#usize = Result.ok sem)
    (read : semanticTail sem 5619#usize = Result.ok tail)
    (a : Samples10) (v : alloc.vec.Vec Quintic) (last : Block) (ks : List Bytes)
    (rows : StateRows H sem s a v last ks) :
    SemanticWindow H (bytes b.val) ks tail last v := by
  obtain ⟨u,ev,sz,eq⟩ := region b 16#usize 8040#usize 8024 (by simp) (by simp; omega)
  have same : u = sem := by rw [← Result.ok.injEq,← ev]; exact wire
  subst u
  obtain ⟨init,pos,sum,w,t,data,order,run,ht,hp,hd⟩ := rows
  obtain ⟨p,chain⟩ := read_rows_chain h sem sz eq s _ _ _ _ _ _ _ _ _ ⟨run,rfl⟩
  have ep : pos = 5619#usize := UScalar.val_eq_imp _ _ p
  subst pos
  rw [read,Result.ok.injEq] at ht
  subst t
  have recd := tail_record _ _ _ sz eq read
  refine ⟨init,_,data,order,chain.size,chain,recd,(last_record _ [] last _ _ _ recd hp hd).2.1,?_⟩
  intro claims
  obtain ⟨payload,_,f,fr,matchKey⟩ := last_record _ claims last _ _ _ recd hp hd
  rw [row27,List.append_assoc,List.append_cancel_left_eq] at matchKey
  exact ⟨payload,matchKey.symm ▸ fr⟩

#print axioms semantic_start
#print axioms semantic_end
#print axioms row27_start
#print axioms tail_record
#print axioms semantic_window
end
end V2.Refine
