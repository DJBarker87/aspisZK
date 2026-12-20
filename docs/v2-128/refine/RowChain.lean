import RowBody
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

inductive TaggedChain (H : Bytes → Block) (x : Bytes) :
    ℕ → ℕ → Block → Block → List Bytes → Prop where
  | empty (st : Block) : TaggedChain H x 27 0 st st []
  | more (i : U8) {n st last rest} (lt : i.val < 27)
      (valid : validRecord i (rowRecord x i))
      (can : i.val ≠ 4 → wordsOK ((rowRecord x i).drop 5) (tagged i).2.val)
      (tail : TaggedChain H x (i.val+1) n (H (suffix (H (rowKey st x i)) 2)) last rest) :
      TaggedChain H x i.val (n+1) st last (rowLog H st x i ++ rest)

variable {H : Bytes → Block} {x : Bytes}

theorem rows_loop (h : SHA H) (b : Slice U8) (len : b.val.length = 8024)
    (wire : bytes b.val = slice x 16 8024) (s : SolanaDigest)
    (last : Block) (w' : Samples17) (a' : Samples10) (out : Quintic) (pos : Usize)
    (n : ℕ) (i : U8) (hi : i.val + n = 27)
    (state : Block) (w : Samples17) (a : Samples10) (v : Quintic)
    (cursor : Usize) (hc : 16 + cursor.val = recordOffset i.val) (ks : List Bytes)
    (run : Returns H (Observed.read_rows_loop (rowRange i) b s state w a v cursor)
      (last,w',a',out,pos,none) ks) :
    16 + pos.val = recordOffset 27 ∧ TaggedChain H x i.val n state last ks := by
  induction n generalizing i state w a v cursor ks with
  | zero =>
    have e : i = 27#u8 := UScalar.val_eq_imp _ _ hi
    subst i
    unfold Observed.read_rows_loop at run
    obtain ⟨step,pre,body,tail⟩ := returns_unroll h _ _ _ _ run
    simp only [Observed.read_rows_loop_body,row_done,returns_ok,returns_pure] at body
    obtain ⟨rfl,rfl⟩ := body
    obtain ⟨eq,rfl⟩ := tail
    cases eq
    exact ⟨hc,.empty _⟩
  | succ n ih =>
    obtain ⟨j,ej,next⟩ := row_next i (by omega)
    unfold Observed.read_rows_loop at run
    obtain ⟨step,pre,body,tail⟩ := returns_unroll h _ _ _ _ run
    rcases row_body h b s i j state w a v cursor next body with
      ⟨e,rfl⟩|⟨p,z,y,sum,w₁,a₁,row,rfl⟩
    · simp at tail
    obtain ⟨post,rest,rfl⟩ := tail
    have call := row.1
    rw [Observed.back_read_row] at call
    obtain ⟨valid,can,hp,hz,_,_,keys⟩ := read_row_success H h x i (by omega)
      b cursor s state v p z y sum len wire hc call
    obtain ⟨endpos,chain⟩ := ih j (by omega) z w₁ a₁ sum p (by rw [ej,hp]) post rest
    rw [ej,hz] at chain
    rw [row.2.symm,keys]
    exact ⟨endpos,.more i (by omega) valid can chain⟩

theorem read_rows_chain (h : SHA H) (b : Slice U8) (len : b.val.length = 8024)
    (wire : bytes b.val = slice x 16 8024) (s : SolanaDigest)
    (state : Block) (w : Samples17) (a : Samples10) (last : Block)
    (w' : Samples17) (a' : Samples10) (out : Quintic) (pos : Usize) (ks : List Bytes)
    (run : Returns H (Observed.read_rows b s state w a) (.Ok (pos,last,out),w',a') ks) :
    pos.val = 5619 ∧ TaggedChain H x 0 27 state last ks := by
  unfold Observed.read_rows at run
  obtain ⟨⟨z,u,v,sum,j,failure⟩,post,ev,rest,eq⟩ := (returns_bind h).mp run
  cases failure with
  | some e => simp [returns_pure] at rest
  | none =>
    obtain ⟨same,rfl⟩ := returns_pure.mp rest
    cases same
    rw [List.append_nil] at eq
    obtain ⟨hp,chain⟩ := rows_loop h b len wire s _ _ _ _ _ 27 0#u8 rfl state w a
      Quintic.ZERO 32#usize rfl ks ⟨ev,eq.symm⟩
    change 16 + _ = 5635 at hp
    exact ⟨by omega,chain⟩

#print axioms rows_loop
#print axioms read_rows_chain
end
end V2.Refine
