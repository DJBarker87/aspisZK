import model4.Client
import Priv3.Priv.P12.Octets
noncomputable section
namespace V2Model.Withdrawal
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open V2.ZK3.Campaign.Seeded.Online.Wire (encoded encodedOK nth chop headerBytes)
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096

structure Sized (α : Type) (n : ℕ) where
  data : List α
  size : data.length = n

abbrev Blob := Sized UInt8
abbrev Log := Sized (Bytes × Digest)

def cat {α : Type} {m n : ℕ} (a : Sized α m) (b : Sized α n) : Sized α (m+n) :=
  ⟨a.data++b.data, by rw [List.length_append,a.size,b.size]⟩

def packed (n x : ℕ) : Blob n :=
  ⟨List.ofFn (fun i : Fin n => (x >>> (8*i.val)).toUInt8),List.length_ofFn⟩

def answer {n : ℕ} (key : Blob n) (d : ℕ) : Log 1 :=
  ⟨[(key.data,digest (packed 32 d).data 0)],rfl⟩

structure Opening where
  base : List ℕ
  salts : Blob 64
  fold : List ℕ
  last : Blob 32

def body (o : Opening) :=
  encoded 672 (fun j => (o.base.getD j 0 : ℕ)) ++ o.salts.data ++
    encoded 160 (fun j => (o.fold.getD j 0 : ℕ)) ++ o.last.data

theorem bodySize (o : Opening) : (body o).length = 928 := by
  simp only [body,List.length_append,encoded,List.length_ofFn,o.salts.size,o.last.size]

theorem flatSize {n : ℕ} (os : Fin n → Opening) :
    (List.ofFn (fun i => body (os i))).flatten.length = 928*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,bodySize,ih (fun i => os i.succ)]
    omega

def packet (l : Blob 12936) (os : Fin 21 → Opening) (r : Blob 32932) : Bytes :=
  headerBytes ++ l.data ++ (List.ofFn (fun i => body (os i))).flatten ++ r.data

theorem packetFormat (l : Blob 12936) (os : Fin 21 → Opening) (r : Blob 32932) :
    format (packet l os r) := by
  have hd : headerBytes.length = 16 := by decide
  refine ⟨?_,?_,?_⟩
  · rw [packet,List.length_append,List.length_append,List.length_append,hd,l.size,flatSize,r.size]
  · simp only [packet,List.append_assoc,← hd,List.take_left]
    rfl
  intro k hk
  let j : Fin 21 := ⟨k,hk⟩
  obtain ⟨pre,post,po,pl⟩ := nth (fun i => body (os i)) 928 (fun i => bodySize (os i)) j
  let a := headerBytes ++ l.data ++ pre
  let b := encoded 672 (fun i => ((os j).base.getD i 0 : ℕ))
  let f := encoded 160 (fun i => ((os j).fold.getD i 0 : ℕ))
  let u := (os j).salts.data
  let t := (os j).last.data ++ post ++ r.data
  have hb : wordsOK b 672 := encodedOK _ _
  have hf : wordsOK f 160 := encodedOK _ _
  have hu : u.length = 64 := (os j).salts.size
  have ha : a.length = 12952+928*k := by
    simp only [a,List.length_append,hd,l.size,pl,j]
  have layout : packet l os r = a ++ b ++ u ++ f ++ t := by
    rw [packet,po]
    simp only [body,a,b,u,f,t,List.append_assoc]
  have one := chop a b (u++f++t) _ _ ha hb.1
  have two := chop (a++b++u) f t (12952+928*k+736) 160
    (by rw [List.length_append,List.length_append,ha,hb.1,hu]) hf.1
  rw [layout]
  simp only [List.append_assoc] at one two ⊢
  rw [one,two]
  exact ⟨hb,hf⟩

#print axioms packetFormat
end V2Model.Withdrawal
