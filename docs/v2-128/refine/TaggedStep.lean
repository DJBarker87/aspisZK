import RowAgreement
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

theorem step_tagged (H : Bytes → Block) (x claims : Bytes) (stops : Stops)
    (state : Block) (r : U8) (hr : r.val < 27)
    (valid : validRecord r (rowRecord x r))
    (can : r.val ≠ 4 → wordsOK ((rowRecord x r).drop 5) (tagged r).2.val)
    (keys pre post : List Bytes)
    (order : keys = post ++ (rowLog H state x r).reverse ++ pre)
    (j : Script keys.length) (pos : (j (stageOf r.val).1 (stageOf r.val).2).pos.val = pre.length) :
    let d := H (rowKey state x r)
    step (keys.map (event H)) j x claims stops (value state) r.val =
      some (value (H (suffix d 2))) := by
  let k := rowKey state x r
  have split : keys = (post ++ [suffix (H k) 2,suffix (H k) 1]) ++ k::pre := by
    rw [order,rowLog]
    simp [k]
  have key := slot_input H keys k pre _ split _ pos
  have first := lookup_event H keys k (by rw [split]; simp)
  have out := lookup_event H keys (suffix (H k) 1) (by rw [split]; simp)
  have adv := lookup_event H keys (suffix (H k) 2) (by rw [split]; simp)
  have frame := tagged_frame x claims r hr.le valid can
  unfold k rowKey at key first out adv
  unfold suffix at out adv
  have present : presentHash (keys.map (event H)) (value (H (rowKey state x r))) [1] = true := by
    rw [presentHash,rowKey,out]; rfl
  unfold rowKey at present
  simp [Sequential.step,frame,key,first,squeezeRow,hr.ne,show r.val ≠ 30 by omega,
    show r.val ≠ 32 by omega,show r.val ≠ 33 by omega,show r.val ≠ 34 by omega,
    present,advance,adv,rowKey,suffix]

theorem read_row_step (H : Bytes → Block) (h : SHA H) (x claims : Bytes)
    (r : U8) (hr : r.val < 27) (b : Slice U8) (i : Usize) (s : SolanaDigest)
    (state : Block) (old : Quintic) (j : Usize) (z : Block) (a u : Quintic)
    (len : b.val.length = 8024) (wire : bytes b.val = slice x 16 8024)
    (hi : 16 + i.val = recordOffset r.val)
    (run : f5w24_verify.read_row sha r b i s state old = Result.ok (.Ok (j,z,a,u)))
    (stops : Stops) (script : Script 3) (pos : (script (stageOf r.val).1 (stageOf r.val).2).pos.val = 0) :
    let p := Observed.read_row r b i s state old
    let ks := callsOf p H
    let log := byteRun (onlineUser p 0) ks.length [] (answersFor H ks)
    ks.length = 3 ∧ step log script x claims stops (value state) r.val = some (value z) := by
  intro p ks log
  have live : p.erase ≠ .div := by
    unfold p
    rw [Observed.back_read_row,run]
    exact ok_not_div
  have recd := recorded_calls p H h live [] (by simp [Consistent])
  obtain ⟨valid,can,_,hz,_,_,e⟩ := read_row_success H h x r hr b i s state old j z a u len wire hi run
  have key : ks = rowLog H state x r := e
  have logeq : log = history H (rowLog H state x r) := by
    change log = history H (rowLog H state x r)
    rw [← key]
    exact recd.trans (List.append_nil _)
  rw [logeq,key,hz]
  refine ⟨rfl,?_⟩
  exact step_tagged H x claims stops state r hr valid can _ [] [] (List.append_nil _).symm script pos

#print axioms step_tagged
#print axioms read_row_step
end
end V2.Refine
