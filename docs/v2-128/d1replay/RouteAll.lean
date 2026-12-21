import d1replay.RecordCore
import d1replay.Trace

/-!
# Exact `route`, `assignment`, and `probe` values for all 206 squeezes across both replays
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete V2.Cost V2.Cost2
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

private def resTag (r : Option (Reservoir v2EquivF_comp 2535)) : ℕ :=
  match r with
  | none => 0
  | some (p, ⟨t, k, j⟩) => p.val * 100000 + t.ctorIdx * 1000 + k.val * 10 + j.val + 1

private theorem tr_prod_before (k m : Fin 380) (hmk : m.val < k.val)
    (hns : ¬ (33 ≤ (transFn m).1.length ∧ (transFn m).1.length ≤ 35 ∧ (transFn m).1[32]? = some 1)) :
    producer (beforeRead tr (⟨k.val, by omega⟩ : Fin 2535)) (transDig m) = some (m.val, (transFn m).1) := by
  rw [tr_beforeRead_trans k]
  exact producer_ofFn transFn (le_of_lt k.isLt) m hmk
    (fun j _ hne heq => hne (transDigInj heq)) hns

private theorem slot_of_pos (r : ℕ) (suf : Bytes) (blk : ℕ)
    (st : Test) (k : Fin (RO.v2 v2EquivF_comp st).count) (j : Fin (width st))
    (hst : (stageOf r).1 = st)
    (hpos : Exchange.position r suf blk = some (k.val, j.val)) :
    Exchange.slot v2EquivF_comp r suf blk = some ⟨st, k, j⟩ := by
  unfold Exchange.slot
  rw [hpos]; dsimp only [bind, Option.bind]
  subst hst
  rw [dite_eq_left ⟨k.isLt, j.isLt⟩]

private theorem tr_route_of_loc (i : Fin 380) (x : Bytes) (y : RO.Digest)
    (he : entry tr (⟨i.val, by omega⟩ : Fin 2535) = some (x, y))
    (j r n : ℕ) (hj : j < i.val) (k : Exchange.Slot v2EquivF_comp)
    (hloc : Exchange.locate (beforeRead tr (⟨i.val, by omega⟩ : Fin 2535)) (digest x 0) 0 8 = some (j, r, n))
    (hslot : Exchange.slot v2EquivF_comp r (x.drop 32) n = some k) :
    route v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535) = some (⟨j, by omega⟩, k) := by
  unfold route
  rw [he]
  dsimp only [bind, Option.bind]
  rw [hloc]
  dsimp only [Option.bind]
  rw [hslot]
  dsimp only [Option.bind]
  rw [dite_eq_left hj]

private theorem tr_notSq_len (i : Fin 380) (h : 35 < (transFn i).1.length) :
    ¬ (33 ≤ (transFn i).1.length ∧ (transFn i).1.length ≤ 35 ∧ (transFn i).1[32]? = some 1) := by
  omega

private theorem tr_notSq_b32 (i : Fin 380) (h : (transFn i).1[32]? ≠ some 1) :
    ¬ (33 ≤ (transFn i).1.length ∧ (transFn i).1.length ≤ 35 ∧ (transFn i).1[32]? = some 1) :=
  fun hc => h hc.2.2

private def tagFn (i : Fin 380) : ℕ :=
  cond (Nat.blt i.val 190)
    (cond (Nat.blt i.val 95)
      (cond (Nat.blt i.val 47)
        (cond (Nat.blt i.val 23)
          (cond (Nat.blt i.val 11)
            (cond (Nat.blt i.val 5)
              (cond (Nat.blt i.val 2)
                (cond (Nat.blt i.val 1)
                  (0)
                  (0))
                (cond (Nat.blt i.val 3)
                  (1)
                  (cond (Nat.blt i.val 4)
                    (0)
                    (0))))
              (cond (Nat.blt i.val 8)
                (cond (Nat.blt i.val 6)
                  (11)
                  (cond (Nat.blt i.val 7)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 9)
                  (21)
                  (cond (Nat.blt i.val 10)
                    (0)
                    (0)))))
            (cond (Nat.blt i.val 17)
              (cond (Nat.blt i.val 14)
                (cond (Nat.blt i.val 12)
                  (31)
                  (cond (Nat.blt i.val 13)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 15)
                  (1301001)
                  (cond (Nat.blt i.val 16)
                    (0)
                    (0))))
              (cond (Nat.blt i.val 20)
                (cond (Nat.blt i.val 18)
                  (1602001)
                  (cond (Nat.blt i.val 19)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 21)
                  (1602011)
                  (cond (Nat.blt i.val 22)
                    (0)
                    (0))))))
          (cond (Nat.blt i.val 35)
            (cond (Nat.blt i.val 29)
              (cond (Nat.blt i.val 26)
                (cond (Nat.blt i.val 24)
                  (1602021)
                  (cond (Nat.blt i.val 25)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 27)
                  (1602031)
                  (cond (Nat.blt i.val 28)
                    (0)
                    (0))))
              (cond (Nat.blt i.val 32)
                (cond (Nat.blt i.val 30)
                  (1602041)
                  (cond (Nat.blt i.val 31)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 33)
                  (1602051)
                  (cond (Nat.blt i.val 34)
                    (0)
                    (0)))))
            (cond (Nat.blt i.val 41)
              (cond (Nat.blt i.val 38)
                (cond (Nat.blt i.val 36)
                  (1602061)
                  (cond (Nat.blt i.val 37)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 39)
                  (1602071)
                  (cond (Nat.blt i.val 40)
                    (0)
                    (0))))
              (cond (Nat.blt i.val 44)
                (cond (Nat.blt i.val 42)
                  (1602081)
                  (cond (Nat.blt i.val 43)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 45)
                  (1602091)
                  (cond (Nat.blt i.val 46)
                    (0)
                    (0)))))))
        (cond (Nat.blt i.val 71)
          (cond (Nat.blt i.val 59)
            (cond (Nat.blt i.val 53)
              (cond (Nat.blt i.val 50)
                (cond (Nat.blt i.val 48)
                  (4603001)
                  (cond (Nat.blt i.val 49)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 51)
                  (4904001)
                  (cond (Nat.blt i.val 52)
                    (0)
                    (0))))
              (cond (Nat.blt i.val 56)
                (cond (Nat.blt i.val 54)
                  (5205001)
                  (cond (Nat.blt i.val 55)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 57)
                  (5505011)
                  (cond (Nat.blt i.val 58)
                    (0)
                    (0)))))
            (cond (Nat.blt i.val 65)
              (cond (Nat.blt i.val 62)
                (cond (Nat.blt i.val 60)
                  (5805021)
                  (cond (Nat.blt i.val 61)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 63)
                  (6105031)
                  (cond (Nat.blt i.val 64)
                    (0)
                    (0))))
              (cond (Nat.blt i.val 68)
                (cond (Nat.blt i.val 66)
                  (6405041)
                  (cond (Nat.blt i.val 67)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 69)
                  (6705051)
                  (cond (Nat.blt i.val 70)
                    (0)
                    (0))))))
          (cond (Nat.blt i.val 83)
            (cond (Nat.blt i.val 77)
              (cond (Nat.blt i.val 74)
                (cond (Nat.blt i.val 72)
                  (7005061)
                  (cond (Nat.blt i.val 73)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 75)
                  (7305071)
                  (cond (Nat.blt i.val 76)
                    (0)
                    (0))))
              (cond (Nat.blt i.val 80)
                (cond (Nat.blt i.val 78)
                  (7605081)
                  (cond (Nat.blt i.val 79)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 81)
                  (7905091)
                  (cond (Nat.blt i.val 82)
                    (0)
                    (0)))))
            (cond (Nat.blt i.val 89)
              (cond (Nat.blt i.val 86)
                (cond (Nat.blt i.val 84)
                  (8206001)
                  (cond (Nat.blt i.val 85)
                    (8206011)
                    (8206021)))
                (cond (Nat.blt i.val 87)
                  (0)
                  (cond (Nat.blt i.val 88)
                    (0)
                    (0))))
              (cond (Nat.blt i.val 92)
                (cond (Nat.blt i.val 90)
                  (8807001)
                  (cond (Nat.blt i.val 91)
                    (8807011)
                    (8807021)))
                (cond (Nat.blt i.val 93)
                  (8807031)
                  (cond (Nat.blt i.val 94)
                    (8807041)
                    (8807051))))))))
      (cond (Nat.blt i.val 142)
        (cond (Nat.blt i.val 118)
          (cond (Nat.blt i.val 106)
            (cond (Nat.blt i.val 100)
              (cond (Nat.blt i.val 97)
                (cond (Nat.blt i.val 96)
                  (8807061)
                  (8807071))
                (cond (Nat.blt i.val 98)
                  (8807081)
                  (cond (Nat.blt i.val 99)
                    (8807091)
                    (8807101))))
              (cond (Nat.blt i.val 103)
                (cond (Nat.blt i.val 101)
                  (8807111)
                  (cond (Nat.blt i.val 102)
                    (8807121)
                    (8807131)))
                (cond (Nat.blt i.val 104)
                  (8807141)
                  (cond (Nat.blt i.val 105)
                    (8807151)
                    (8807161)))))
            (cond (Nat.blt i.val 112)
              (cond (Nat.blt i.val 109)
                (cond (Nat.blt i.val 107)
                  (8807171)
                  (cond (Nat.blt i.val 108)
                    (8807181)
                    (8807191)))
                (cond (Nat.blt i.val 110)
                  (8807201)
                  (cond (Nat.blt i.val 111)
                    (8807211)
                    (8807221))))
              (cond (Nat.blt i.val 115)
                (cond (Nat.blt i.val 113)
                  (8807231)
                  (cond (Nat.blt i.val 114)
                    (8807241)
                    (8807251)))
                (cond (Nat.blt i.val 116)
                  (8807261)
                  (cond (Nat.blt i.val 117)
                    (8807271)
                    (8807281))))))
          (cond (Nat.blt i.val 130)
            (cond (Nat.blt i.val 124)
              (cond (Nat.blt i.val 121)
                (cond (Nat.blt i.val 119)
                  (8807291)
                  (cond (Nat.blt i.val 120)
                    (8807301)
                    (8807311)))
                (cond (Nat.blt i.val 122)
                  (8807321)
                  (cond (Nat.blt i.val 123)
                    (8807331)
                    (8807341))))
              (cond (Nat.blt i.val 127)
                (cond (Nat.blt i.val 125)
                  (8807351)
                  (cond (Nat.blt i.val 126)
                    (8807361)
                    (8807371)))
                (cond (Nat.blt i.val 128)
                  (8807381)
                  (cond (Nat.blt i.val 129)
                    (8807391)
                    (8807401)))))
            (cond (Nat.blt i.val 136)
              (cond (Nat.blt i.val 133)
                (cond (Nat.blt i.val 131)
                  (8807411)
                  (cond (Nat.blt i.val 132)
                    (8807421)
                    (8807431)))
                (cond (Nat.blt i.val 134)
                  (8807441)
                  (cond (Nat.blt i.val 135)
                    (8807451)
                    (8807461))))
              (cond (Nat.blt i.val 139)
                (cond (Nat.blt i.val 137)
                  (8807471)
                  (cond (Nat.blt i.val 138)
                    (8807481)
                    (8807491)))
                (cond (Nat.blt i.val 140)
                  (8807501)
                  (cond (Nat.blt i.val 141)
                    (8807511)
                    (8807521)))))))
        (cond (Nat.blt i.val 166)
          (cond (Nat.blt i.val 154)
            (cond (Nat.blt i.val 148)
              (cond (Nat.blt i.val 145)
                (cond (Nat.blt i.val 143)
                  (8807531)
                  (cond (Nat.blt i.val 144)
                    (8807541)
                    (8807551)))
                (cond (Nat.blt i.val 146)
                  (8807561)
                  (cond (Nat.blt i.val 147)
                    (8807571)
                    (0))))
              (cond (Nat.blt i.val 151)
                (cond (Nat.blt i.val 149)
                  (0)
                  (cond (Nat.blt i.val 150)
                    (14808001)
                    (0)))
                (cond (Nat.blt i.val 152)
                  (0)
                  (cond (Nat.blt i.val 153)
                    (15109001)
                    (15109011)))))
            (cond (Nat.blt i.val 160)
              (cond (Nat.blt i.val 157)
                (cond (Nat.blt i.val 155)
                  (0)
                  (cond (Nat.blt i.val 156)
                    (0)
                    (15510001)))
                (cond (Nat.blt i.val 158)
                  (15510011)
                  (cond (Nat.blt i.val 159)
                    (0)
                    (0))))
              (cond (Nat.blt i.val 163)
                (cond (Nat.blt i.val 161)
                  (15911001)
                  (cond (Nat.blt i.val 162)
                    (0)
                    (15911002)))
                (cond (Nat.blt i.val 164)
                  (0)
                  (cond (Nat.blt i.val 165)
                    (15911003)
                    (0))))))
          (cond (Nat.blt i.val 178)
            (cond (Nat.blt i.val 172)
              (cond (Nat.blt i.val 169)
                (cond (Nat.blt i.val 167)
                  (0)
                  (cond (Nat.blt i.val 168)
                    (16612001)
                    (0)))
                (cond (Nat.blt i.val 170)
                  (0)
                  (cond (Nat.blt i.val 171)
                    (16913001)
                    (0))))
              (cond (Nat.blt i.val 175)
                (cond (Nat.blt i.val 173)
                  (0)
                  (cond (Nat.blt i.val 174)
                    (17214001)
                    (0)))
                (cond (Nat.blt i.val 176)
                  (0)
                  (cond (Nat.blt i.val 177)
                    (17514011)
                    (0)))))
            (cond (Nat.blt i.val 184)
              (cond (Nat.blt i.val 181)
                (cond (Nat.blt i.val 179)
                  (0)
                  (cond (Nat.blt i.val 180)
                    (17814021)
                    (0)))
                (cond (Nat.blt i.val 182)
                  (0)
                  (cond (Nat.blt i.val 183)
                    (18114031)
                    (0))))
              (cond (Nat.blt i.val 187)
                (cond (Nat.blt i.val 185)
                  (0)
                  (cond (Nat.blt i.val 186)
                    (18414041)
                    (0)))
                (cond (Nat.blt i.val 188)
                  (0)
                  (cond (Nat.blt i.val 189)
                    (18714051)
                    (0)))))))))
    (cond (Nat.blt i.val 285)
      (cond (Nat.blt i.val 237)
        (cond (Nat.blt i.val 213)
          (cond (Nat.blt i.val 201)
            (cond (Nat.blt i.val 195)
              (cond (Nat.blt i.val 192)
                (cond (Nat.blt i.val 191)
                  (0)
                  (0))
                (cond (Nat.blt i.val 193)
                  (19000001)
                  (cond (Nat.blt i.val 194)
                    (0)
                    (0))))
              (cond (Nat.blt i.val 198)
                (cond (Nat.blt i.val 196)
                  (19000011)
                  (cond (Nat.blt i.val 197)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 199)
                  (19000021)
                  (cond (Nat.blt i.val 200)
                    (0)
                    (0)))))
            (cond (Nat.blt i.val 207)
              (cond (Nat.blt i.val 204)
                (cond (Nat.blt i.val 202)
                  (19000031)
                  (cond (Nat.blt i.val 203)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 205)
                  (20301001)
                  (cond (Nat.blt i.val 206)
                    (0)
                    (0))))
              (cond (Nat.blt i.val 210)
                (cond (Nat.blt i.val 208)
                  (20602001)
                  (cond (Nat.blt i.val 209)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 211)
                  (20602011)
                  (cond (Nat.blt i.val 212)
                    (0)
                    (0))))))
          (cond (Nat.blt i.val 225)
            (cond (Nat.blt i.val 219)
              (cond (Nat.blt i.val 216)
                (cond (Nat.blt i.val 214)
                  (20602021)
                  (cond (Nat.blt i.val 215)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 217)
                  (20602031)
                  (cond (Nat.blt i.val 218)
                    (0)
                    (0))))
              (cond (Nat.blt i.val 222)
                (cond (Nat.blt i.val 220)
                  (20602041)
                  (cond (Nat.blt i.val 221)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 223)
                  (20602051)
                  (cond (Nat.blt i.val 224)
                    (0)
                    (0)))))
            (cond (Nat.blt i.val 231)
              (cond (Nat.blt i.val 228)
                (cond (Nat.blt i.val 226)
                  (20602061)
                  (cond (Nat.blt i.val 227)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 229)
                  (20602071)
                  (cond (Nat.blt i.val 230)
                    (0)
                    (0))))
              (cond (Nat.blt i.val 234)
                (cond (Nat.blt i.val 232)
                  (20602081)
                  (cond (Nat.blt i.val 233)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 235)
                  (20602091)
                  (cond (Nat.blt i.val 236)
                    (0)
                    (0)))))))
        (cond (Nat.blt i.val 261)
          (cond (Nat.blt i.val 249)
            (cond (Nat.blt i.val 243)
              (cond (Nat.blt i.val 240)
                (cond (Nat.blt i.val 238)
                  (23603001)
                  (cond (Nat.blt i.val 239)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 241)
                  (23904001)
                  (cond (Nat.blt i.val 242)
                    (0)
                    (0))))
              (cond (Nat.blt i.val 246)
                (cond (Nat.blt i.val 244)
                  (24205001)
                  (cond (Nat.blt i.val 245)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 247)
                  (24505011)
                  (cond (Nat.blt i.val 248)
                    (0)
                    (0)))))
            (cond (Nat.blt i.val 255)
              (cond (Nat.blt i.val 252)
                (cond (Nat.blt i.val 250)
                  (24805021)
                  (cond (Nat.blt i.val 251)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 253)
                  (25105031)
                  (cond (Nat.blt i.val 254)
                    (0)
                    (0))))
              (cond (Nat.blt i.val 258)
                (cond (Nat.blt i.val 256)
                  (25405041)
                  (cond (Nat.blt i.val 257)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 259)
                  (25705051)
                  (cond (Nat.blt i.val 260)
                    (0)
                    (0))))))
          (cond (Nat.blt i.val 273)
            (cond (Nat.blt i.val 267)
              (cond (Nat.blt i.val 264)
                (cond (Nat.blt i.val 262)
                  (26005061)
                  (cond (Nat.blt i.val 263)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 265)
                  (26305071)
                  (cond (Nat.blt i.val 266)
                    (0)
                    (0))))
              (cond (Nat.blt i.val 270)
                (cond (Nat.blt i.val 268)
                  (26605081)
                  (cond (Nat.blt i.val 269)
                    (0)
                    (0)))
                (cond (Nat.blt i.val 271)
                  (26905091)
                  (cond (Nat.blt i.val 272)
                    (0)
                    (0)))))
            (cond (Nat.blt i.val 279)
              (cond (Nat.blt i.val 276)
                (cond (Nat.blt i.val 274)
                  (27206001)
                  (cond (Nat.blt i.val 275)
                    (27206011)
                    (27206021)))
                (cond (Nat.blt i.val 277)
                  (0)
                  (cond (Nat.blt i.val 278)
                    (0)
                    (0))))
              (cond (Nat.blt i.val 282)
                (cond (Nat.blt i.val 280)
                  (27807001)
                  (cond (Nat.blt i.val 281)
                    (27807011)
                    (27807021)))
                (cond (Nat.blt i.val 283)
                  (27807031)
                  (cond (Nat.blt i.val 284)
                    (27807041)
                    (27807051))))))))
      (cond (Nat.blt i.val 332)
        (cond (Nat.blt i.val 308)
          (cond (Nat.blt i.val 296)
            (cond (Nat.blt i.val 290)
              (cond (Nat.blt i.val 287)
                (cond (Nat.blt i.val 286)
                  (27807061)
                  (27807071))
                (cond (Nat.blt i.val 288)
                  (27807081)
                  (cond (Nat.blt i.val 289)
                    (27807091)
                    (27807101))))
              (cond (Nat.blt i.val 293)
                (cond (Nat.blt i.val 291)
                  (27807111)
                  (cond (Nat.blt i.val 292)
                    (27807121)
                    (27807131)))
                (cond (Nat.blt i.val 294)
                  (27807141)
                  (cond (Nat.blt i.val 295)
                    (27807151)
                    (27807161)))))
            (cond (Nat.blt i.val 302)
              (cond (Nat.blt i.val 299)
                (cond (Nat.blt i.val 297)
                  (27807171)
                  (cond (Nat.blt i.val 298)
                    (27807181)
                    (27807191)))
                (cond (Nat.blt i.val 300)
                  (27807201)
                  (cond (Nat.blt i.val 301)
                    (27807211)
                    (27807221))))
              (cond (Nat.blt i.val 305)
                (cond (Nat.blt i.val 303)
                  (27807231)
                  (cond (Nat.blt i.val 304)
                    (27807241)
                    (27807251)))
                (cond (Nat.blt i.val 306)
                  (27807261)
                  (cond (Nat.blt i.val 307)
                    (27807271)
                    (27807281))))))
          (cond (Nat.blt i.val 320)
            (cond (Nat.blt i.val 314)
              (cond (Nat.blt i.val 311)
                (cond (Nat.blt i.val 309)
                  (27807291)
                  (cond (Nat.blt i.val 310)
                    (27807301)
                    (27807311)))
                (cond (Nat.blt i.val 312)
                  (27807321)
                  (cond (Nat.blt i.val 313)
                    (27807331)
                    (27807341))))
              (cond (Nat.blt i.val 317)
                (cond (Nat.blt i.val 315)
                  (27807351)
                  (cond (Nat.blt i.val 316)
                    (27807361)
                    (27807371)))
                (cond (Nat.blt i.val 318)
                  (27807381)
                  (cond (Nat.blt i.val 319)
                    (27807391)
                    (27807401)))))
            (cond (Nat.blt i.val 326)
              (cond (Nat.blt i.val 323)
                (cond (Nat.blt i.val 321)
                  (27807411)
                  (cond (Nat.blt i.val 322)
                    (27807421)
                    (27807431)))
                (cond (Nat.blt i.val 324)
                  (27807441)
                  (cond (Nat.blt i.val 325)
                    (27807451)
                    (27807461))))
              (cond (Nat.blt i.val 329)
                (cond (Nat.blt i.val 327)
                  (27807471)
                  (cond (Nat.blt i.val 328)
                    (27807481)
                    (27807491)))
                (cond (Nat.blt i.val 330)
                  (27807501)
                  (cond (Nat.blt i.val 331)
                    (27807511)
                    (27807521)))))))
        (cond (Nat.blt i.val 356)
          (cond (Nat.blt i.val 344)
            (cond (Nat.blt i.val 338)
              (cond (Nat.blt i.val 335)
                (cond (Nat.blt i.val 333)
                  (27807531)
                  (cond (Nat.blt i.val 334)
                    (27807541)
                    (27807551)))
                (cond (Nat.blt i.val 336)
                  (27807561)
                  (cond (Nat.blt i.val 337)
                    (27807571)
                    (0))))
              (cond (Nat.blt i.val 341)
                (cond (Nat.blt i.val 339)
                  (0)
                  (cond (Nat.blt i.val 340)
                    (33808001)
                    (0)))
                (cond (Nat.blt i.val 342)
                  (0)
                  (cond (Nat.blt i.val 343)
                    (34109001)
                    (34109011)))))
            (cond (Nat.blt i.val 350)
              (cond (Nat.blt i.val 347)
                (cond (Nat.blt i.val 345)
                  (0)
                  (cond (Nat.blt i.val 346)
                    (0)
                    (34510001)))
                (cond (Nat.blt i.val 348)
                  (34510011)
                  (cond (Nat.blt i.val 349)
                    (0)
                    (0))))
              (cond (Nat.blt i.val 353)
                (cond (Nat.blt i.val 351)
                  (34911001)
                  (cond (Nat.blt i.val 352)
                    (0)
                    (34911002)))
                (cond (Nat.blt i.val 354)
                  (0)
                  (cond (Nat.blt i.val 355)
                    (34911003)
                    (0))))))
          (cond (Nat.blt i.val 368)
            (cond (Nat.blt i.val 362)
              (cond (Nat.blt i.val 359)
                (cond (Nat.blt i.val 357)
                  (0)
                  (cond (Nat.blt i.val 358)
                    (35612001)
                    (0)))
                (cond (Nat.blt i.val 360)
                  (0)
                  (cond (Nat.blt i.val 361)
                    (35913001)
                    (0))))
              (cond (Nat.blt i.val 365)
                (cond (Nat.blt i.val 363)
                  (0)
                  (cond (Nat.blt i.val 364)
                    (36214001)
                    (0)))
                (cond (Nat.blt i.val 366)
                  (0)
                  (cond (Nat.blt i.val 367)
                    (36514011)
                    (0)))))
            (cond (Nat.blt i.val 374)
              (cond (Nat.blt i.val 371)
                (cond (Nat.blt i.val 369)
                  (0)
                  (cond (Nat.blt i.val 370)
                    (36814021)
                    (0)))
                (cond (Nat.blt i.val 372)
                  (0)
                  (cond (Nat.blt i.val 373)
                    (37114031)
                    (0))))
              (cond (Nat.blt i.val 377)
                (cond (Nat.blt i.val 375)
                  (0)
                  (cond (Nat.blt i.val 376)
                    (37414041)
                    (0)))
                (cond (Nat.blt i.val 378)
                  (0)
                  (cond (Nat.blt i.val 379)
                    (37714051)
                    (0)))))))))

theorem route_sq_2 :
    route v2EquivF_comp tr (⟨2, by decide⟩ : Fin 2535) =
      some ((⟨0, by decide⟩ : Fin 2535), ⟨.copy, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨2, by decide⟩ _ _ (tr_entry_trans ⟨2, by decide⟩) 0 0 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨2, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨1, by decide⟩) ++ [1]) 0) 0 8 = some (0, 0, 0)
    rw [digest_octets_append]
    refine locate_stop_copy _ (transDig ⟨1, by decide⟩) 1 0 0 7 _
      (tr_prod_before ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide) (tr_notSq_len ⟨1, by decide⟩ (by change (octets (transDig ⟨0, by decide⟩) ++ tFrame_0).length > 35; rw [List.length_append, octets_len, tFrame_len_0]; decide)))
      (by change (octets (transDig ⟨0, by decide⟩) ++ tFrame_0).drop 32 ≠ [2]; unfold tFrame_0; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 0 _) (by change Exchange.row (octets (transDig ⟨0, by decide⟩) ++ tFrame_0) = 0; unfold tFrame_0; rw [List.append_assoc]; exact row_of_frame _ 0 (by decide) _) (framed_of_frame (transDig ⟨0, by decide⟩) 0 [0] tBody_0 0 (by decide) rfl) (by decide) ?_
    exact back_zero_copy _ 1 0 (transDig ⟨0, by decide⟩) _ _ tRoot1
      (framed_of_frame (transDig ⟨0, by decide⟩) 0 [0] tBody_0 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) (tr_notSq_len ⟨0, by decide⟩ (by change (header ++ V2Model.D1Route.Linked.transferStatement.data ++ octets tRoot1).length > 35; rw [List.length_append, List.length_append, V2Model.D1Route.Linked.transferStatement.size, octets_len]; decide)))
      (parse_init V2Model.D1Route.Linked.transferStatement.data tRoot1 V2Model.D1Route.Linked.transferStatement.size)
  · change Exchange.slot v2EquivF_comp 0 ((octets (transDig ⟨1, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 0 [1] 0 .copy ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_5 :
    route v2EquivF_comp tr (⟨5, by decide⟩ : Fin 2535) =
      some ((⟨0, by decide⟩ : Fin 2535), ⟨.copy, ⟨1, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨5, by decide⟩ _ _ (tr_entry_trans ⟨5, by decide⟩) 0 1 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨5, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨4, by decide⟩) ++ [1]) 0) 0 8 = some (0, 1, 0)
    rw [digest_octets_append]
    refine locate_stop_copy _ (transDig ⟨4, by decide⟩) 4 0 1 7 _
      (tr_prod_before ⟨5, by decide⟩ ⟨4, by decide⟩ (by decide) (tr_notSq_len ⟨4, by decide⟩ (by change (octets (transDig ⟨3, by decide⟩) ++ tFrame_1).length > 35; rw [List.length_append, octets_len, tFrame_len_1]; decide)))
      (by change (octets (transDig ⟨3, by decide⟩) ++ tFrame_1).drop 32 ≠ [2]; unfold tFrame_1; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 1 _) (by change Exchange.row (octets (transDig ⟨3, by decide⟩) ++ tFrame_1) = 1; unfold tFrame_1; rw [List.append_assoc]; exact row_of_frame _ 1 (by decide) _) (framed_of_frame (transDig ⟨3, by decide⟩) 1 [0] tBody_1 0 (by decide) rfl) (by decide) ?_
    refine (back_succ _ 0 0 4 3 1 (transDig ⟨3, by decide⟩) (transDig ⟨1, by decide⟩) _ _
      (framed_of_frame (transDig ⟨3, by decide⟩) 1 [0] tBody_1 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨5, by decide⟩ ⟨3, by decide⟩ (by decide) (tr_notSq_b32 ⟨3, by decide⟩ (by change (octets (transDig ⟨1, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨5, by decide⟩ ⟨1, by decide⟩ (by decide) (tr_notSq_len ⟨1, by decide⟩ (by change (octets (transDig ⟨0, by decide⟩) ++ tFrame_0).length > 35; rw [List.length_append, octets_len, tFrame_len_0]; decide)))).trans ?_
    exact back_zero_copy _ 1 0 (transDig ⟨0, by decide⟩) _ _ tRoot1
      (framed_of_frame (transDig ⟨0, by decide⟩) 0 [0] tBody_0 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide) (tr_notSq_len ⟨0, by decide⟩ (by change (header ++ V2Model.D1Route.Linked.transferStatement.data ++ octets tRoot1).length > 35; rw [List.length_append, List.length_append, V2Model.D1Route.Linked.transferStatement.size, octets_len]; decide)))
      (parse_init V2Model.D1Route.Linked.transferStatement.data tRoot1 V2Model.D1Route.Linked.transferStatement.size)
  · change Exchange.slot v2EquivF_comp 1 ((octets (transDig ⟨4, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 1 [1] 0 .copy ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_8 :
    route v2EquivF_comp tr (⟨8, by decide⟩ : Fin 2535) =
      some ((⟨0, by decide⟩ : Fin 2535), ⟨.copy, ⟨2, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨8, by decide⟩ _ _ (tr_entry_trans ⟨8, by decide⟩) 0 2 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨8, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨7, by decide⟩) ++ [1]) 0) 0 8 = some (0, 2, 0)
    rw [digest_octets_append]
    refine locate_stop_copy _ (transDig ⟨7, by decide⟩) 7 0 2 7 _
      (tr_prod_before ⟨8, by decide⟩ ⟨7, by decide⟩ (by decide) (tr_notSq_len ⟨7, by decide⟩ (by change (octets (transDig ⟨6, by decide⟩) ++ tFrame_2).length > 35; rw [List.length_append, octets_len, tFrame_len_2]; decide)))
      (by change (octets (transDig ⟨6, by decide⟩) ++ tFrame_2).drop 32 ≠ [2]; unfold tFrame_2; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 2 _) (by change Exchange.row (octets (transDig ⟨6, by decide⟩) ++ tFrame_2) = 2; unfold tFrame_2; rw [List.append_assoc]; exact row_of_frame _ 2 (by decide) _) (framed_of_frame (transDig ⟨6, by decide⟩) 2 [0] tBody_2 0 (by decide) rfl) (by decide) ?_
    refine (back_succ _ 0 1 7 6 4 (transDig ⟨6, by decide⟩) (transDig ⟨4, by decide⟩) _ _
      (framed_of_frame (transDig ⟨6, by decide⟩) 2 [0] tBody_2 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨8, by decide⟩ ⟨6, by decide⟩ (by decide) (tr_notSq_b32 ⟨6, by decide⟩ (by change (octets (transDig ⟨4, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨8, by decide⟩ ⟨4, by decide⟩ (by decide) (tr_notSq_len ⟨4, by decide⟩ (by change (octets (transDig ⟨3, by decide⟩) ++ tFrame_1).length > 35; rw [List.length_append, octets_len, tFrame_len_1]; decide)))).trans ?_
    refine (back_succ _ 0 0 4 3 1 (transDig ⟨3, by decide⟩) (transDig ⟨1, by decide⟩) _ _
      (framed_of_frame (transDig ⟨3, by decide⟩) 1 [0] tBody_1 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨8, by decide⟩ ⟨3, by decide⟩ (by decide) (tr_notSq_b32 ⟨3, by decide⟩ (by change (octets (transDig ⟨1, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨8, by decide⟩ ⟨1, by decide⟩ (by decide) (tr_notSq_len ⟨1, by decide⟩ (by change (octets (transDig ⟨0, by decide⟩) ++ tFrame_0).length > 35; rw [List.length_append, octets_len, tFrame_len_0]; decide)))).trans ?_
    exact back_zero_copy _ 1 0 (transDig ⟨0, by decide⟩) _ _ tRoot1
      (framed_of_frame (transDig ⟨0, by decide⟩) 0 [0] tBody_0 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨8, by decide⟩ ⟨0, by decide⟩ (by decide) (tr_notSq_len ⟨0, by decide⟩ (by change (header ++ V2Model.D1Route.Linked.transferStatement.data ++ octets tRoot1).length > 35; rw [List.length_append, List.length_append, V2Model.D1Route.Linked.transferStatement.size, octets_len]; decide)))
      (parse_init V2Model.D1Route.Linked.transferStatement.data tRoot1 V2Model.D1Route.Linked.transferStatement.size)
  · change Exchange.slot v2EquivF_comp 2 ((octets (transDig ⟨7, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 2 [1] 0 .copy ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_11 :
    route v2EquivF_comp tr (⟨11, by decide⟩ : Fin 2535) =
      some ((⟨0, by decide⟩ : Fin 2535), ⟨.copy, ⟨3, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨11, by decide⟩ _ _ (tr_entry_trans ⟨11, by decide⟩) 0 3 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨11, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨10, by decide⟩) ++ [1]) 0) 0 8 = some (0, 3, 0)
    rw [digest_octets_append]
    refine locate_stop_copy _ (transDig ⟨10, by decide⟩) 10 0 3 7 _
      (tr_prod_before ⟨11, by decide⟩ ⟨10, by decide⟩ (by decide) (tr_notSq_len ⟨10, by decide⟩ (by change (octets (transDig ⟨9, by decide⟩) ++ tFrame_3).length > 35; rw [List.length_append, octets_len, tFrame_len_3]; decide)))
      (by change (octets (transDig ⟨9, by decide⟩) ++ tFrame_3).drop 32 ≠ [2]; unfold tFrame_3; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 3 _) (by change Exchange.row (octets (transDig ⟨9, by decide⟩) ++ tFrame_3) = 3; unfold tFrame_3; rw [List.append_assoc]; exact row_of_frame _ 3 (by decide) _) (framed_of_frame (transDig ⟨9, by decide⟩) 3 [0] tBody_3 0 (by decide) rfl) (by decide) ?_
    refine (back_succ _ 0 2 10 9 7 (transDig ⟨9, by decide⟩) (transDig ⟨7, by decide⟩) _ _
      (framed_of_frame (transDig ⟨9, by decide⟩) 3 [0] tBody_3 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨11, by decide⟩ ⟨9, by decide⟩ (by decide) (tr_notSq_b32 ⟨9, by decide⟩ (by change (octets (transDig ⟨7, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨11, by decide⟩ ⟨7, by decide⟩ (by decide) (tr_notSq_len ⟨7, by decide⟩ (by change (octets (transDig ⟨6, by decide⟩) ++ tFrame_2).length > 35; rw [List.length_append, octets_len, tFrame_len_2]; decide)))).trans ?_
    refine (back_succ _ 0 1 7 6 4 (transDig ⟨6, by decide⟩) (transDig ⟨4, by decide⟩) _ _
      (framed_of_frame (transDig ⟨6, by decide⟩) 2 [0] tBody_2 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨11, by decide⟩ ⟨6, by decide⟩ (by decide) (tr_notSq_b32 ⟨6, by decide⟩ (by change (octets (transDig ⟨4, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨11, by decide⟩ ⟨4, by decide⟩ (by decide) (tr_notSq_len ⟨4, by decide⟩ (by change (octets (transDig ⟨3, by decide⟩) ++ tFrame_1).length > 35; rw [List.length_append, octets_len, tFrame_len_1]; decide)))).trans ?_
    refine (back_succ _ 0 0 4 3 1 (transDig ⟨3, by decide⟩) (transDig ⟨1, by decide⟩) _ _
      (framed_of_frame (transDig ⟨3, by decide⟩) 1 [0] tBody_1 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨11, by decide⟩ ⟨3, by decide⟩ (by decide) (tr_notSq_b32 ⟨3, by decide⟩ (by change (octets (transDig ⟨1, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨11, by decide⟩ ⟨1, by decide⟩ (by decide) (tr_notSq_len ⟨1, by decide⟩ (by change (octets (transDig ⟨0, by decide⟩) ++ tFrame_0).length > 35; rw [List.length_append, octets_len, tFrame_len_0]; decide)))).trans ?_
    exact back_zero_copy _ 1 0 (transDig ⟨0, by decide⟩) _ _ tRoot1
      (framed_of_frame (transDig ⟨0, by decide⟩) 0 [0] tBody_0 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨11, by decide⟩ ⟨0, by decide⟩ (by decide) (tr_notSq_len ⟨0, by decide⟩ (by change (header ++ V2Model.D1Route.Linked.transferStatement.data ++ octets tRoot1).length > 35; rw [List.length_append, List.length_append, V2Model.D1Route.Linked.transferStatement.size, octets_len]; decide)))
      (parse_init V2Model.D1Route.Linked.transferStatement.data tRoot1 V2Model.D1Route.Linked.transferStatement.size)
  · change Exchange.slot v2EquivF_comp 3 ((octets (transDig ⟨10, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 3 [1] 0 .copy ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_14 :
    route v2EquivF_comp tr (⟨14, by decide⟩ : Fin 2535) =
      some ((⟨13, by decide⟩ : Fin 2535), ⟨.theta, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨14, by decide⟩ _ _ (tr_entry_trans ⟨14, by decide⟩) 13 4 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨14, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨13, by decide⟩) ++ [1]) 0) 0 8 = some (13, 4, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨13, by decide⟩) 13 4 0 7 _
      (tr_prod_before ⟨14, by decide⟩ ⟨13, by decide⟩ (by decide) (tr_notSq_len ⟨13, by decide⟩ (by change (octets (transDig ⟨12, by decide⟩) ++ tFrame_4).length > 35; rw [List.length_append, octets_len, tFrame_len_4]; decide)))
      (by change (octets (transDig ⟨12, by decide⟩) ++ tFrame_4).drop 32 ≠ [2]; unfold tFrame_4; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 4 _) (by change Exchange.row (octets (transDig ⟨12, by decide⟩) ++ tFrame_4) = 4; unfold tFrame_4; rw [List.append_assoc]; exact row_of_frame _ 4 (by decide) _) (framed_of_frame (transDig ⟨12, by decide⟩) 4 [1] tBody_4 32 (by decide) (by unfold tBody_4; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 4 ((octets (transDig ⟨13, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 4 [1] 0 .theta ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_17 :
    route v2EquivF_comp tr (⟨17, by decide⟩ : Fin 2535) =
      some ((⟨16, by decide⟩ : Fin 2535), ⟨.equality, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨17, by decide⟩ _ _ (tr_entry_trans ⟨17, by decide⟩) 16 5 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨17, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨16, by decide⟩) ++ [1]) 0) 0 8 = some (16, 5, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨16, by decide⟩) 16 5 0 7 _
      (tr_prod_before ⟨17, by decide⟩ ⟨16, by decide⟩ (by decide) (tr_notSq_len ⟨16, by decide⟩ (by change (octets (transDig ⟨15, by decide⟩) ++ tFrame_5).length > 35; rw [List.length_append, octets_len, tFrame_len_5]; decide)))
      (by change (octets (transDig ⟨15, by decide⟩) ++ tFrame_5).drop 32 ≠ [2]; unfold tFrame_5; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 5 _) (by change Exchange.row (octets (transDig ⟨15, by decide⟩) ++ tFrame_5) = 5; unfold tFrame_5; rw [List.append_assoc]; exact row_of_frame _ 5 (by decide) _) (framed_of_frame (transDig ⟨15, by decide⟩) 5 [0] tBody_5 0 (by decide) rfl) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 5 ((octets (transDig ⟨16, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 5 [1] 0 .equality ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_20 :
    route v2EquivF_comp tr (⟨20, by decide⟩ : Fin 2535) =
      some ((⟨16, by decide⟩ : Fin 2535), ⟨.equality, ⟨1, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨20, by decide⟩ _ _ (tr_entry_trans ⟨20, by decide⟩) 16 6 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨20, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨19, by decide⟩) ++ [1]) 0) 0 8 = some (16, 6, 0)
    rw [digest_octets_append]
    refine locate_stop_eq _ (transDig ⟨19, by decide⟩) 19 16 6 7 _
      (tr_prod_before ⟨20, by decide⟩ ⟨19, by decide⟩ (by decide) (tr_notSq_len ⟨19, by decide⟩ (by change (octets (transDig ⟨18, by decide⟩) ++ tFrame_6).length > 35; rw [List.length_append, octets_len, tFrame_len_6]; decide)))
      (by change (octets (transDig ⟨18, by decide⟩) ++ tFrame_6).drop 32 ≠ [2]; unfold tFrame_6; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 6 _) (by change Exchange.row (octets (transDig ⟨18, by decide⟩) ++ tFrame_6) = 6; unfold tFrame_6; rw [List.append_assoc]; exact row_of_frame _ 6 (by decide) _) (framed_of_frame (transDig ⟨18, by decide⟩) 6 [0] tBody_6 0 (by decide) rfl) (by decide) (by decide) ?_
    refine (back_succ _ 5 0 19 18 16 (transDig ⟨18, by decide⟩) (transDig ⟨16, by decide⟩) _ _
      (framed_of_frame (transDig ⟨18, by decide⟩) 6 [0] tBody_6 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨20, by decide⟩ ⟨18, by decide⟩ (by decide) (tr_notSq_b32 ⟨18, by decide⟩ (by change (octets (transDig ⟨16, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨20, by decide⟩ ⟨16, by decide⟩ (by decide) (tr_notSq_len ⟨16, by decide⟩ (by change (octets (transDig ⟨15, by decide⟩) ++ tFrame_5).length > 35; rw [List.length_append, octets_len, tFrame_len_5]; decide)))).trans ?_
    exact back_zero_eq _ 16 _ (framed_of_frame (transDig ⟨15, by decide⟩) 5 [0] tBody_5 0 (by decide) rfl)
  · change Exchange.slot v2EquivF_comp 6 ((octets (transDig ⟨19, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 6 [1] 0 .equality ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_23 :
    route v2EquivF_comp tr (⟨23, by decide⟩ : Fin 2535) =
      some ((⟨16, by decide⟩ : Fin 2535), ⟨.equality, ⟨2, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨23, by decide⟩ _ _ (tr_entry_trans ⟨23, by decide⟩) 16 7 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨23, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨22, by decide⟩) ++ [1]) 0) 0 8 = some (16, 7, 0)
    rw [digest_octets_append]
    refine locate_stop_eq _ (transDig ⟨22, by decide⟩) 22 16 7 7 _
      (tr_prod_before ⟨23, by decide⟩ ⟨22, by decide⟩ (by decide) (tr_notSq_len ⟨22, by decide⟩ (by change (octets (transDig ⟨21, by decide⟩) ++ tFrame_7).length > 35; rw [List.length_append, octets_len, tFrame_len_7]; decide)))
      (by change (octets (transDig ⟨21, by decide⟩) ++ tFrame_7).drop 32 ≠ [2]; unfold tFrame_7; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 7 _) (by change Exchange.row (octets (transDig ⟨21, by decide⟩) ++ tFrame_7) = 7; unfold tFrame_7; rw [List.append_assoc]; exact row_of_frame _ 7 (by decide) _) (framed_of_frame (transDig ⟨21, by decide⟩) 7 [0] tBody_7 0 (by decide) rfl) (by decide) (by decide) ?_
    refine (back_succ _ 5 1 22 21 19 (transDig ⟨21, by decide⟩) (transDig ⟨19, by decide⟩) _ _
      (framed_of_frame (transDig ⟨21, by decide⟩) 7 [0] tBody_7 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨23, by decide⟩ ⟨21, by decide⟩ (by decide) (tr_notSq_b32 ⟨21, by decide⟩ (by change (octets (transDig ⟨19, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨23, by decide⟩ ⟨19, by decide⟩ (by decide) (tr_notSq_len ⟨19, by decide⟩ (by change (octets (transDig ⟨18, by decide⟩) ++ tFrame_6).length > 35; rw [List.length_append, octets_len, tFrame_len_6]; decide)))).trans ?_
    refine (back_succ _ 5 0 19 18 16 (transDig ⟨18, by decide⟩) (transDig ⟨16, by decide⟩) _ _
      (framed_of_frame (transDig ⟨18, by decide⟩) 6 [0] tBody_6 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨23, by decide⟩ ⟨18, by decide⟩ (by decide) (tr_notSq_b32 ⟨18, by decide⟩ (by change (octets (transDig ⟨16, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨23, by decide⟩ ⟨16, by decide⟩ (by decide) (tr_notSq_len ⟨16, by decide⟩ (by change (octets (transDig ⟨15, by decide⟩) ++ tFrame_5).length > 35; rw [List.length_append, octets_len, tFrame_len_5]; decide)))).trans ?_
    exact back_zero_eq _ 16 _ (framed_of_frame (transDig ⟨15, by decide⟩) 5 [0] tBody_5 0 (by decide) rfl)
  · change Exchange.slot v2EquivF_comp 7 ((octets (transDig ⟨22, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 7 [1] 0 .equality ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_26 :
    route v2EquivF_comp tr (⟨26, by decide⟩ : Fin 2535) =
      some ((⟨16, by decide⟩ : Fin 2535), ⟨.equality, ⟨3, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨26, by decide⟩ _ _ (tr_entry_trans ⟨26, by decide⟩) 16 8 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨26, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨25, by decide⟩) ++ [1]) 0) 0 8 = some (16, 8, 0)
    rw [digest_octets_append]
    refine locate_stop_eq _ (transDig ⟨25, by decide⟩) 25 16 8 7 _
      (tr_prod_before ⟨26, by decide⟩ ⟨25, by decide⟩ (by decide) (tr_notSq_len ⟨25, by decide⟩ (by change (octets (transDig ⟨24, by decide⟩) ++ tFrame_8).length > 35; rw [List.length_append, octets_len, tFrame_len_8]; decide)))
      (by change (octets (transDig ⟨24, by decide⟩) ++ tFrame_8).drop 32 ≠ [2]; unfold tFrame_8; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 8 _) (by change Exchange.row (octets (transDig ⟨24, by decide⟩) ++ tFrame_8) = 8; unfold tFrame_8; rw [List.append_assoc]; exact row_of_frame _ 8 (by decide) _) (framed_of_frame (transDig ⟨24, by decide⟩) 8 [0] tBody_8 0 (by decide) rfl) (by decide) (by decide) ?_
    refine (back_succ _ 5 2 25 24 22 (transDig ⟨24, by decide⟩) (transDig ⟨22, by decide⟩) _ _
      (framed_of_frame (transDig ⟨24, by decide⟩) 8 [0] tBody_8 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨26, by decide⟩ ⟨24, by decide⟩ (by decide) (tr_notSq_b32 ⟨24, by decide⟩ (by change (octets (transDig ⟨22, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨26, by decide⟩ ⟨22, by decide⟩ (by decide) (tr_notSq_len ⟨22, by decide⟩ (by change (octets (transDig ⟨21, by decide⟩) ++ tFrame_7).length > 35; rw [List.length_append, octets_len, tFrame_len_7]; decide)))).trans ?_
    refine (back_succ _ 5 1 22 21 19 (transDig ⟨21, by decide⟩) (transDig ⟨19, by decide⟩) _ _
      (framed_of_frame (transDig ⟨21, by decide⟩) 7 [0] tBody_7 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨26, by decide⟩ ⟨21, by decide⟩ (by decide) (tr_notSq_b32 ⟨21, by decide⟩ (by change (octets (transDig ⟨19, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨26, by decide⟩ ⟨19, by decide⟩ (by decide) (tr_notSq_len ⟨19, by decide⟩ (by change (octets (transDig ⟨18, by decide⟩) ++ tFrame_6).length > 35; rw [List.length_append, octets_len, tFrame_len_6]; decide)))).trans ?_
    refine (back_succ _ 5 0 19 18 16 (transDig ⟨18, by decide⟩) (transDig ⟨16, by decide⟩) _ _
      (framed_of_frame (transDig ⟨18, by decide⟩) 6 [0] tBody_6 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨26, by decide⟩ ⟨18, by decide⟩ (by decide) (tr_notSq_b32 ⟨18, by decide⟩ (by change (octets (transDig ⟨16, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨26, by decide⟩ ⟨16, by decide⟩ (by decide) (tr_notSq_len ⟨16, by decide⟩ (by change (octets (transDig ⟨15, by decide⟩) ++ tFrame_5).length > 35; rw [List.length_append, octets_len, tFrame_len_5]; decide)))).trans ?_
    exact back_zero_eq _ 16 _ (framed_of_frame (transDig ⟨15, by decide⟩) 5 [0] tBody_5 0 (by decide) rfl)
  · change Exchange.slot v2EquivF_comp 8 ((octets (transDig ⟨25, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 8 [1] 0 .equality ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_29 :
    route v2EquivF_comp tr (⟨29, by decide⟩ : Fin 2535) =
      some ((⟨16, by decide⟩ : Fin 2535), ⟨.equality, ⟨4, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨29, by decide⟩ _ _ (tr_entry_trans ⟨29, by decide⟩) 16 9 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨29, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨28, by decide⟩) ++ [1]) 0) 0 8 = some (16, 9, 0)
    rw [digest_octets_append]
    refine locate_stop_eq _ (transDig ⟨28, by decide⟩) 28 16 9 7 _
      (tr_prod_before ⟨29, by decide⟩ ⟨28, by decide⟩ (by decide) (tr_notSq_len ⟨28, by decide⟩ (by change (octets (transDig ⟨27, by decide⟩) ++ tFrame_9).length > 35; rw [List.length_append, octets_len, tFrame_len_9]; decide)))
      (by change (octets (transDig ⟨27, by decide⟩) ++ tFrame_9).drop 32 ≠ [2]; unfold tFrame_9; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 9 _) (by change Exchange.row (octets (transDig ⟨27, by decide⟩) ++ tFrame_9) = 9; unfold tFrame_9; rw [List.append_assoc]; exact row_of_frame _ 9 (by decide) _) (framed_of_frame (transDig ⟨27, by decide⟩) 9 [0] tBody_9 0 (by decide) rfl) (by decide) (by decide) ?_
    refine (back_succ _ 5 3 28 27 25 (transDig ⟨27, by decide⟩) (transDig ⟨25, by decide⟩) _ _
      (framed_of_frame (transDig ⟨27, by decide⟩) 9 [0] tBody_9 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨29, by decide⟩ ⟨27, by decide⟩ (by decide) (tr_notSq_b32 ⟨27, by decide⟩ (by change (octets (transDig ⟨25, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨29, by decide⟩ ⟨25, by decide⟩ (by decide) (tr_notSq_len ⟨25, by decide⟩ (by change (octets (transDig ⟨24, by decide⟩) ++ tFrame_8).length > 35; rw [List.length_append, octets_len, tFrame_len_8]; decide)))).trans ?_
    refine (back_succ _ 5 2 25 24 22 (transDig ⟨24, by decide⟩) (transDig ⟨22, by decide⟩) _ _
      (framed_of_frame (transDig ⟨24, by decide⟩) 8 [0] tBody_8 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨29, by decide⟩ ⟨24, by decide⟩ (by decide) (tr_notSq_b32 ⟨24, by decide⟩ (by change (octets (transDig ⟨22, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨29, by decide⟩ ⟨22, by decide⟩ (by decide) (tr_notSq_len ⟨22, by decide⟩ (by change (octets (transDig ⟨21, by decide⟩) ++ tFrame_7).length > 35; rw [List.length_append, octets_len, tFrame_len_7]; decide)))).trans ?_
    refine (back_succ _ 5 1 22 21 19 (transDig ⟨21, by decide⟩) (transDig ⟨19, by decide⟩) _ _
      (framed_of_frame (transDig ⟨21, by decide⟩) 7 [0] tBody_7 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨29, by decide⟩ ⟨21, by decide⟩ (by decide) (tr_notSq_b32 ⟨21, by decide⟩ (by change (octets (transDig ⟨19, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨29, by decide⟩ ⟨19, by decide⟩ (by decide) (tr_notSq_len ⟨19, by decide⟩ (by change (octets (transDig ⟨18, by decide⟩) ++ tFrame_6).length > 35; rw [List.length_append, octets_len, tFrame_len_6]; decide)))).trans ?_
    refine (back_succ _ 5 0 19 18 16 (transDig ⟨18, by decide⟩) (transDig ⟨16, by decide⟩) _ _
      (framed_of_frame (transDig ⟨18, by decide⟩) 6 [0] tBody_6 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨29, by decide⟩ ⟨18, by decide⟩ (by decide) (tr_notSq_b32 ⟨18, by decide⟩ (by change (octets (transDig ⟨16, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨29, by decide⟩ ⟨16, by decide⟩ (by decide) (tr_notSq_len ⟨16, by decide⟩ (by change (octets (transDig ⟨15, by decide⟩) ++ tFrame_5).length > 35; rw [List.length_append, octets_len, tFrame_len_5]; decide)))).trans ?_
    exact back_zero_eq _ 16 _ (framed_of_frame (transDig ⟨15, by decide⟩) 5 [0] tBody_5 0 (by decide) rfl)
  · change Exchange.slot v2EquivF_comp 9 ((octets (transDig ⟨28, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 9 [1] 0 .equality ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_32 :
    route v2EquivF_comp tr (⟨32, by decide⟩ : Fin 2535) =
      some ((⟨16, by decide⟩ : Fin 2535), ⟨.equality, ⟨5, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨32, by decide⟩ _ _ (tr_entry_trans ⟨32, by decide⟩) 16 10 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨32, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨31, by decide⟩) ++ [1]) 0) 0 8 = some (16, 10, 0)
    rw [digest_octets_append]
    refine locate_stop_eq _ (transDig ⟨31, by decide⟩) 31 16 10 7 _
      (tr_prod_before ⟨32, by decide⟩ ⟨31, by decide⟩ (by decide) (tr_notSq_len ⟨31, by decide⟩ (by change (octets (transDig ⟨30, by decide⟩) ++ tFrame_10).length > 35; rw [List.length_append, octets_len, tFrame_len_10]; decide)))
      (by change (octets (transDig ⟨30, by decide⟩) ++ tFrame_10).drop 32 ≠ [2]; unfold tFrame_10; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 10 _) (by change Exchange.row (octets (transDig ⟨30, by decide⟩) ++ tFrame_10) = 10; unfold tFrame_10; rw [List.append_assoc]; exact row_of_frame _ 10 (by decide) _) (framed_of_frame (transDig ⟨30, by decide⟩) 10 [0] tBody_10 0 (by decide) rfl) (by decide) (by decide) ?_
    refine (back_succ _ 5 4 31 30 28 (transDig ⟨30, by decide⟩) (transDig ⟨28, by decide⟩) _ _
      (framed_of_frame (transDig ⟨30, by decide⟩) 10 [0] tBody_10 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨32, by decide⟩ ⟨30, by decide⟩ (by decide) (tr_notSq_b32 ⟨30, by decide⟩ (by change (octets (transDig ⟨28, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨32, by decide⟩ ⟨28, by decide⟩ (by decide) (tr_notSq_len ⟨28, by decide⟩ (by change (octets (transDig ⟨27, by decide⟩) ++ tFrame_9).length > 35; rw [List.length_append, octets_len, tFrame_len_9]; decide)))).trans ?_
    refine (back_succ _ 5 3 28 27 25 (transDig ⟨27, by decide⟩) (transDig ⟨25, by decide⟩) _ _
      (framed_of_frame (transDig ⟨27, by decide⟩) 9 [0] tBody_9 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨32, by decide⟩ ⟨27, by decide⟩ (by decide) (tr_notSq_b32 ⟨27, by decide⟩ (by change (octets (transDig ⟨25, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨32, by decide⟩ ⟨25, by decide⟩ (by decide) (tr_notSq_len ⟨25, by decide⟩ (by change (octets (transDig ⟨24, by decide⟩) ++ tFrame_8).length > 35; rw [List.length_append, octets_len, tFrame_len_8]; decide)))).trans ?_
    refine (back_succ _ 5 2 25 24 22 (transDig ⟨24, by decide⟩) (transDig ⟨22, by decide⟩) _ _
      (framed_of_frame (transDig ⟨24, by decide⟩) 8 [0] tBody_8 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨32, by decide⟩ ⟨24, by decide⟩ (by decide) (tr_notSq_b32 ⟨24, by decide⟩ (by change (octets (transDig ⟨22, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨32, by decide⟩ ⟨22, by decide⟩ (by decide) (tr_notSq_len ⟨22, by decide⟩ (by change (octets (transDig ⟨21, by decide⟩) ++ tFrame_7).length > 35; rw [List.length_append, octets_len, tFrame_len_7]; decide)))).trans ?_
    refine (back_succ _ 5 1 22 21 19 (transDig ⟨21, by decide⟩) (transDig ⟨19, by decide⟩) _ _
      (framed_of_frame (transDig ⟨21, by decide⟩) 7 [0] tBody_7 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨32, by decide⟩ ⟨21, by decide⟩ (by decide) (tr_notSq_b32 ⟨21, by decide⟩ (by change (octets (transDig ⟨19, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨32, by decide⟩ ⟨19, by decide⟩ (by decide) (tr_notSq_len ⟨19, by decide⟩ (by change (octets (transDig ⟨18, by decide⟩) ++ tFrame_6).length > 35; rw [List.length_append, octets_len, tFrame_len_6]; decide)))).trans ?_
    refine (back_succ _ 5 0 19 18 16 (transDig ⟨18, by decide⟩) (transDig ⟨16, by decide⟩) _ _
      (framed_of_frame (transDig ⟨18, by decide⟩) 6 [0] tBody_6 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨32, by decide⟩ ⟨18, by decide⟩ (by decide) (tr_notSq_b32 ⟨18, by decide⟩ (by change (octets (transDig ⟨16, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨32, by decide⟩ ⟨16, by decide⟩ (by decide) (tr_notSq_len ⟨16, by decide⟩ (by change (octets (transDig ⟨15, by decide⟩) ++ tFrame_5).length > 35; rw [List.length_append, octets_len, tFrame_len_5]; decide)))).trans ?_
    exact back_zero_eq _ 16 _ (framed_of_frame (transDig ⟨15, by decide⟩) 5 [0] tBody_5 0 (by decide) rfl)
  · change Exchange.slot v2EquivF_comp 10 ((octets (transDig ⟨31, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 10 [1] 0 .equality ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_35 :
    route v2EquivF_comp tr (⟨35, by decide⟩ : Fin 2535) =
      some ((⟨16, by decide⟩ : Fin 2535), ⟨.equality, ⟨6, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨35, by decide⟩ _ _ (tr_entry_trans ⟨35, by decide⟩) 16 11 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨35, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨34, by decide⟩) ++ [1]) 0) 0 8 = some (16, 11, 0)
    rw [digest_octets_append]
    refine locate_stop_eq _ (transDig ⟨34, by decide⟩) 34 16 11 7 _
      (tr_prod_before ⟨35, by decide⟩ ⟨34, by decide⟩ (by decide) (tr_notSq_len ⟨34, by decide⟩ (by change (octets (transDig ⟨33, by decide⟩) ++ tFrame_11).length > 35; rw [List.length_append, octets_len, tFrame_len_11]; decide)))
      (by change (octets (transDig ⟨33, by decide⟩) ++ tFrame_11).drop 32 ≠ [2]; unfold tFrame_11; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 11 _) (by change Exchange.row (octets (transDig ⟨33, by decide⟩) ++ tFrame_11) = 11; unfold tFrame_11; rw [List.append_assoc]; exact row_of_frame _ 11 (by decide) _) (framed_of_frame (transDig ⟨33, by decide⟩) 11 [0] tBody_11 0 (by decide) rfl) (by decide) (by decide) ?_
    refine (back_succ _ 5 5 34 33 31 (transDig ⟨33, by decide⟩) (transDig ⟨31, by decide⟩) _ _
      (framed_of_frame (transDig ⟨33, by decide⟩) 11 [0] tBody_11 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨35, by decide⟩ ⟨33, by decide⟩ (by decide) (tr_notSq_b32 ⟨33, by decide⟩ (by change (octets (transDig ⟨31, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨35, by decide⟩ ⟨31, by decide⟩ (by decide) (tr_notSq_len ⟨31, by decide⟩ (by change (octets (transDig ⟨30, by decide⟩) ++ tFrame_10).length > 35; rw [List.length_append, octets_len, tFrame_len_10]; decide)))).trans ?_
    refine (back_succ _ 5 4 31 30 28 (transDig ⟨30, by decide⟩) (transDig ⟨28, by decide⟩) _ _
      (framed_of_frame (transDig ⟨30, by decide⟩) 10 [0] tBody_10 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨35, by decide⟩ ⟨30, by decide⟩ (by decide) (tr_notSq_b32 ⟨30, by decide⟩ (by change (octets (transDig ⟨28, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨35, by decide⟩ ⟨28, by decide⟩ (by decide) (tr_notSq_len ⟨28, by decide⟩ (by change (octets (transDig ⟨27, by decide⟩) ++ tFrame_9).length > 35; rw [List.length_append, octets_len, tFrame_len_9]; decide)))).trans ?_
    refine (back_succ _ 5 3 28 27 25 (transDig ⟨27, by decide⟩) (transDig ⟨25, by decide⟩) _ _
      (framed_of_frame (transDig ⟨27, by decide⟩) 9 [0] tBody_9 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨35, by decide⟩ ⟨27, by decide⟩ (by decide) (tr_notSq_b32 ⟨27, by decide⟩ (by change (octets (transDig ⟨25, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨35, by decide⟩ ⟨25, by decide⟩ (by decide) (tr_notSq_len ⟨25, by decide⟩ (by change (octets (transDig ⟨24, by decide⟩) ++ tFrame_8).length > 35; rw [List.length_append, octets_len, tFrame_len_8]; decide)))).trans ?_
    refine (back_succ _ 5 2 25 24 22 (transDig ⟨24, by decide⟩) (transDig ⟨22, by decide⟩) _ _
      (framed_of_frame (transDig ⟨24, by decide⟩) 8 [0] tBody_8 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨35, by decide⟩ ⟨24, by decide⟩ (by decide) (tr_notSq_b32 ⟨24, by decide⟩ (by change (octets (transDig ⟨22, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨35, by decide⟩ ⟨22, by decide⟩ (by decide) (tr_notSq_len ⟨22, by decide⟩ (by change (octets (transDig ⟨21, by decide⟩) ++ tFrame_7).length > 35; rw [List.length_append, octets_len, tFrame_len_7]; decide)))).trans ?_
    refine (back_succ _ 5 1 22 21 19 (transDig ⟨21, by decide⟩) (transDig ⟨19, by decide⟩) _ _
      (framed_of_frame (transDig ⟨21, by decide⟩) 7 [0] tBody_7 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨35, by decide⟩ ⟨21, by decide⟩ (by decide) (tr_notSq_b32 ⟨21, by decide⟩ (by change (octets (transDig ⟨19, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨35, by decide⟩ ⟨19, by decide⟩ (by decide) (tr_notSq_len ⟨19, by decide⟩ (by change (octets (transDig ⟨18, by decide⟩) ++ tFrame_6).length > 35; rw [List.length_append, octets_len, tFrame_len_6]; decide)))).trans ?_
    refine (back_succ _ 5 0 19 18 16 (transDig ⟨18, by decide⟩) (transDig ⟨16, by decide⟩) _ _
      (framed_of_frame (transDig ⟨18, by decide⟩) 6 [0] tBody_6 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨35, by decide⟩ ⟨18, by decide⟩ (by decide) (tr_notSq_b32 ⟨18, by decide⟩ (by change (octets (transDig ⟨16, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨35, by decide⟩ ⟨16, by decide⟩ (by decide) (tr_notSq_len ⟨16, by decide⟩ (by change (octets (transDig ⟨15, by decide⟩) ++ tFrame_5).length > 35; rw [List.length_append, octets_len, tFrame_len_5]; decide)))).trans ?_
    exact back_zero_eq _ 16 _ (framed_of_frame (transDig ⟨15, by decide⟩) 5 [0] tBody_5 0 (by decide) rfl)
  · change Exchange.slot v2EquivF_comp 11 ((octets (transDig ⟨34, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 11 [1] 0 .equality ⟨6, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_38 :
    route v2EquivF_comp tr (⟨38, by decide⟩ : Fin 2535) =
      some ((⟨16, by decide⟩ : Fin 2535), ⟨.equality, ⟨7, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨38, by decide⟩ _ _ (tr_entry_trans ⟨38, by decide⟩) 16 12 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨38, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨37, by decide⟩) ++ [1]) 0) 0 8 = some (16, 12, 0)
    rw [digest_octets_append]
    refine locate_stop_eq _ (transDig ⟨37, by decide⟩) 37 16 12 7 _
      (tr_prod_before ⟨38, by decide⟩ ⟨37, by decide⟩ (by decide) (tr_notSq_len ⟨37, by decide⟩ (by change (octets (transDig ⟨36, by decide⟩) ++ tFrame_12).length > 35; rw [List.length_append, octets_len, tFrame_len_12]; decide)))
      (by change (octets (transDig ⟨36, by decide⟩) ++ tFrame_12).drop 32 ≠ [2]; unfold tFrame_12; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 12 _) (by change Exchange.row (octets (transDig ⟨36, by decide⟩) ++ tFrame_12) = 12; unfold tFrame_12; rw [List.append_assoc]; exact row_of_frame _ 12 (by decide) _) (framed_of_frame (transDig ⟨36, by decide⟩) 12 [0] tBody_12 0 (by decide) rfl) (by decide) (by decide) ?_
    refine (back_succ _ 5 6 37 36 34 (transDig ⟨36, by decide⟩) (transDig ⟨34, by decide⟩) _ _
      (framed_of_frame (transDig ⟨36, by decide⟩) 12 [0] tBody_12 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨38, by decide⟩ ⟨36, by decide⟩ (by decide) (tr_notSq_b32 ⟨36, by decide⟩ (by change (octets (transDig ⟨34, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨38, by decide⟩ ⟨34, by decide⟩ (by decide) (tr_notSq_len ⟨34, by decide⟩ (by change (octets (transDig ⟨33, by decide⟩) ++ tFrame_11).length > 35; rw [List.length_append, octets_len, tFrame_len_11]; decide)))).trans ?_
    refine (back_succ _ 5 5 34 33 31 (transDig ⟨33, by decide⟩) (transDig ⟨31, by decide⟩) _ _
      (framed_of_frame (transDig ⟨33, by decide⟩) 11 [0] tBody_11 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨38, by decide⟩ ⟨33, by decide⟩ (by decide) (tr_notSq_b32 ⟨33, by decide⟩ (by change (octets (transDig ⟨31, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨38, by decide⟩ ⟨31, by decide⟩ (by decide) (tr_notSq_len ⟨31, by decide⟩ (by change (octets (transDig ⟨30, by decide⟩) ++ tFrame_10).length > 35; rw [List.length_append, octets_len, tFrame_len_10]; decide)))).trans ?_
    refine (back_succ _ 5 4 31 30 28 (transDig ⟨30, by decide⟩) (transDig ⟨28, by decide⟩) _ _
      (framed_of_frame (transDig ⟨30, by decide⟩) 10 [0] tBody_10 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨38, by decide⟩ ⟨30, by decide⟩ (by decide) (tr_notSq_b32 ⟨30, by decide⟩ (by change (octets (transDig ⟨28, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨38, by decide⟩ ⟨28, by decide⟩ (by decide) (tr_notSq_len ⟨28, by decide⟩ (by change (octets (transDig ⟨27, by decide⟩) ++ tFrame_9).length > 35; rw [List.length_append, octets_len, tFrame_len_9]; decide)))).trans ?_
    refine (back_succ _ 5 3 28 27 25 (transDig ⟨27, by decide⟩) (transDig ⟨25, by decide⟩) _ _
      (framed_of_frame (transDig ⟨27, by decide⟩) 9 [0] tBody_9 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨38, by decide⟩ ⟨27, by decide⟩ (by decide) (tr_notSq_b32 ⟨27, by decide⟩ (by change (octets (transDig ⟨25, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨38, by decide⟩ ⟨25, by decide⟩ (by decide) (tr_notSq_len ⟨25, by decide⟩ (by change (octets (transDig ⟨24, by decide⟩) ++ tFrame_8).length > 35; rw [List.length_append, octets_len, tFrame_len_8]; decide)))).trans ?_
    refine (back_succ _ 5 2 25 24 22 (transDig ⟨24, by decide⟩) (transDig ⟨22, by decide⟩) _ _
      (framed_of_frame (transDig ⟨24, by decide⟩) 8 [0] tBody_8 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨38, by decide⟩ ⟨24, by decide⟩ (by decide) (tr_notSq_b32 ⟨24, by decide⟩ (by change (octets (transDig ⟨22, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨38, by decide⟩ ⟨22, by decide⟩ (by decide) (tr_notSq_len ⟨22, by decide⟩ (by change (octets (transDig ⟨21, by decide⟩) ++ tFrame_7).length > 35; rw [List.length_append, octets_len, tFrame_len_7]; decide)))).trans ?_
    refine (back_succ _ 5 1 22 21 19 (transDig ⟨21, by decide⟩) (transDig ⟨19, by decide⟩) _ _
      (framed_of_frame (transDig ⟨21, by decide⟩) 7 [0] tBody_7 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨38, by decide⟩ ⟨21, by decide⟩ (by decide) (tr_notSq_b32 ⟨21, by decide⟩ (by change (octets (transDig ⟨19, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨38, by decide⟩ ⟨19, by decide⟩ (by decide) (tr_notSq_len ⟨19, by decide⟩ (by change (octets (transDig ⟨18, by decide⟩) ++ tFrame_6).length > 35; rw [List.length_append, octets_len, tFrame_len_6]; decide)))).trans ?_
    refine (back_succ _ 5 0 19 18 16 (transDig ⟨18, by decide⟩) (transDig ⟨16, by decide⟩) _ _
      (framed_of_frame (transDig ⟨18, by decide⟩) 6 [0] tBody_6 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨38, by decide⟩ ⟨18, by decide⟩ (by decide) (tr_notSq_b32 ⟨18, by decide⟩ (by change (octets (transDig ⟨16, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨38, by decide⟩ ⟨16, by decide⟩ (by decide) (tr_notSq_len ⟨16, by decide⟩ (by change (octets (transDig ⟨15, by decide⟩) ++ tFrame_5).length > 35; rw [List.length_append, octets_len, tFrame_len_5]; decide)))).trans ?_
    exact back_zero_eq _ 16 _ (framed_of_frame (transDig ⟨15, by decide⟩) 5 [0] tBody_5 0 (by decide) rfl)
  · change Exchange.slot v2EquivF_comp 12 ((octets (transDig ⟨37, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 12 [1] 0 .equality ⟨7, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_41 :
    route v2EquivF_comp tr (⟨41, by decide⟩ : Fin 2535) =
      some ((⟨16, by decide⟩ : Fin 2535), ⟨.equality, ⟨8, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨41, by decide⟩ _ _ (tr_entry_trans ⟨41, by decide⟩) 16 13 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨41, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨40, by decide⟩) ++ [1]) 0) 0 8 = some (16, 13, 0)
    rw [digest_octets_append]
    refine locate_stop_eq _ (transDig ⟨40, by decide⟩) 40 16 13 7 _
      (tr_prod_before ⟨41, by decide⟩ ⟨40, by decide⟩ (by decide) (tr_notSq_len ⟨40, by decide⟩ (by change (octets (transDig ⟨39, by decide⟩) ++ tFrame_13).length > 35; rw [List.length_append, octets_len, tFrame_len_13]; decide)))
      (by change (octets (transDig ⟨39, by decide⟩) ++ tFrame_13).drop 32 ≠ [2]; unfold tFrame_13; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 13 _) (by change Exchange.row (octets (transDig ⟨39, by decide⟩) ++ tFrame_13) = 13; unfold tFrame_13; rw [List.append_assoc]; exact row_of_frame _ 13 (by decide) _) (framed_of_frame (transDig ⟨39, by decide⟩) 13 [0] tBody_13 0 (by decide) rfl) (by decide) (by decide) ?_
    refine (back_succ _ 5 7 40 39 37 (transDig ⟨39, by decide⟩) (transDig ⟨37, by decide⟩) _ _
      (framed_of_frame (transDig ⟨39, by decide⟩) 13 [0] tBody_13 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨41, by decide⟩ ⟨39, by decide⟩ (by decide) (tr_notSq_b32 ⟨39, by decide⟩ (by change (octets (transDig ⟨37, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨41, by decide⟩ ⟨37, by decide⟩ (by decide) (tr_notSq_len ⟨37, by decide⟩ (by change (octets (transDig ⟨36, by decide⟩) ++ tFrame_12).length > 35; rw [List.length_append, octets_len, tFrame_len_12]; decide)))).trans ?_
    refine (back_succ _ 5 6 37 36 34 (transDig ⟨36, by decide⟩) (transDig ⟨34, by decide⟩) _ _
      (framed_of_frame (transDig ⟨36, by decide⟩) 12 [0] tBody_12 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨41, by decide⟩ ⟨36, by decide⟩ (by decide) (tr_notSq_b32 ⟨36, by decide⟩ (by change (octets (transDig ⟨34, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨41, by decide⟩ ⟨34, by decide⟩ (by decide) (tr_notSq_len ⟨34, by decide⟩ (by change (octets (transDig ⟨33, by decide⟩) ++ tFrame_11).length > 35; rw [List.length_append, octets_len, tFrame_len_11]; decide)))).trans ?_
    refine (back_succ _ 5 5 34 33 31 (transDig ⟨33, by decide⟩) (transDig ⟨31, by decide⟩) _ _
      (framed_of_frame (transDig ⟨33, by decide⟩) 11 [0] tBody_11 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨41, by decide⟩ ⟨33, by decide⟩ (by decide) (tr_notSq_b32 ⟨33, by decide⟩ (by change (octets (transDig ⟨31, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨41, by decide⟩ ⟨31, by decide⟩ (by decide) (tr_notSq_len ⟨31, by decide⟩ (by change (octets (transDig ⟨30, by decide⟩) ++ tFrame_10).length > 35; rw [List.length_append, octets_len, tFrame_len_10]; decide)))).trans ?_
    refine (back_succ _ 5 4 31 30 28 (transDig ⟨30, by decide⟩) (transDig ⟨28, by decide⟩) _ _
      (framed_of_frame (transDig ⟨30, by decide⟩) 10 [0] tBody_10 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨41, by decide⟩ ⟨30, by decide⟩ (by decide) (tr_notSq_b32 ⟨30, by decide⟩ (by change (octets (transDig ⟨28, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨41, by decide⟩ ⟨28, by decide⟩ (by decide) (tr_notSq_len ⟨28, by decide⟩ (by change (octets (transDig ⟨27, by decide⟩) ++ tFrame_9).length > 35; rw [List.length_append, octets_len, tFrame_len_9]; decide)))).trans ?_
    refine (back_succ _ 5 3 28 27 25 (transDig ⟨27, by decide⟩) (transDig ⟨25, by decide⟩) _ _
      (framed_of_frame (transDig ⟨27, by decide⟩) 9 [0] tBody_9 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨41, by decide⟩ ⟨27, by decide⟩ (by decide) (tr_notSq_b32 ⟨27, by decide⟩ (by change (octets (transDig ⟨25, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨41, by decide⟩ ⟨25, by decide⟩ (by decide) (tr_notSq_len ⟨25, by decide⟩ (by change (octets (transDig ⟨24, by decide⟩) ++ tFrame_8).length > 35; rw [List.length_append, octets_len, tFrame_len_8]; decide)))).trans ?_
    refine (back_succ _ 5 2 25 24 22 (transDig ⟨24, by decide⟩) (transDig ⟨22, by decide⟩) _ _
      (framed_of_frame (transDig ⟨24, by decide⟩) 8 [0] tBody_8 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨41, by decide⟩ ⟨24, by decide⟩ (by decide) (tr_notSq_b32 ⟨24, by decide⟩ (by change (octets (transDig ⟨22, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨41, by decide⟩ ⟨22, by decide⟩ (by decide) (tr_notSq_len ⟨22, by decide⟩ (by change (octets (transDig ⟨21, by decide⟩) ++ tFrame_7).length > 35; rw [List.length_append, octets_len, tFrame_len_7]; decide)))).trans ?_
    refine (back_succ _ 5 1 22 21 19 (transDig ⟨21, by decide⟩) (transDig ⟨19, by decide⟩) _ _
      (framed_of_frame (transDig ⟨21, by decide⟩) 7 [0] tBody_7 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨41, by decide⟩ ⟨21, by decide⟩ (by decide) (tr_notSq_b32 ⟨21, by decide⟩ (by change (octets (transDig ⟨19, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨41, by decide⟩ ⟨19, by decide⟩ (by decide) (tr_notSq_len ⟨19, by decide⟩ (by change (octets (transDig ⟨18, by decide⟩) ++ tFrame_6).length > 35; rw [List.length_append, octets_len, tFrame_len_6]; decide)))).trans ?_
    refine (back_succ _ 5 0 19 18 16 (transDig ⟨18, by decide⟩) (transDig ⟨16, by decide⟩) _ _
      (framed_of_frame (transDig ⟨18, by decide⟩) 6 [0] tBody_6 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨41, by decide⟩ ⟨18, by decide⟩ (by decide) (tr_notSq_b32 ⟨18, by decide⟩ (by change (octets (transDig ⟨16, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨41, by decide⟩ ⟨16, by decide⟩ (by decide) (tr_notSq_len ⟨16, by decide⟩ (by change (octets (transDig ⟨15, by decide⟩) ++ tFrame_5).length > 35; rw [List.length_append, octets_len, tFrame_len_5]; decide)))).trans ?_
    exact back_zero_eq _ 16 _ (framed_of_frame (transDig ⟨15, by decide⟩) 5 [0] tBody_5 0 (by decide) rfl)
  · change Exchange.slot v2EquivF_comp 13 ((octets (transDig ⟨40, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 13 [1] 0 .equality ⟨8, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_44 :
    route v2EquivF_comp tr (⟨44, by decide⟩ : Fin 2535) =
      some ((⟨16, by decide⟩ : Fin 2535), ⟨.equality, ⟨9, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨44, by decide⟩ _ _ (tr_entry_trans ⟨44, by decide⟩) 16 14 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨44, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨43, by decide⟩) ++ [1]) 0) 0 8 = some (16, 14, 0)
    rw [digest_octets_append]
    refine locate_stop_eq _ (transDig ⟨43, by decide⟩) 43 16 14 7 _
      (tr_prod_before ⟨44, by decide⟩ ⟨43, by decide⟩ (by decide) (tr_notSq_len ⟨43, by decide⟩ (by change (octets (transDig ⟨42, by decide⟩) ++ tFrame_14).length > 35; rw [List.length_append, octets_len, tFrame_len_14]; decide)))
      (by change (octets (transDig ⟨42, by decide⟩) ++ tFrame_14).drop 32 ≠ [2]; unfold tFrame_14; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 14 _) (by change Exchange.row (octets (transDig ⟨42, by decide⟩) ++ tFrame_14) = 14; unfold tFrame_14; rw [List.append_assoc]; exact row_of_frame _ 14 (by decide) _) (framed_of_frame (transDig ⟨42, by decide⟩) 14 [0] tBody_14 0 (by decide) rfl) (by decide) (by decide) ?_
    refine (back_succ _ 5 8 43 42 40 (transDig ⟨42, by decide⟩) (transDig ⟨40, by decide⟩) _ _
      (framed_of_frame (transDig ⟨42, by decide⟩) 14 [0] tBody_14 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨44, by decide⟩ ⟨42, by decide⟩ (by decide) (tr_notSq_b32 ⟨42, by decide⟩ (by change (octets (transDig ⟨40, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨44, by decide⟩ ⟨40, by decide⟩ (by decide) (tr_notSq_len ⟨40, by decide⟩ (by change (octets (transDig ⟨39, by decide⟩) ++ tFrame_13).length > 35; rw [List.length_append, octets_len, tFrame_len_13]; decide)))).trans ?_
    refine (back_succ _ 5 7 40 39 37 (transDig ⟨39, by decide⟩) (transDig ⟨37, by decide⟩) _ _
      (framed_of_frame (transDig ⟨39, by decide⟩) 13 [0] tBody_13 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨44, by decide⟩ ⟨39, by decide⟩ (by decide) (tr_notSq_b32 ⟨39, by decide⟩ (by change (octets (transDig ⟨37, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨44, by decide⟩ ⟨37, by decide⟩ (by decide) (tr_notSq_len ⟨37, by decide⟩ (by change (octets (transDig ⟨36, by decide⟩) ++ tFrame_12).length > 35; rw [List.length_append, octets_len, tFrame_len_12]; decide)))).trans ?_
    refine (back_succ _ 5 6 37 36 34 (transDig ⟨36, by decide⟩) (transDig ⟨34, by decide⟩) _ _
      (framed_of_frame (transDig ⟨36, by decide⟩) 12 [0] tBody_12 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨44, by decide⟩ ⟨36, by decide⟩ (by decide) (tr_notSq_b32 ⟨36, by decide⟩ (by change (octets (transDig ⟨34, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨44, by decide⟩ ⟨34, by decide⟩ (by decide) (tr_notSq_len ⟨34, by decide⟩ (by change (octets (transDig ⟨33, by decide⟩) ++ tFrame_11).length > 35; rw [List.length_append, octets_len, tFrame_len_11]; decide)))).trans ?_
    refine (back_succ _ 5 5 34 33 31 (transDig ⟨33, by decide⟩) (transDig ⟨31, by decide⟩) _ _
      (framed_of_frame (transDig ⟨33, by decide⟩) 11 [0] tBody_11 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨44, by decide⟩ ⟨33, by decide⟩ (by decide) (tr_notSq_b32 ⟨33, by decide⟩ (by change (octets (transDig ⟨31, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨44, by decide⟩ ⟨31, by decide⟩ (by decide) (tr_notSq_len ⟨31, by decide⟩ (by change (octets (transDig ⟨30, by decide⟩) ++ tFrame_10).length > 35; rw [List.length_append, octets_len, tFrame_len_10]; decide)))).trans ?_
    refine (back_succ _ 5 4 31 30 28 (transDig ⟨30, by decide⟩) (transDig ⟨28, by decide⟩) _ _
      (framed_of_frame (transDig ⟨30, by decide⟩) 10 [0] tBody_10 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨44, by decide⟩ ⟨30, by decide⟩ (by decide) (tr_notSq_b32 ⟨30, by decide⟩ (by change (octets (transDig ⟨28, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨44, by decide⟩ ⟨28, by decide⟩ (by decide) (tr_notSq_len ⟨28, by decide⟩ (by change (octets (transDig ⟨27, by decide⟩) ++ tFrame_9).length > 35; rw [List.length_append, octets_len, tFrame_len_9]; decide)))).trans ?_
    refine (back_succ _ 5 3 28 27 25 (transDig ⟨27, by decide⟩) (transDig ⟨25, by decide⟩) _ _
      (framed_of_frame (transDig ⟨27, by decide⟩) 9 [0] tBody_9 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨44, by decide⟩ ⟨27, by decide⟩ (by decide) (tr_notSq_b32 ⟨27, by decide⟩ (by change (octets (transDig ⟨25, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨44, by decide⟩ ⟨25, by decide⟩ (by decide) (tr_notSq_len ⟨25, by decide⟩ (by change (octets (transDig ⟨24, by decide⟩) ++ tFrame_8).length > 35; rw [List.length_append, octets_len, tFrame_len_8]; decide)))).trans ?_
    refine (back_succ _ 5 2 25 24 22 (transDig ⟨24, by decide⟩) (transDig ⟨22, by decide⟩) _ _
      (framed_of_frame (transDig ⟨24, by decide⟩) 8 [0] tBody_8 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨44, by decide⟩ ⟨24, by decide⟩ (by decide) (tr_notSq_b32 ⟨24, by decide⟩ (by change (octets (transDig ⟨22, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨44, by decide⟩ ⟨22, by decide⟩ (by decide) (tr_notSq_len ⟨22, by decide⟩ (by change (octets (transDig ⟨21, by decide⟩) ++ tFrame_7).length > 35; rw [List.length_append, octets_len, tFrame_len_7]; decide)))).trans ?_
    refine (back_succ _ 5 1 22 21 19 (transDig ⟨21, by decide⟩) (transDig ⟨19, by decide⟩) _ _
      (framed_of_frame (transDig ⟨21, by decide⟩) 7 [0] tBody_7 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨44, by decide⟩ ⟨21, by decide⟩ (by decide) (tr_notSq_b32 ⟨21, by decide⟩ (by change (octets (transDig ⟨19, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨44, by decide⟩ ⟨19, by decide⟩ (by decide) (tr_notSq_len ⟨19, by decide⟩ (by change (octets (transDig ⟨18, by decide⟩) ++ tFrame_6).length > 35; rw [List.length_append, octets_len, tFrame_len_6]; decide)))).trans ?_
    refine (back_succ _ 5 0 19 18 16 (transDig ⟨18, by decide⟩) (transDig ⟨16, by decide⟩) _ _
      (framed_of_frame (transDig ⟨18, by decide⟩) 6 [0] tBody_6 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨44, by decide⟩ ⟨18, by decide⟩ (by decide) (tr_notSq_b32 ⟨18, by decide⟩ (by change (octets (transDig ⟨16, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨44, by decide⟩ ⟨16, by decide⟩ (by decide) (tr_notSq_len ⟨16, by decide⟩ (by change (octets (transDig ⟨15, by decide⟩) ++ tFrame_5).length > 35; rw [List.length_append, octets_len, tFrame_len_5]; decide)))).trans ?_
    exact back_zero_eq _ 16 _ (framed_of_frame (transDig ⟨15, by decide⟩) 5 [0] tBody_5 0 (by decide) rfl)
  · change Exchange.slot v2EquivF_comp 14 ((octets (transDig ⟨43, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 14 [1] 0 .equality ⟨9, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_47 :
    route v2EquivF_comp tr (⟨47, by decide⟩ : Fin 2535) =
      some ((⟨46, by decide⟩ : Fin 2535), ⟨.mu, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨47, by decide⟩ _ _ (tr_entry_trans ⟨47, by decide⟩) 46 15 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨47, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨46, by decide⟩) ++ [1]) 0) 0 8 = some (46, 15, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨46, by decide⟩) 46 15 0 7 _
      (tr_prod_before ⟨47, by decide⟩ ⟨46, by decide⟩ (by decide) (tr_notSq_len ⟨46, by decide⟩ (by change (octets (transDig ⟨45, by decide⟩) ++ tFrame_15).length > 35; rw [List.length_append, octets_len, tFrame_len_15]; decide)))
      (by change (octets (transDig ⟨45, by decide⟩) ++ tFrame_15).drop 32 ≠ [2]; unfold tFrame_15; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 15 _) (by change Exchange.row (octets (transDig ⟨45, by decide⟩) ++ tFrame_15) = 15; unfold tFrame_15; rw [List.append_assoc]; exact row_of_frame _ 15 (by decide) _) (framed_of_frame (transDig ⟨45, by decide⟩) 15 [0] tBody_15 0 (by decide) rfl) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 15 ((octets (transDig ⟨46, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 15 [1] 0 .mu ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_50 :
    route v2EquivF_comp tr (⟨50, by decide⟩ : Fin 2535) =
      some ((⟨49, by decide⟩ : Fin 2535), ⟨.eta, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨50, by decide⟩ _ _ (tr_entry_trans ⟨50, by decide⟩) 49 16 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨50, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨49, by decide⟩) ++ [1]) 0) 0 8 = some (49, 16, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨49, by decide⟩) 49 16 0 7 _
      (tr_prod_before ⟨50, by decide⟩ ⟨49, by decide⟩ (by decide) (tr_notSq_len ⟨49, by decide⟩ (by change (octets (transDig ⟨48, by decide⟩) ++ tFrame_16).length > 35; rw [List.length_append, octets_len, tFrame_len_16]; decide)))
      (by change (octets (transDig ⟨48, by decide⟩) ++ tFrame_16).drop 32 ≠ [2]; unfold tFrame_16; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 16 _) (by change Exchange.row (octets (transDig ⟨48, by decide⟩) ++ tFrame_16) = 16; unfold tFrame_16; rw [List.append_assoc]; exact row_of_frame _ 16 (by decide) _) (framed_of_frame (transDig ⟨48, by decide⟩) 16 [2] tBody_16 20 (by decide) (by unfold tBody_16; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 16 ((octets (transDig ⟨49, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 16 [1] 0 .eta ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_53 :
    route v2EquivF_comp tr (⟨53, by decide⟩ : Fin 2535) =
      some ((⟨52, by decide⟩ : Fin 2535), ⟨.masked, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨53, by decide⟩ _ _ (tr_entry_trans ⟨53, by decide⟩) 52 17 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨53, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨52, by decide⟩) ++ [1]) 0) 0 8 = some (52, 17, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨52, by decide⟩) 52 17 0 7 _
      (tr_prod_before ⟨53, by decide⟩ ⟨52, by decide⟩ (by decide) (tr_notSq_len ⟨52, by decide⟩ (by change (octets (transDig ⟨51, by decide⟩) ++ tFrame_17).length > 35; rw [List.length_append, octets_len, tFrame_len_17]; decide)))
      (by change (octets (transDig ⟨51, by decide⟩) ++ tFrame_17).drop 32 ≠ [2]; unfold tFrame_17; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 17 _) (by change Exchange.row (octets (transDig ⟨51, by decide⟩) ++ tFrame_17) = 17; unfold tFrame_17; rw [List.append_assoc]; exact row_of_frame _ 17 (by decide) _) (framed_of_frame (transDig ⟨51, by decide⟩) 17 [2] tBody_17 540 (by decide) (by unfold tBody_17; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 17 ((octets (transDig ⟨52, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 17 [1] 0 .masked ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_56 :
    route v2EquivF_comp tr (⟨56, by decide⟩ : Fin 2535) =
      some ((⟨55, by decide⟩ : Fin 2535), ⟨.masked, ⟨1, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨56, by decide⟩ _ _ (tr_entry_trans ⟨56, by decide⟩) 55 18 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨56, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨55, by decide⟩) ++ [1]) 0) 0 8 = some (55, 18, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨55, by decide⟩) 55 18 0 7 _
      (tr_prod_before ⟨56, by decide⟩ ⟨55, by decide⟩ (by decide) (tr_notSq_len ⟨55, by decide⟩ (by change (octets (transDig ⟨54, by decide⟩) ++ tFrame_18).length > 35; rw [List.length_append, octets_len, tFrame_len_18]; decide)))
      (by change (octets (transDig ⟨54, by decide⟩) ++ tFrame_18).drop 32 ≠ [2]; unfold tFrame_18; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 18 _) (by change Exchange.row (octets (transDig ⟨54, by decide⟩) ++ tFrame_18) = 18; unfold tFrame_18; rw [List.append_assoc]; exact row_of_frame _ 18 (by decide) _) (framed_of_frame (transDig ⟨54, by decide⟩) 18 [2] tBody_18 540 (by decide) (by unfold tBody_18; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 18 ((octets (transDig ⟨55, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 18 [1] 0 .masked ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_59 :
    route v2EquivF_comp tr (⟨59, by decide⟩ : Fin 2535) =
      some ((⟨58, by decide⟩ : Fin 2535), ⟨.masked, ⟨2, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨59, by decide⟩ _ _ (tr_entry_trans ⟨59, by decide⟩) 58 19 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨59, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨58, by decide⟩) ++ [1]) 0) 0 8 = some (58, 19, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨58, by decide⟩) 58 19 0 7 _
      (tr_prod_before ⟨59, by decide⟩ ⟨58, by decide⟩ (by decide) (tr_notSq_len ⟨58, by decide⟩ (by change (octets (transDig ⟨57, by decide⟩) ++ tFrame_19).length > 35; rw [List.length_append, octets_len, tFrame_len_19]; decide)))
      (by change (octets (transDig ⟨57, by decide⟩) ++ tFrame_19).drop 32 ≠ [2]; unfold tFrame_19; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 19 _) (by change Exchange.row (octets (transDig ⟨57, by decide⟩) ++ tFrame_19) = 19; unfold tFrame_19; rw [List.append_assoc]; exact row_of_frame _ 19 (by decide) _) (framed_of_frame (transDig ⟨57, by decide⟩) 19 [2] tBody_19 540 (by decide) (by unfold tBody_19; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 19 ((octets (transDig ⟨58, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 19 [1] 0 .masked ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_62 :
    route v2EquivF_comp tr (⟨62, by decide⟩ : Fin 2535) =
      some ((⟨61, by decide⟩ : Fin 2535), ⟨.masked, ⟨3, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨62, by decide⟩ _ _ (tr_entry_trans ⟨62, by decide⟩) 61 20 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨62, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨61, by decide⟩) ++ [1]) 0) 0 8 = some (61, 20, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨61, by decide⟩) 61 20 0 7 _
      (tr_prod_before ⟨62, by decide⟩ ⟨61, by decide⟩ (by decide) (tr_notSq_len ⟨61, by decide⟩ (by change (octets (transDig ⟨60, by decide⟩) ++ tFrame_20).length > 35; rw [List.length_append, octets_len, tFrame_len_20]; decide)))
      (by change (octets (transDig ⟨60, by decide⟩) ++ tFrame_20).drop 32 ≠ [2]; unfold tFrame_20; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 20 _) (by change Exchange.row (octets (transDig ⟨60, by decide⟩) ++ tFrame_20) = 20; unfold tFrame_20; rw [List.append_assoc]; exact row_of_frame _ 20 (by decide) _) (framed_of_frame (transDig ⟨60, by decide⟩) 20 [2] tBody_20 540 (by decide) (by unfold tBody_20; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 20 ((octets (transDig ⟨61, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 20 [1] 0 .masked ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_65 :
    route v2EquivF_comp tr (⟨65, by decide⟩ : Fin 2535) =
      some ((⟨64, by decide⟩ : Fin 2535), ⟨.masked, ⟨4, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨65, by decide⟩ _ _ (tr_entry_trans ⟨65, by decide⟩) 64 21 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨65, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨64, by decide⟩) ++ [1]) 0) 0 8 = some (64, 21, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨64, by decide⟩) 64 21 0 7 _
      (tr_prod_before ⟨65, by decide⟩ ⟨64, by decide⟩ (by decide) (tr_notSq_len ⟨64, by decide⟩ (by change (octets (transDig ⟨63, by decide⟩) ++ tFrame_21).length > 35; rw [List.length_append, octets_len, tFrame_len_21]; decide)))
      (by change (octets (transDig ⟨63, by decide⟩) ++ tFrame_21).drop 32 ≠ [2]; unfold tFrame_21; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 21 _) (by change Exchange.row (octets (transDig ⟨63, by decide⟩) ++ tFrame_21) = 21; unfold tFrame_21; rw [List.append_assoc]; exact row_of_frame _ 21 (by decide) _) (framed_of_frame (transDig ⟨63, by decide⟩) 21 [2] tBody_21 540 (by decide) (by unfold tBody_21; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 21 ((octets (transDig ⟨64, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 21 [1] 0 .masked ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_68 :
    route v2EquivF_comp tr (⟨68, by decide⟩ : Fin 2535) =
      some ((⟨67, by decide⟩ : Fin 2535), ⟨.masked, ⟨5, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨68, by decide⟩ _ _ (tr_entry_trans ⟨68, by decide⟩) 67 22 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨68, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨67, by decide⟩) ++ [1]) 0) 0 8 = some (67, 22, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨67, by decide⟩) 67 22 0 7 _
      (tr_prod_before ⟨68, by decide⟩ ⟨67, by decide⟩ (by decide) (tr_notSq_len ⟨67, by decide⟩ (by change (octets (transDig ⟨66, by decide⟩) ++ tFrame_22).length > 35; rw [List.length_append, octets_len, tFrame_len_22]; decide)))
      (by change (octets (transDig ⟨66, by decide⟩) ++ tFrame_22).drop 32 ≠ [2]; unfold tFrame_22; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 22 _) (by change Exchange.row (octets (transDig ⟨66, by decide⟩) ++ tFrame_22) = 22; unfold tFrame_22; rw [List.append_assoc]; exact row_of_frame _ 22 (by decide) _) (framed_of_frame (transDig ⟨66, by decide⟩) 22 [2] tBody_22 540 (by decide) (by unfold tBody_22; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 22 ((octets (transDig ⟨67, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 22 [1] 0 .masked ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_71 :
    route v2EquivF_comp tr (⟨71, by decide⟩ : Fin 2535) =
      some ((⟨70, by decide⟩ : Fin 2535), ⟨.masked, ⟨6, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨71, by decide⟩ _ _ (tr_entry_trans ⟨71, by decide⟩) 70 23 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨71, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨70, by decide⟩) ++ [1]) 0) 0 8 = some (70, 23, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨70, by decide⟩) 70 23 0 7 _
      (tr_prod_before ⟨71, by decide⟩ ⟨70, by decide⟩ (by decide) (tr_notSq_len ⟨70, by decide⟩ (by change (octets (transDig ⟨69, by decide⟩) ++ tFrame_23).length > 35; rw [List.length_append, octets_len, tFrame_len_23]; decide)))
      (by change (octets (transDig ⟨69, by decide⟩) ++ tFrame_23).drop 32 ≠ [2]; unfold tFrame_23; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 23 _) (by change Exchange.row (octets (transDig ⟨69, by decide⟩) ++ tFrame_23) = 23; unfold tFrame_23; rw [List.append_assoc]; exact row_of_frame _ 23 (by decide) _) (framed_of_frame (transDig ⟨69, by decide⟩) 23 [2] tBody_23 540 (by decide) (by unfold tBody_23; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 23 ((octets (transDig ⟨70, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 23 [1] 0 .masked ⟨6, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_74 :
    route v2EquivF_comp tr (⟨74, by decide⟩ : Fin 2535) =
      some ((⟨73, by decide⟩ : Fin 2535), ⟨.masked, ⟨7, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨74, by decide⟩ _ _ (tr_entry_trans ⟨74, by decide⟩) 73 24 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨74, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨73, by decide⟩) ++ [1]) 0) 0 8 = some (73, 24, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨73, by decide⟩) 73 24 0 7 _
      (tr_prod_before ⟨74, by decide⟩ ⟨73, by decide⟩ (by decide) (tr_notSq_len ⟨73, by decide⟩ (by change (octets (transDig ⟨72, by decide⟩) ++ tFrame_24).length > 35; rw [List.length_append, octets_len, tFrame_len_24]; decide)))
      (by change (octets (transDig ⟨72, by decide⟩) ++ tFrame_24).drop 32 ≠ [2]; unfold tFrame_24; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 24 _) (by change Exchange.row (octets (transDig ⟨72, by decide⟩) ++ tFrame_24) = 24; unfold tFrame_24; rw [List.append_assoc]; exact row_of_frame _ 24 (by decide) _) (framed_of_frame (transDig ⟨72, by decide⟩) 24 [2] tBody_24 540 (by decide) (by unfold tBody_24; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 24 ((octets (transDig ⟨73, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 24 [1] 0 .masked ⟨7, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_77 :
    route v2EquivF_comp tr (⟨77, by decide⟩ : Fin 2535) =
      some ((⟨76, by decide⟩ : Fin 2535), ⟨.masked, ⟨8, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨77, by decide⟩ _ _ (tr_entry_trans ⟨77, by decide⟩) 76 25 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨77, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨76, by decide⟩) ++ [1]) 0) 0 8 = some (76, 25, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨76, by decide⟩) 76 25 0 7 _
      (tr_prod_before ⟨77, by decide⟩ ⟨76, by decide⟩ (by decide) (tr_notSq_len ⟨76, by decide⟩ (by change (octets (transDig ⟨75, by decide⟩) ++ tFrame_25).length > 35; rw [List.length_append, octets_len, tFrame_len_25]; decide)))
      (by change (octets (transDig ⟨75, by decide⟩) ++ tFrame_25).drop 32 ≠ [2]; unfold tFrame_25; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 25 _) (by change Exchange.row (octets (transDig ⟨75, by decide⟩) ++ tFrame_25) = 25; unfold tFrame_25; rw [List.append_assoc]; exact row_of_frame _ 25 (by decide) _) (framed_of_frame (transDig ⟨75, by decide⟩) 25 [2] tBody_25 540 (by decide) (by unfold tBody_25; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 25 ((octets (transDig ⟨76, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 25 [1] 0 .masked ⟨8, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_80 :
    route v2EquivF_comp tr (⟨80, by decide⟩ : Fin 2535) =
      some ((⟨79, by decide⟩ : Fin 2535), ⟨.masked, ⟨9, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨80, by decide⟩ _ _ (tr_entry_trans ⟨80, by decide⟩) 79 26 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨80, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨79, by decide⟩) ++ [1]) 0) 0 8 = some (79, 26, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨79, by decide⟩) 79 26 0 7 _
      (tr_prod_before ⟨80, by decide⟩ ⟨79, by decide⟩ (by decide) (tr_notSq_len ⟨79, by decide⟩ (by change (octets (transDig ⟨78, by decide⟩) ++ tFrame_26).length > 35; rw [List.length_append, octets_len, tFrame_len_26]; decide)))
      (by change (octets (transDig ⟨78, by decide⟩) ++ tFrame_26).drop 32 ≠ [2]; unfold tFrame_26; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 26 _) (by change Exchange.row (octets (transDig ⟨78, by decide⟩) ++ tFrame_26) = 26; unfold tFrame_26; rw [List.append_assoc]; exact row_of_frame _ 26 (by decide) _) (framed_of_frame (transDig ⟨78, by decide⟩) 26 [2] tBody_26 540 (by decide) (by unfold tBody_26; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 26 ((octets (transDig ⟨79, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 26 [1] 0 .masked ⟨9, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_83 :
    route v2EquivF_comp tr (⟨83, by decide⟩ : Fin 2535) =
      some ((⟨82, by decide⟩ : Fin 2535), ⟨.ood, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨83, by decide⟩ _ _ (tr_entry_trans ⟨83, by decide⟩) 82 27 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨83, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨82, by decide⟩) ++ [1, 0, 0]) 0) 0 8 = some (82, 27, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨82, by decide⟩) 82 27 0 7 _
      (tr_prod_before ⟨83, by decide⟩ ⟨82, by decide⟩ (by decide) (tr_notSq_len ⟨82, by decide⟩ (by change (octets (transDig ⟨81, by decide⟩) ++ tFrame_27).length > 35; rw [List.length_append, octets_len, tFrame_len_27]; decide)))
      (by change (octets (transDig ⟨81, by decide⟩) ++ tFrame_27).drop 32 ≠ [2]; unfold tFrame_27; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 27 _) (by change Exchange.row (octets (transDig ⟨81, by decide⟩) ++ tFrame_27) = 27; unfold tFrame_27; rw [List.append_assoc]; exact row_of_frame _ 27 (by decide) _) (framed_of_frame (transDig ⟨81, by decide⟩) 27 [3] tBody_27 2400 (by decide) (by unfold tBody_27; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 27 ((octets (transDig ⟨82, by decide⟩) ++ [1, 0, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 27 [1, 0, 0] 0 .ood ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_84 :
    route v2EquivF_comp tr (⟨84, by decide⟩ : Fin 2535) =
      some ((⟨82, by decide⟩ : Fin 2535), ⟨.ood, ⟨1, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨84, by decide⟩ _ _ (tr_entry_trans ⟨84, by decide⟩) 82 27 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨84, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨82, by decide⟩) ++ [1, 1, 0]) 0) 0 8 = some (82, 27, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨82, by decide⟩) 82 27 0 7 _
      (tr_prod_before ⟨84, by decide⟩ ⟨82, by decide⟩ (by decide) (tr_notSq_len ⟨82, by decide⟩ (by change (octets (transDig ⟨81, by decide⟩) ++ tFrame_27).length > 35; rw [List.length_append, octets_len, tFrame_len_27]; decide)))
      (by change (octets (transDig ⟨81, by decide⟩) ++ tFrame_27).drop 32 ≠ [2]; unfold tFrame_27; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 27 _) (by change Exchange.row (octets (transDig ⟨81, by decide⟩) ++ tFrame_27) = 27; unfold tFrame_27; rw [List.append_assoc]; exact row_of_frame _ 27 (by decide) _) (framed_of_frame (transDig ⟨81, by decide⟩) 27 [3] tBody_27 2400 (by decide) (by unfold tBody_27; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 27 ((octets (transDig ⟨82, by decide⟩) ++ [1, 1, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 27 [1, 1, 0] 0 .ood ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_85 :
    route v2EquivF_comp tr (⟨85, by decide⟩ : Fin 2535) =
      some ((⟨82, by decide⟩ : Fin 2535), ⟨.ood, ⟨2, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨85, by decide⟩ _ _ (tr_entry_trans ⟨85, by decide⟩) 82 27 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨85, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨82, by decide⟩) ++ [1, 2, 0]) 0) 0 8 = some (82, 27, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨82, by decide⟩) 82 27 0 7 _
      (tr_prod_before ⟨85, by decide⟩ ⟨82, by decide⟩ (by decide) (tr_notSq_len ⟨82, by decide⟩ (by change (octets (transDig ⟨81, by decide⟩) ++ tFrame_27).length > 35; rw [List.length_append, octets_len, tFrame_len_27]; decide)))
      (by change (octets (transDig ⟨81, by decide⟩) ++ tFrame_27).drop 32 ≠ [2]; unfold tFrame_27; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 27 _) (by change Exchange.row (octets (transDig ⟨81, by decide⟩) ++ tFrame_27) = 27; unfold tFrame_27; rw [List.append_assoc]; exact row_of_frame _ 27 (by decide) _) (framed_of_frame (transDig ⟨81, by decide⟩) 27 [3] tBody_27 2400 (by decide) (by unfold tBody_27; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 27 ((octets (transDig ⟨82, by decide⟩) ++ [1, 2, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 27 [1, 2, 0] 0 .ood ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_89 :
    route v2EquivF_comp tr (⟨89, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨89, by decide⟩ _ _ (tr_entry_trans ⟨89, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨89, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 1, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨89, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 1, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 1, 0] 0 .affineBatch ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_90 :
    route v2EquivF_comp tr (⟨90, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨1, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨90, by decide⟩ _ _ (tr_entry_trans ⟨90, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨90, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 1, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨90, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 1, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 1, 1] 0 .affineBatch ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_91 :
    route v2EquivF_comp tr (⟨91, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨2, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨91, by decide⟩ _ _ (tr_entry_trans ⟨91, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨91, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 2, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨91, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 2, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 2, 0] 0 .affineBatch ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_92 :
    route v2EquivF_comp tr (⟨92, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨3, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨92, by decide⟩ _ _ (tr_entry_trans ⟨92, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨92, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 2, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨92, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 2, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 2, 1] 0 .affineBatch ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_93 :
    route v2EquivF_comp tr (⟨93, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨4, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨93, by decide⟩ _ _ (tr_entry_trans ⟨93, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨93, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 3, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨93, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 3, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 3, 0] 0 .affineBatch ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_94 :
    route v2EquivF_comp tr (⟨94, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨5, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨94, by decide⟩ _ _ (tr_entry_trans ⟨94, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨94, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 3, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨94, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 3, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 3, 1] 0 .affineBatch ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_95 :
    route v2EquivF_comp tr (⟨95, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨6, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨95, by decide⟩ _ _ (tr_entry_trans ⟨95, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨95, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 4, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨95, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 4, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 4, 0] 0 .affineBatch ⟨6, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_96 :
    route v2EquivF_comp tr (⟨96, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨7, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨96, by decide⟩ _ _ (tr_entry_trans ⟨96, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨96, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 4, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨96, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 4, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 4, 1] 0 .affineBatch ⟨7, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_97 :
    route v2EquivF_comp tr (⟨97, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨8, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨97, by decide⟩ _ _ (tr_entry_trans ⟨97, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨97, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 5, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨97, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 5, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 5, 0] 0 .affineBatch ⟨8, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_98 :
    route v2EquivF_comp tr (⟨98, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨9, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨98, by decide⟩ _ _ (tr_entry_trans ⟨98, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨98, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 5, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨98, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 5, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 5, 1] 0 .affineBatch ⟨9, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_99 :
    route v2EquivF_comp tr (⟨99, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨10, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨99, by decide⟩ _ _ (tr_entry_trans ⟨99, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨99, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 6, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨99, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 6, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 6, 0] 0 .affineBatch ⟨10, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_100 :
    route v2EquivF_comp tr (⟨100, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨11, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨100, by decide⟩ _ _ (tr_entry_trans ⟨100, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨100, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 6, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨100, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 6, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 6, 1] 0 .affineBatch ⟨11, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_101 :
    route v2EquivF_comp tr (⟨101, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨12, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨101, by decide⟩ _ _ (tr_entry_trans ⟨101, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨101, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 7, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨101, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 7, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 7, 0] 0 .affineBatch ⟨12, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_102 :
    route v2EquivF_comp tr (⟨102, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨13, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨102, by decide⟩ _ _ (tr_entry_trans ⟨102, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨102, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 7, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨102, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 7, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 7, 1] 0 .affineBatch ⟨13, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_103 :
    route v2EquivF_comp tr (⟨103, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨14, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨103, by decide⟩ _ _ (tr_entry_trans ⟨103, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨103, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 8, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨103, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 8, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 8, 0] 0 .affineBatch ⟨14, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_104 :
    route v2EquivF_comp tr (⟨104, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨15, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨104, by decide⟩ _ _ (tr_entry_trans ⟨104, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨104, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 8, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨104, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 8, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 8, 1] 0 .affineBatch ⟨15, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_105 :
    route v2EquivF_comp tr (⟨105, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨16, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨105, by decide⟩ _ _ (tr_entry_trans ⟨105, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨105, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 9, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨105, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 9, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 9, 0] 0 .affineBatch ⟨16, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_106 :
    route v2EquivF_comp tr (⟨106, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨17, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨106, by decide⟩ _ _ (tr_entry_trans ⟨106, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨106, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 9, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨106, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 9, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 9, 1] 0 .affineBatch ⟨17, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_107 :
    route v2EquivF_comp tr (⟨107, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨18, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨107, by decide⟩ _ _ (tr_entry_trans ⟨107, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨107, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 10, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨107, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 10, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 10, 0] 0 .affineBatch ⟨18, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_108 :
    route v2EquivF_comp tr (⟨108, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨19, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨108, by decide⟩ _ _ (tr_entry_trans ⟨108, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨108, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 10, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨108, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 10, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 10, 1] 0 .affineBatch ⟨19, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_109 :
    route v2EquivF_comp tr (⟨109, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨20, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨109, by decide⟩ _ _ (tr_entry_trans ⟨109, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨109, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 11, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨109, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 11, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 11, 0] 0 .affineBatch ⟨20, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_110 :
    route v2EquivF_comp tr (⟨110, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨21, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨110, by decide⟩ _ _ (tr_entry_trans ⟨110, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨110, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 11, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨110, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 11, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 11, 1] 0 .affineBatch ⟨21, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_111 :
    route v2EquivF_comp tr (⟨111, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨22, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨111, by decide⟩ _ _ (tr_entry_trans ⟨111, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨111, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 12, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨111, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 12, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 12, 0] 0 .affineBatch ⟨22, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_112 :
    route v2EquivF_comp tr (⟨112, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨23, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨112, by decide⟩ _ _ (tr_entry_trans ⟨112, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨112, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 12, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨112, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 12, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 12, 1] 0 .affineBatch ⟨23, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_113 :
    route v2EquivF_comp tr (⟨113, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨24, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨113, by decide⟩ _ _ (tr_entry_trans ⟨113, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨113, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 13, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨113, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 13, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 13, 0] 0 .affineBatch ⟨24, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_114 :
    route v2EquivF_comp tr (⟨114, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨25, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨114, by decide⟩ _ _ (tr_entry_trans ⟨114, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨114, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 13, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨114, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 13, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 13, 1] 0 .affineBatch ⟨25, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_115 :
    route v2EquivF_comp tr (⟨115, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨26, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨115, by decide⟩ _ _ (tr_entry_trans ⟨115, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨115, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 14, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨115, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 14, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 14, 0] 0 .affineBatch ⟨26, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_116 :
    route v2EquivF_comp tr (⟨116, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨27, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨116, by decide⟩ _ _ (tr_entry_trans ⟨116, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨116, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 14, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨116, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 14, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 14, 1] 0 .affineBatch ⟨27, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_117 :
    route v2EquivF_comp tr (⟨117, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨28, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨117, by decide⟩ _ _ (tr_entry_trans ⟨117, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨117, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 15, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨117, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 15, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 15, 0] 0 .affineBatch ⟨28, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_118 :
    route v2EquivF_comp tr (⟨118, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨29, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨118, by decide⟩ _ _ (tr_entry_trans ⟨118, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨118, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 15, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨118, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 15, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 15, 1] 0 .affineBatch ⟨29, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_119 :
    route v2EquivF_comp tr (⟨119, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨30, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨119, by decide⟩ _ _ (tr_entry_trans ⟨119, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨119, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 16, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨119, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 16, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 16, 0] 0 .affineBatch ⟨30, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_120 :
    route v2EquivF_comp tr (⟨120, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨31, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨120, by decide⟩ _ _ (tr_entry_trans ⟨120, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨120, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 16, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨120, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 16, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 16, 1] 0 .affineBatch ⟨31, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_121 :
    route v2EquivF_comp tr (⟨121, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨32, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨121, by decide⟩ _ _ (tr_entry_trans ⟨121, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨121, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 17, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨121, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 17, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 17, 0] 0 .affineBatch ⟨32, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_122 :
    route v2EquivF_comp tr (⟨122, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨33, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨122, by decide⟩ _ _ (tr_entry_trans ⟨122, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨122, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 17, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨122, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 17, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 17, 1] 0 .affineBatch ⟨33, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_123 :
    route v2EquivF_comp tr (⟨123, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨34, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨123, by decide⟩ _ _ (tr_entry_trans ⟨123, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨123, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 18, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨123, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 18, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 18, 0] 0 .affineBatch ⟨34, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_124 :
    route v2EquivF_comp tr (⟨124, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨35, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨124, by decide⟩ _ _ (tr_entry_trans ⟨124, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨124, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 18, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨124, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 18, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 18, 1] 0 .affineBatch ⟨35, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_125 :
    route v2EquivF_comp tr (⟨125, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨36, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨125, by decide⟩ _ _ (tr_entry_trans ⟨125, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨125, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 19, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨125, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 19, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 19, 0] 0 .affineBatch ⟨36, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_126 :
    route v2EquivF_comp tr (⟨126, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨37, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨126, by decide⟩ _ _ (tr_entry_trans ⟨126, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨126, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 19, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨126, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 19, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 19, 1] 0 .affineBatch ⟨37, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_127 :
    route v2EquivF_comp tr (⟨127, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨38, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨127, by decide⟩ _ _ (tr_entry_trans ⟨127, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨127, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 20, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨127, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 20, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 20, 0] 0 .affineBatch ⟨38, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_128 :
    route v2EquivF_comp tr (⟨128, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨39, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨128, by decide⟩ _ _ (tr_entry_trans ⟨128, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨128, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 20, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨128, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 20, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 20, 1] 0 .affineBatch ⟨39, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_129 :
    route v2EquivF_comp tr (⟨129, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨40, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨129, by decide⟩ _ _ (tr_entry_trans ⟨129, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨129, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 21, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨129, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 21, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 21, 0] 0 .affineBatch ⟨40, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_130 :
    route v2EquivF_comp tr (⟨130, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨41, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨130, by decide⟩ _ _ (tr_entry_trans ⟨130, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨130, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 21, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨130, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 21, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 21, 1] 0 .affineBatch ⟨41, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_131 :
    route v2EquivF_comp tr (⟨131, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨42, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨131, by decide⟩ _ _ (tr_entry_trans ⟨131, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨131, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 22, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨131, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 22, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 22, 0] 0 .affineBatch ⟨42, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_132 :
    route v2EquivF_comp tr (⟨132, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨43, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨132, by decide⟩ _ _ (tr_entry_trans ⟨132, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨132, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 22, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨132, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 22, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 22, 1] 0 .affineBatch ⟨43, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_133 :
    route v2EquivF_comp tr (⟨133, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨44, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨133, by decide⟩ _ _ (tr_entry_trans ⟨133, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨133, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 23, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨133, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 23, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 23, 0] 0 .affineBatch ⟨44, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_134 :
    route v2EquivF_comp tr (⟨134, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨45, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨134, by decide⟩ _ _ (tr_entry_trans ⟨134, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨134, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 23, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨134, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 23, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 23, 1] 0 .affineBatch ⟨45, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_135 :
    route v2EquivF_comp tr (⟨135, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨46, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨135, by decide⟩ _ _ (tr_entry_trans ⟨135, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨135, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 24, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨135, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 24, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 24, 0] 0 .affineBatch ⟨46, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_136 :
    route v2EquivF_comp tr (⟨136, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨47, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨136, by decide⟩ _ _ (tr_entry_trans ⟨136, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨136, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 24, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨136, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 24, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 24, 1] 0 .affineBatch ⟨47, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_137 :
    route v2EquivF_comp tr (⟨137, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨48, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨137, by decide⟩ _ _ (tr_entry_trans ⟨137, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨137, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 25, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨137, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 25, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 25, 0] 0 .affineBatch ⟨48, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_138 :
    route v2EquivF_comp tr (⟨138, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨49, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨138, by decide⟩ _ _ (tr_entry_trans ⟨138, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨138, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 25, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨138, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 25, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 25, 1] 0 .affineBatch ⟨49, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_139 :
    route v2EquivF_comp tr (⟨139, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨50, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨139, by decide⟩ _ _ (tr_entry_trans ⟨139, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨139, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 26, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨139, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 26, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 26, 0] 0 .affineBatch ⟨50, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_140 :
    route v2EquivF_comp tr (⟨140, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨51, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨140, by decide⟩ _ _ (tr_entry_trans ⟨140, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨140, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 26, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨140, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 26, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 26, 1] 0 .affineBatch ⟨51, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_141 :
    route v2EquivF_comp tr (⟨141, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨52, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨141, by decide⟩ _ _ (tr_entry_trans ⟨141, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨141, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 27, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨141, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 27, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 27, 0] 0 .affineBatch ⟨52, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_142 :
    route v2EquivF_comp tr (⟨142, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨53, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨142, by decide⟩ _ _ (tr_entry_trans ⟨142, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨142, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 27, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨142, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 27, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 27, 1] 0 .affineBatch ⟨53, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_143 :
    route v2EquivF_comp tr (⟨143, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨54, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨143, by decide⟩ _ _ (tr_entry_trans ⟨143, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨143, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 28, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨143, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 28, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 28, 0] 0 .affineBatch ⟨54, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_144 :
    route v2EquivF_comp tr (⟨144, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨55, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨144, by decide⟩ _ _ (tr_entry_trans ⟨144, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨144, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 28, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨144, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 28, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 28, 1] 0 .affineBatch ⟨55, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_145 :
    route v2EquivF_comp tr (⟨145, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨56, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨145, by decide⟩ _ _ (tr_entry_trans ⟨145, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨145, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 29, 0]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨145, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 29, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 29, 0] 0 .affineBatch ⟨56, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_146 :
    route v2EquivF_comp tr (⟨146, by decide⟩ : Fin 2535) =
      some ((⟨88, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨57, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨146, by decide⟩ _ _ (tr_entry_trans ⟨146, by decide⟩) 88 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨146, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨88, by decide⟩) ++ [1, 29, 1]) 0) 0 8 = some (88, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨88, by decide⟩) 88 30 0 7 _
      (tr_prod_before ⟨146, by decide⟩ ⟨88, by decide⟩ (by decide) (tr_notSq_len ⟨88, by decide⟩ (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide)))
      (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).drop 32 ≠ [2]; unfold tFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨87, by decide⟩) ++ tFrame_30) = 30; unfold tFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800 (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨88, by decide⟩) ++ [1, 29, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 29, 1] 0 .affineBatch ⟨57, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_149 :
    route v2EquivF_comp tr (⟨149, by decide⟩ : Fin 2535) =
      some ((⟨148, by decide⟩ : Fin 2535), ⟨.kappa, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨149, by decide⟩ _ _ (tr_entry_trans ⟨149, by decide⟩) 148 31 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨149, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨148, by decide⟩) ++ [1]) 0) 0 8 = some (148, 31, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨148, by decide⟩) 148 31 0 7 _
      (tr_prod_before ⟨149, by decide⟩ ⟨148, by decide⟩ (by decide) (tr_notSq_len ⟨148, by decide⟩ (by change (octets (transDig ⟨147, by decide⟩) ++ tFrame_31).length > 35; rw [List.length_append, octets_len, tFrame_len_31]; decide)))
      (by change (octets (transDig ⟨147, by decide⟩) ++ tFrame_31).drop 32 ≠ [2]; unfold tFrame_31; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 31 _) (by change Exchange.row (octets (transDig ⟨147, by decide⟩) ++ tFrame_31) = 31; unfold tFrame_31; rw [List.append_assoc]; exact row_of_frame _ 31 (by decide) _) (framed_of_frame (transDig ⟨147, by decide⟩) 31 [] tBody_31 40 (by decide) (by unfold tBody_31; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 31 ((octets (transDig ⟨148, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 31 [1] 0 .kappa ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_152 :
    route v2EquivF_comp tr (⟨152, by decide⟩ : Fin 2535) =
      some ((⟨151, by decide⟩ : Fin 2535), ⟨.fold₀, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨152, by decide⟩ _ _ (tr_entry_trans ⟨152, by decide⟩) 151 32 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨152, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨151, by decide⟩) ++ [1, 0]) 0) 0 8 = some (151, 32, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨151, by decide⟩) 151 32 0 7 _
      (tr_prod_before ⟨152, by decide⟩ ⟨151, by decide⟩ (by decide) (tr_notSq_len ⟨151, by decide⟩ (by change (octets (transDig ⟨150, by decide⟩) ++ tFrame_32).length > 35; rw [List.length_append, octets_len, tFrame_len_32]; decide)))
      (by change (octets (transDig ⟨150, by decide⟩) ++ tFrame_32).drop 32 ≠ [2]; unfold tFrame_32; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 32 _) (by change Exchange.row (octets (transDig ⟨150, by decide⟩) ++ tFrame_32) = 32; unfold tFrame_32; rw [List.append_assoc]; exact row_of_frame _ 32 (by decide) _) (framed_of_frame (transDig ⟨150, by decide⟩) 32 [] tBody_32 240 (by decide) (by unfold tBody_32; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 32 ((octets (transDig ⟨151, by decide⟩) ++ [1, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 32 [1, 0] 0 .fold₀ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_153 :
    route v2EquivF_comp tr (⟨153, by decide⟩ : Fin 2535) =
      some ((⟨151, by decide⟩ : Fin 2535), ⟨.fold₀, ⟨1, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨153, by decide⟩ _ _ (tr_entry_trans ⟨153, by decide⟩) 151 32 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨153, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨151, by decide⟩) ++ [1, 1]) 0) 0 8 = some (151, 32, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨151, by decide⟩) 151 32 0 7 _
      (tr_prod_before ⟨153, by decide⟩ ⟨151, by decide⟩ (by decide) (tr_notSq_len ⟨151, by decide⟩ (by change (octets (transDig ⟨150, by decide⟩) ++ tFrame_32).length > 35; rw [List.length_append, octets_len, tFrame_len_32]; decide)))
      (by change (octets (transDig ⟨150, by decide⟩) ++ tFrame_32).drop 32 ≠ [2]; unfold tFrame_32; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 32 _) (by change Exchange.row (octets (transDig ⟨150, by decide⟩) ++ tFrame_32) = 32; unfold tFrame_32; rw [List.append_assoc]; exact row_of_frame _ 32 (by decide) _) (framed_of_frame (transDig ⟨150, by decide⟩) 32 [] tBody_32 240 (by decide) (by unfold tBody_32; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 32 ((octets (transDig ⟨151, by decide⟩) ++ [1, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 32 [1, 1] 0 .fold₀ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_156 :
    route v2EquivF_comp tr (⟨156, by decide⟩ : Fin 2535) =
      some ((⟨155, by decide⟩ : Fin 2535), ⟨.fold₁, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨156, by decide⟩ _ _ (tr_entry_trans ⟨156, by decide⟩) 155 33 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨156, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨155, by decide⟩) ++ [1, 0]) 0) 0 8 = some (155, 33, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨155, by decide⟩) 155 33 0 7 _
      (tr_prod_before ⟨156, by decide⟩ ⟨155, by decide⟩ (by decide) (tr_notSq_len ⟨155, by decide⟩ (by change (octets (transDig ⟨154, by decide⟩) ++ tFrame_33).length > 35; rw [List.length_append, octets_len, tFrame_len_33]; decide)))
      (by change (octets (transDig ⟨154, by decide⟩) ++ tFrame_33).drop 32 ≠ [2]; unfold tFrame_33; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 33 _) (by change Exchange.row (octets (transDig ⟨154, by decide⟩) ++ tFrame_33) = 33; unfold tFrame_33; rw [List.append_assoc]; exact row_of_frame _ 33 (by decide) _) (framed_of_frame (transDig ⟨154, by decide⟩) 33 [] tBody_33 272 (by decide) (by unfold tBody_33; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 33 ((octets (transDig ⟨155, by decide⟩) ++ [1, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 33 [1, 0] 0 .fold₁ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_157 :
    route v2EquivF_comp tr (⟨157, by decide⟩ : Fin 2535) =
      some ((⟨155, by decide⟩ : Fin 2535), ⟨.fold₁, ⟨1, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨157, by decide⟩ _ _ (tr_entry_trans ⟨157, by decide⟩) 155 33 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨157, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨155, by decide⟩) ++ [1, 1]) 0) 0 8 = some (155, 33, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨155, by decide⟩) 155 33 0 7 _
      (tr_prod_before ⟨157, by decide⟩ ⟨155, by decide⟩ (by decide) (tr_notSq_len ⟨155, by decide⟩ (by change (octets (transDig ⟨154, by decide⟩) ++ tFrame_33).length > 35; rw [List.length_append, octets_len, tFrame_len_33]; decide)))
      (by change (octets (transDig ⟨154, by decide⟩) ++ tFrame_33).drop 32 ≠ [2]; unfold tFrame_33; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 33 _) (by change Exchange.row (octets (transDig ⟨154, by decide⟩) ++ tFrame_33) = 33; unfold tFrame_33; rw [List.append_assoc]; exact row_of_frame _ 33 (by decide) _) (framed_of_frame (transDig ⟨154, by decide⟩) 33 [] tBody_33 272 (by decide) (by unfold tBody_33; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 33 ((octets (transDig ⟨155, by decide⟩) ++ [1, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 33 [1, 1] 0 .fold₁ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_160 :
    route v2EquivF_comp tr (⟨160, by decide⟩ : Fin 2535) =
      some ((⟨159, by decide⟩ : Fin 2535), ⟨.queries, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨160, by decide⟩ _ _ (tr_entry_trans ⟨160, by decide⟩) 159 34 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨160, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨159, by decide⟩) ++ [1]) 0) 0 8 = some (159, 34, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨159, by decide⟩) 159 34 0 7 _
      (tr_prod_before ⟨160, by decide⟩ ⟨159, by decide⟩ (by decide) (tr_notSq_len ⟨159, by decide⟩ (by change (octets (transDig ⟨158, by decide⟩) ++ tFrame_34).length > 35; rw [List.length_append, octets_len, tFrame_len_34]; decide)))
      (by change (octets (transDig ⟨158, by decide⟩) ++ tFrame_34).drop 32 ≠ [2]; unfold tFrame_34; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 34 _) (by change Exchange.row (octets (transDig ⟨158, by decide⟩) ++ tFrame_34) = 34; unfold tFrame_34; rw [List.append_assoc]; exact row_of_frame _ 34 (by decide) _) (framed_of_frame (transDig ⟨158, by decide⟩) 34 [] tBody_34 2560 (by decide) (by unfold tBody_34; simp [D1Inst.T.Sized.size])) (Or.inr rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 34 ((octets (transDig ⟨159, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 34 [1] 0 .queries ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_162 :
    route v2EquivF_comp tr (⟨162, by decide⟩ : Fin 2535) =
      some ((⟨159, by decide⟩ : Fin 2535), ⟨.queries, ⟨0, by decide⟩, ⟨1, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨162, by decide⟩ _ _ (tr_entry_trans ⟨162, by decide⟩) 159 34 1 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨162, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨161, by decide⟩) ++ [1]) 0) 0 8 = some (159, 34, 1)
    rw [digest_octets_append]
    refine (locate_step_adv _ (transDig ⟨161, by decide⟩) (transDig ⟨159, by decide⟩) 161 0 7
      (tr_prod_before ⟨162, by decide⟩ ⟨161, by decide⟩ (by decide) (tr_notSq_b32 ⟨161, by decide⟩ (by change (octets (transDig ⟨159, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))).trans ?_
    exact locate_stop_direct _ (transDig ⟨159, by decide⟩) 159 34 1 6 _
      (tr_prod_before ⟨162, by decide⟩ ⟨159, by decide⟩ (by decide) (tr_notSq_len ⟨159, by decide⟩ (by change (octets (transDig ⟨158, by decide⟩) ++ tFrame_34).length > 35; rw [List.length_append, octets_len, tFrame_len_34]; decide)))
      (by change (octets (transDig ⟨158, by decide⟩) ++ tFrame_34).drop 32 ≠ [2]; unfold tFrame_34; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 34 _) (by change Exchange.row (octets (transDig ⟨158, by decide⟩) ++ tFrame_34) = 34; unfold tFrame_34; rw [List.append_assoc]; exact row_of_frame _ 34 (by decide) _) (framed_of_frame (transDig ⟨158, by decide⟩) 34 [] tBody_34 2560 (by decide) (by unfold tBody_34; simp [D1Inst.T.Sized.size])) (Or.inr rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 34 ((octets (transDig ⟨161, by decide⟩) ++ [1]).drop 32) 1 = _
    rw [drop32_octets_append]
    exact slot_of_pos 34 [1] 1 .queries ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
theorem route_sq_164 :
    route v2EquivF_comp tr (⟨164, by decide⟩ : Fin 2535) =
      some ((⟨159, by decide⟩ : Fin 2535), ⟨.queries, ⟨0, by decide⟩, ⟨2, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨164, by decide⟩ _ _ (tr_entry_trans ⟨164, by decide⟩) 159 34 2 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨164, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨163, by decide⟩) ++ [1]) 0) 0 8 = some (159, 34, 2)
    rw [digest_octets_append]
    refine (locate_step_adv _ (transDig ⟨163, by decide⟩) (transDig ⟨161, by decide⟩) 163 0 7
      (tr_prod_before ⟨164, by decide⟩ ⟨163, by decide⟩ (by decide) (tr_notSq_b32 ⟨163, by decide⟩ (by change (octets (transDig ⟨161, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))).trans ?_
    refine (locate_step_adv _ (transDig ⟨161, by decide⟩) (transDig ⟨159, by decide⟩) 161 1 6
      (tr_prod_before ⟨164, by decide⟩ ⟨161, by decide⟩ (by decide) (tr_notSq_b32 ⟨161, by decide⟩ (by change (octets (transDig ⟨159, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))).trans ?_
    exact locate_stop_direct _ (transDig ⟨159, by decide⟩) 159 34 2 5 _
      (tr_prod_before ⟨164, by decide⟩ ⟨159, by decide⟩ (by decide) (tr_notSq_len ⟨159, by decide⟩ (by change (octets (transDig ⟨158, by decide⟩) ++ tFrame_34).length > 35; rw [List.length_append, octets_len, tFrame_len_34]; decide)))
      (by change (octets (transDig ⟨158, by decide⟩) ++ tFrame_34).drop 32 ≠ [2]; unfold tFrame_34; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 34 _) (by change Exchange.row (octets (transDig ⟨158, by decide⟩) ++ tFrame_34) = 34; unfold tFrame_34; rw [List.append_assoc]; exact row_of_frame _ 34 (by decide) _) (framed_of_frame (transDig ⟨158, by decide⟩) 34 [] tBody_34 2560 (by decide) (by unfold tBody_34; simp [D1Inst.T.Sized.size])) (Or.inr rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 34 ((octets (transDig ⟨163, by decide⟩) ++ [1]).drop 32) 2 = _
    rw [drop32_octets_append]
    exact slot_of_pos 34 [1] 2 .queries ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
theorem route_sq_167 :
    route v2EquivF_comp tr (⟨167, by decide⟩ : Fin 2535) =
      some ((⟨166, by decide⟩ : Fin 2535), ⟨.residual, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨167, by decide⟩ _ _ (tr_entry_trans ⟨167, by decide⟩) 166 35 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨167, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨166, by decide⟩) ++ [1]) 0) 0 8 = some (166, 35, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨166, by decide⟩) 166 35 0 7 _
      (tr_prod_before ⟨167, by decide⟩ ⟨166, by decide⟩ (by decide) (tr_notSq_len ⟨166, by decide⟩ (by change (octets (transDig ⟨165, by decide⟩) ++ tFrame_35).length > 35; rw [List.length_append, octets_len, tFrame_len_35]; decide)))
      (by change (octets (transDig ⟨165, by decide⟩) ++ tFrame_35).drop 32 ≠ [2]; unfold tFrame_35; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 35 _) (by change Exchange.row (octets (transDig ⟨165, by decide⟩) ++ tFrame_35) = 35; unfold tFrame_35; rw [List.append_assoc]; exact row_of_frame _ 35 (by decide) _) (framed_of_frame (transDig ⟨165, by decide⟩) 35 [] tBody_35 0 (by decide) rfl) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 35 ((octets (transDig ⟨166, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 35 [1] 0 .residual ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_170 :
    route v2EquivF_comp tr (⟨170, by decide⟩ : Fin 2535) =
      some ((⟨169, by decide⟩ : Fin 2535), ⟨.finalBatch, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨170, by decide⟩ _ _ (tr_entry_trans ⟨170, by decide⟩) 169 49 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨170, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨169, by decide⟩) ++ [1]) 0) 0 8 = some (169, 49, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨169, by decide⟩) 169 49 0 7 _
      (tr_prod_before ⟨170, by decide⟩ ⟨169, by decide⟩ (by decide) (tr_notSq_len ⟨169, by decide⟩ (by change (octets (transDig ⟨168, by decide⟩) ++ tFrame_49).length > 35; rw [List.length_append, octets_len, tFrame_len_49]; decide)))
      (by change (octets (transDig ⟨168, by decide⟩) ++ tFrame_49).drop 32 ≠ [2]; unfold tFrame_49; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 49 _) (by change Exchange.row (octets (transDig ⟨168, by decide⟩) ++ tFrame_49) = 49; unfold tFrame_49; rw [List.append_assoc]; exact row_of_frame _ 49 (by decide) _) (framed_of_frame (transDig ⟨168, by decide⟩) 49 [] tBody_49 80 (by decide) (D1Inst.T.packed 80 _).size) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 49 ((octets (transDig ⟨169, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 49 [1] 0 .finalBatch ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_173 :
    route v2EquivF_comp tr (⟨173, by decide⟩ : Fin 2535) =
      some ((⟨172, by decide⟩ : Fin 2535), ⟨.finalRounds, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨173, by decide⟩ _ _ (tr_entry_trans ⟨173, by decide⟩) 172 50 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨173, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨172, by decide⟩) ++ [1]) 0) 0 8 = some (172, 50, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨172, by decide⟩) 172 50 0 7 _
      (tr_prod_before ⟨173, by decide⟩ ⟨172, by decide⟩ (by decide) (tr_notSq_len ⟨172, by decide⟩ (by change (octets (transDig ⟨171, by decide⟩) ++ tFrame_50).length > 35; rw [List.length_append, octets_len, tFrame_len_50]; decide)))
      (by change (octets (transDig ⟨171, by decide⟩) ++ tFrame_50).drop 32 ≠ [2]; unfold tFrame_50; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 50 _) (by change Exchange.row (octets (transDig ⟨171, by decide⟩) ++ tFrame_50) = 50; unfold tFrame_50; rw [List.append_assoc]; exact row_of_frame _ 50 (by decide) _) (framed_of_frame (transDig ⟨171, by decide⟩) 50 [] tBody_50 80 (by decide) (by unfold tBody_50; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 50 ((octets (transDig ⟨172, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 50 [1] 0 .finalRounds ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_176 :
    route v2EquivF_comp tr (⟨176, by decide⟩ : Fin 2535) =
      some ((⟨175, by decide⟩ : Fin 2535), ⟨.finalRounds, ⟨1, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨176, by decide⟩ _ _ (tr_entry_trans ⟨176, by decide⟩) 175 51 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨176, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨175, by decide⟩) ++ [1]) 0) 0 8 = some (175, 51, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨175, by decide⟩) 175 51 0 7 _
      (tr_prod_before ⟨176, by decide⟩ ⟨175, by decide⟩ (by decide) (tr_notSq_len ⟨175, by decide⟩ (by change (octets (transDig ⟨174, by decide⟩) ++ tFrame_51).length > 35; rw [List.length_append, octets_len, tFrame_len_51]; decide)))
      (by change (octets (transDig ⟨174, by decide⟩) ++ tFrame_51).drop 32 ≠ [2]; unfold tFrame_51; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 51 _) (by change Exchange.row (octets (transDig ⟨174, by decide⟩) ++ tFrame_51) = 51; unfold tFrame_51; rw [List.append_assoc]; exact row_of_frame _ 51 (by decide) _) (framed_of_frame (transDig ⟨174, by decide⟩) 51 [] tBody_51 80 (by decide) (by unfold tBody_51; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 51 ((octets (transDig ⟨175, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 51 [1] 0 .finalRounds ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_179 :
    route v2EquivF_comp tr (⟨179, by decide⟩ : Fin 2535) =
      some ((⟨178, by decide⟩ : Fin 2535), ⟨.finalRounds, ⟨2, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨179, by decide⟩ _ _ (tr_entry_trans ⟨179, by decide⟩) 178 52 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨179, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨178, by decide⟩) ++ [1]) 0) 0 8 = some (178, 52, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨178, by decide⟩) 178 52 0 7 _
      (tr_prod_before ⟨179, by decide⟩ ⟨178, by decide⟩ (by decide) (tr_notSq_len ⟨178, by decide⟩ (by change (octets (transDig ⟨177, by decide⟩) ++ tFrame_52).length > 35; rw [List.length_append, octets_len, tFrame_len_52]; decide)))
      (by change (octets (transDig ⟨177, by decide⟩) ++ tFrame_52).drop 32 ≠ [2]; unfold tFrame_52; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 52 _) (by change Exchange.row (octets (transDig ⟨177, by decide⟩) ++ tFrame_52) = 52; unfold tFrame_52; rw [List.append_assoc]; exact row_of_frame _ 52 (by decide) _) (framed_of_frame (transDig ⟨177, by decide⟩) 52 [] tBody_52 80 (by decide) (by unfold tBody_52; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 52 ((octets (transDig ⟨178, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 52 [1] 0 .finalRounds ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_182 :
    route v2EquivF_comp tr (⟨182, by decide⟩ : Fin 2535) =
      some ((⟨181, by decide⟩ : Fin 2535), ⟨.finalRounds, ⟨3, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨182, by decide⟩ _ _ (tr_entry_trans ⟨182, by decide⟩) 181 53 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨182, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨181, by decide⟩) ++ [1]) 0) 0 8 = some (181, 53, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨181, by decide⟩) 181 53 0 7 _
      (tr_prod_before ⟨182, by decide⟩ ⟨181, by decide⟩ (by decide) (tr_notSq_len ⟨181, by decide⟩ (by change (octets (transDig ⟨180, by decide⟩) ++ tFrame_53).length > 35; rw [List.length_append, octets_len, tFrame_len_53]; decide)))
      (by change (octets (transDig ⟨180, by decide⟩) ++ tFrame_53).drop 32 ≠ [2]; unfold tFrame_53; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 53 _) (by change Exchange.row (octets (transDig ⟨180, by decide⟩) ++ tFrame_53) = 53; unfold tFrame_53; rw [List.append_assoc]; exact row_of_frame _ 53 (by decide) _) (framed_of_frame (transDig ⟨180, by decide⟩) 53 [] tBody_53 80 (by decide) (by unfold tBody_53; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 53 ((octets (transDig ⟨181, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 53 [1] 0 .finalRounds ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_185 :
    route v2EquivF_comp tr (⟨185, by decide⟩ : Fin 2535) =
      some ((⟨184, by decide⟩ : Fin 2535), ⟨.finalRounds, ⟨4, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨185, by decide⟩ _ _ (tr_entry_trans ⟨185, by decide⟩) 184 54 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨185, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨184, by decide⟩) ++ [1]) 0) 0 8 = some (184, 54, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨184, by decide⟩) 184 54 0 7 _
      (tr_prod_before ⟨185, by decide⟩ ⟨184, by decide⟩ (by decide) (tr_notSq_len ⟨184, by decide⟩ (by change (octets (transDig ⟨183, by decide⟩) ++ tFrame_54).length > 35; rw [List.length_append, octets_len, tFrame_len_54]; decide)))
      (by change (octets (transDig ⟨183, by decide⟩) ++ tFrame_54).drop 32 ≠ [2]; unfold tFrame_54; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 54 _) (by change Exchange.row (octets (transDig ⟨183, by decide⟩) ++ tFrame_54) = 54; unfold tFrame_54; rw [List.append_assoc]; exact row_of_frame _ 54 (by decide) _) (framed_of_frame (transDig ⟨183, by decide⟩) 54 [] tBody_54 80 (by decide) (by unfold tBody_54; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 54 ((octets (transDig ⟨184, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 54 [1] 0 .finalRounds ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_188 :
    route v2EquivF_comp tr (⟨188, by decide⟩ : Fin 2535) =
      some ((⟨187, by decide⟩ : Fin 2535), ⟨.finalRounds, ⟨5, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨188, by decide⟩ _ _ (tr_entry_trans ⟨188, by decide⟩) 187 55 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨188, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨187, by decide⟩) ++ [1]) 0) 0 8 = some (187, 55, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨187, by decide⟩) 187 55 0 7 _
      (tr_prod_before ⟨188, by decide⟩ ⟨187, by decide⟩ (by decide) (tr_notSq_len ⟨187, by decide⟩ (by change (octets (transDig ⟨186, by decide⟩) ++ tFrame_55).length > 35; rw [List.length_append, octets_len, tFrame_len_55]; decide)))
      (by change (octets (transDig ⟨186, by decide⟩) ++ tFrame_55).drop 32 ≠ [2]; unfold tFrame_55; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 55 _) (by change Exchange.row (octets (transDig ⟨186, by decide⟩) ++ tFrame_55) = 55; unfold tFrame_55; rw [List.append_assoc]; exact row_of_frame _ 55 (by decide) _) (framed_of_frame (transDig ⟨186, by decide⟩) 55 [] tBody_55 80 (by decide) (by unfold tBody_55; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 55 ((octets (transDig ⟨187, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 55 [1] 0 .finalRounds ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_192 :
    route v2EquivF_comp tr (⟨192, by decide⟩ : Fin 2535) =
      some ((⟨190, by decide⟩ : Fin 2535), ⟨.copy, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨192, by decide⟩ _ _ (tr_entry_trans ⟨192, by decide⟩) 190 0 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨192, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨191, by decide⟩) ++ [1]) 0) 0 8 = some (190, 0, 0)
    rw [digest_octets_append]
    refine locate_stop_copy _ (transDig ⟨191, by decide⟩) 191 190 0 7 _
      (tr_prod_before ⟨192, by decide⟩ ⟨191, by decide⟩ (by decide) (tr_notSq_len ⟨191, by decide⟩ (by change (octets (transDig ⟨190, by decide⟩) ++ wFrame_0).length > 35; rw [List.length_append, octets_len, wFrame_len_0]; decide)))
      (by change (octets (transDig ⟨190, by decide⟩) ++ wFrame_0).drop 32 ≠ [2]; unfold wFrame_0; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 0 _) (by change Exchange.row (octets (transDig ⟨190, by decide⟩) ++ wFrame_0) = 0; unfold wFrame_0; rw [List.append_assoc]; exact row_of_frame _ 0 (by decide) _) (framed_of_frame (transDig ⟨190, by decide⟩) 0 [0] wBody_0 0 (by decide) rfl) (by decide) ?_
    exact back_zero_copy _ 191 190 (transDig ⟨190, by decide⟩) _ _ wRoot1
      (framed_of_frame (transDig ⟨190, by decide⟩) 0 [0] wBody_0 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨192, by decide⟩ ⟨190, by decide⟩ (by decide) (tr_notSq_len ⟨190, by decide⟩ (by change (header ++ V2Model.D1Route.Linked.withdrawalStatement.data ++ octets wRoot1).length > 35; rw [List.length_append, List.length_append, V2Model.D1Route.Linked.withdrawalStatement.size, octets_len]; decide)))
      (parse_init V2Model.D1Route.Linked.withdrawalStatement.data wRoot1 V2Model.D1Route.Linked.withdrawalStatement.size)
  · change Exchange.slot v2EquivF_comp 0 ((octets (transDig ⟨191, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 0 [1] 0 .copy ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_195 :
    route v2EquivF_comp tr (⟨195, by decide⟩ : Fin 2535) =
      some ((⟨190, by decide⟩ : Fin 2535), ⟨.copy, ⟨1, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨195, by decide⟩ _ _ (tr_entry_trans ⟨195, by decide⟩) 190 1 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨195, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨194, by decide⟩) ++ [1]) 0) 0 8 = some (190, 1, 0)
    rw [digest_octets_append]
    refine locate_stop_copy _ (transDig ⟨194, by decide⟩) 194 190 1 7 _
      (tr_prod_before ⟨195, by decide⟩ ⟨194, by decide⟩ (by decide) (tr_notSq_len ⟨194, by decide⟩ (by change (octets (transDig ⟨193, by decide⟩) ++ wFrame_1).length > 35; rw [List.length_append, octets_len, wFrame_len_1]; decide)))
      (by change (octets (transDig ⟨193, by decide⟩) ++ wFrame_1).drop 32 ≠ [2]; unfold wFrame_1; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 1 _) (by change Exchange.row (octets (transDig ⟨193, by decide⟩) ++ wFrame_1) = 1; unfold wFrame_1; rw [List.append_assoc]; exact row_of_frame _ 1 (by decide) _) (framed_of_frame (transDig ⟨193, by decide⟩) 1 [0] wBody_1 0 (by decide) rfl) (by decide) ?_
    refine (back_succ _ 0 0 194 193 191 (transDig ⟨193, by decide⟩) (transDig ⟨191, by decide⟩) _ _
      (framed_of_frame (transDig ⟨193, by decide⟩) 1 [0] wBody_1 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨195, by decide⟩ ⟨193, by decide⟩ (by decide) (tr_notSq_b32 ⟨193, by decide⟩ (by change (octets (transDig ⟨191, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨195, by decide⟩ ⟨191, by decide⟩ (by decide) (tr_notSq_len ⟨191, by decide⟩ (by change (octets (transDig ⟨190, by decide⟩) ++ wFrame_0).length > 35; rw [List.length_append, octets_len, wFrame_len_0]; decide)))).trans ?_
    exact back_zero_copy _ 191 190 (transDig ⟨190, by decide⟩) _ _ wRoot1
      (framed_of_frame (transDig ⟨190, by decide⟩) 0 [0] wBody_0 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨195, by decide⟩ ⟨190, by decide⟩ (by decide) (tr_notSq_len ⟨190, by decide⟩ (by change (header ++ V2Model.D1Route.Linked.withdrawalStatement.data ++ octets wRoot1).length > 35; rw [List.length_append, List.length_append, V2Model.D1Route.Linked.withdrawalStatement.size, octets_len]; decide)))
      (parse_init V2Model.D1Route.Linked.withdrawalStatement.data wRoot1 V2Model.D1Route.Linked.withdrawalStatement.size)
  · change Exchange.slot v2EquivF_comp 1 ((octets (transDig ⟨194, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 1 [1] 0 .copy ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_198 :
    route v2EquivF_comp tr (⟨198, by decide⟩ : Fin 2535) =
      some ((⟨190, by decide⟩ : Fin 2535), ⟨.copy, ⟨2, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨198, by decide⟩ _ _ (tr_entry_trans ⟨198, by decide⟩) 190 2 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨198, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨197, by decide⟩) ++ [1]) 0) 0 8 = some (190, 2, 0)
    rw [digest_octets_append]
    refine locate_stop_copy _ (transDig ⟨197, by decide⟩) 197 190 2 7 _
      (tr_prod_before ⟨198, by decide⟩ ⟨197, by decide⟩ (by decide) (tr_notSq_len ⟨197, by decide⟩ (by change (octets (transDig ⟨196, by decide⟩) ++ wFrame_2).length > 35; rw [List.length_append, octets_len, wFrame_len_2]; decide)))
      (by change (octets (transDig ⟨196, by decide⟩) ++ wFrame_2).drop 32 ≠ [2]; unfold wFrame_2; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 2 _) (by change Exchange.row (octets (transDig ⟨196, by decide⟩) ++ wFrame_2) = 2; unfold wFrame_2; rw [List.append_assoc]; exact row_of_frame _ 2 (by decide) _) (framed_of_frame (transDig ⟨196, by decide⟩) 2 [0] wBody_2 0 (by decide) rfl) (by decide) ?_
    refine (back_succ _ 0 1 197 196 194 (transDig ⟨196, by decide⟩) (transDig ⟨194, by decide⟩) _ _
      (framed_of_frame (transDig ⟨196, by decide⟩) 2 [0] wBody_2 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨198, by decide⟩ ⟨196, by decide⟩ (by decide) (tr_notSq_b32 ⟨196, by decide⟩ (by change (octets (transDig ⟨194, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨198, by decide⟩ ⟨194, by decide⟩ (by decide) (tr_notSq_len ⟨194, by decide⟩ (by change (octets (transDig ⟨193, by decide⟩) ++ wFrame_1).length > 35; rw [List.length_append, octets_len, wFrame_len_1]; decide)))).trans ?_
    refine (back_succ _ 0 0 194 193 191 (transDig ⟨193, by decide⟩) (transDig ⟨191, by decide⟩) _ _
      (framed_of_frame (transDig ⟨193, by decide⟩) 1 [0] wBody_1 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨198, by decide⟩ ⟨193, by decide⟩ (by decide) (tr_notSq_b32 ⟨193, by decide⟩ (by change (octets (transDig ⟨191, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨198, by decide⟩ ⟨191, by decide⟩ (by decide) (tr_notSq_len ⟨191, by decide⟩ (by change (octets (transDig ⟨190, by decide⟩) ++ wFrame_0).length > 35; rw [List.length_append, octets_len, wFrame_len_0]; decide)))).trans ?_
    exact back_zero_copy _ 191 190 (transDig ⟨190, by decide⟩) _ _ wRoot1
      (framed_of_frame (transDig ⟨190, by decide⟩) 0 [0] wBody_0 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨198, by decide⟩ ⟨190, by decide⟩ (by decide) (tr_notSq_len ⟨190, by decide⟩ (by change (header ++ V2Model.D1Route.Linked.withdrawalStatement.data ++ octets wRoot1).length > 35; rw [List.length_append, List.length_append, V2Model.D1Route.Linked.withdrawalStatement.size, octets_len]; decide)))
      (parse_init V2Model.D1Route.Linked.withdrawalStatement.data wRoot1 V2Model.D1Route.Linked.withdrawalStatement.size)
  · change Exchange.slot v2EquivF_comp 2 ((octets (transDig ⟨197, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 2 [1] 0 .copy ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_201 :
    route v2EquivF_comp tr (⟨201, by decide⟩ : Fin 2535) =
      some ((⟨190, by decide⟩ : Fin 2535), ⟨.copy, ⟨3, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨201, by decide⟩ _ _ (tr_entry_trans ⟨201, by decide⟩) 190 3 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨201, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨200, by decide⟩) ++ [1]) 0) 0 8 = some (190, 3, 0)
    rw [digest_octets_append]
    refine locate_stop_copy _ (transDig ⟨200, by decide⟩) 200 190 3 7 _
      (tr_prod_before ⟨201, by decide⟩ ⟨200, by decide⟩ (by decide) (tr_notSq_len ⟨200, by decide⟩ (by change (octets (transDig ⟨199, by decide⟩) ++ wFrame_3).length > 35; rw [List.length_append, octets_len, wFrame_len_3]; decide)))
      (by change (octets (transDig ⟨199, by decide⟩) ++ wFrame_3).drop 32 ≠ [2]; unfold wFrame_3; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 3 _) (by change Exchange.row (octets (transDig ⟨199, by decide⟩) ++ wFrame_3) = 3; unfold wFrame_3; rw [List.append_assoc]; exact row_of_frame _ 3 (by decide) _) (framed_of_frame (transDig ⟨199, by decide⟩) 3 [0] wBody_3 0 (by decide) rfl) (by decide) ?_
    refine (back_succ _ 0 2 200 199 197 (transDig ⟨199, by decide⟩) (transDig ⟨197, by decide⟩) _ _
      (framed_of_frame (transDig ⟨199, by decide⟩) 3 [0] wBody_3 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨201, by decide⟩ ⟨199, by decide⟩ (by decide) (tr_notSq_b32 ⟨199, by decide⟩ (by change (octets (transDig ⟨197, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨201, by decide⟩ ⟨197, by decide⟩ (by decide) (tr_notSq_len ⟨197, by decide⟩ (by change (octets (transDig ⟨196, by decide⟩) ++ wFrame_2).length > 35; rw [List.length_append, octets_len, wFrame_len_2]; decide)))).trans ?_
    refine (back_succ _ 0 1 197 196 194 (transDig ⟨196, by decide⟩) (transDig ⟨194, by decide⟩) _ _
      (framed_of_frame (transDig ⟨196, by decide⟩) 2 [0] wBody_2 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨201, by decide⟩ ⟨196, by decide⟩ (by decide) (tr_notSq_b32 ⟨196, by decide⟩ (by change (octets (transDig ⟨194, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨201, by decide⟩ ⟨194, by decide⟩ (by decide) (tr_notSq_len ⟨194, by decide⟩ (by change (octets (transDig ⟨193, by decide⟩) ++ wFrame_1).length > 35; rw [List.length_append, octets_len, wFrame_len_1]; decide)))).trans ?_
    refine (back_succ _ 0 0 194 193 191 (transDig ⟨193, by decide⟩) (transDig ⟨191, by decide⟩) _ _
      (framed_of_frame (transDig ⟨193, by decide⟩) 1 [0] wBody_1 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨201, by decide⟩ ⟨193, by decide⟩ (by decide) (tr_notSq_b32 ⟨193, by decide⟩ (by change (octets (transDig ⟨191, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨201, by decide⟩ ⟨191, by decide⟩ (by decide) (tr_notSq_len ⟨191, by decide⟩ (by change (octets (transDig ⟨190, by decide⟩) ++ wFrame_0).length > 35; rw [List.length_append, octets_len, wFrame_len_0]; decide)))).trans ?_
    exact back_zero_copy _ 191 190 (transDig ⟨190, by decide⟩) _ _ wRoot1
      (framed_of_frame (transDig ⟨190, by decide⟩) 0 [0] wBody_0 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨201, by decide⟩ ⟨190, by decide⟩ (by decide) (tr_notSq_len ⟨190, by decide⟩ (by change (header ++ V2Model.D1Route.Linked.withdrawalStatement.data ++ octets wRoot1).length > 35; rw [List.length_append, List.length_append, V2Model.D1Route.Linked.withdrawalStatement.size, octets_len]; decide)))
      (parse_init V2Model.D1Route.Linked.withdrawalStatement.data wRoot1 V2Model.D1Route.Linked.withdrawalStatement.size)
  · change Exchange.slot v2EquivF_comp 3 ((octets (transDig ⟨200, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 3 [1] 0 .copy ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_204 :
    route v2EquivF_comp tr (⟨204, by decide⟩ : Fin 2535) =
      some ((⟨203, by decide⟩ : Fin 2535), ⟨.theta, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨204, by decide⟩ _ _ (tr_entry_trans ⟨204, by decide⟩) 203 4 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨204, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨203, by decide⟩) ++ [1]) 0) 0 8 = some (203, 4, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨203, by decide⟩) 203 4 0 7 _
      (tr_prod_before ⟨204, by decide⟩ ⟨203, by decide⟩ (by decide) (tr_notSq_len ⟨203, by decide⟩ (by change (octets (transDig ⟨202, by decide⟩) ++ wFrame_4).length > 35; rw [List.length_append, octets_len, wFrame_len_4]; decide)))
      (by change (octets (transDig ⟨202, by decide⟩) ++ wFrame_4).drop 32 ≠ [2]; unfold wFrame_4; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 4 _) (by change Exchange.row (octets (transDig ⟨202, by decide⟩) ++ wFrame_4) = 4; unfold wFrame_4; rw [List.append_assoc]; exact row_of_frame _ 4 (by decide) _) (framed_of_frame (transDig ⟨202, by decide⟩) 4 [1] wBody_4 32 (by decide) (by unfold wBody_4; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 4 ((octets (transDig ⟨203, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 4 [1] 0 .theta ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_207 :
    route v2EquivF_comp tr (⟨207, by decide⟩ : Fin 2535) =
      some ((⟨206, by decide⟩ : Fin 2535), ⟨.equality, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨207, by decide⟩ _ _ (tr_entry_trans ⟨207, by decide⟩) 206 5 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨207, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨206, by decide⟩) ++ [1]) 0) 0 8 = some (206, 5, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨206, by decide⟩) 206 5 0 7 _
      (tr_prod_before ⟨207, by decide⟩ ⟨206, by decide⟩ (by decide) (tr_notSq_len ⟨206, by decide⟩ (by change (octets (transDig ⟨205, by decide⟩) ++ wFrame_5).length > 35; rw [List.length_append, octets_len, wFrame_len_5]; decide)))
      (by change (octets (transDig ⟨205, by decide⟩) ++ wFrame_5).drop 32 ≠ [2]; unfold wFrame_5; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 5 _) (by change Exchange.row (octets (transDig ⟨205, by decide⟩) ++ wFrame_5) = 5; unfold wFrame_5; rw [List.append_assoc]; exact row_of_frame _ 5 (by decide) _) (framed_of_frame (transDig ⟨205, by decide⟩) 5 [0] wBody_5 0 (by decide) rfl) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 5 ((octets (transDig ⟨206, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 5 [1] 0 .equality ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_210 :
    route v2EquivF_comp tr (⟨210, by decide⟩ : Fin 2535) =
      some ((⟨206, by decide⟩ : Fin 2535), ⟨.equality, ⟨1, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨210, by decide⟩ _ _ (tr_entry_trans ⟨210, by decide⟩) 206 6 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨210, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨209, by decide⟩) ++ [1]) 0) 0 8 = some (206, 6, 0)
    rw [digest_octets_append]
    refine locate_stop_eq _ (transDig ⟨209, by decide⟩) 209 206 6 7 _
      (tr_prod_before ⟨210, by decide⟩ ⟨209, by decide⟩ (by decide) (tr_notSq_len ⟨209, by decide⟩ (by change (octets (transDig ⟨208, by decide⟩) ++ wFrame_6).length > 35; rw [List.length_append, octets_len, wFrame_len_6]; decide)))
      (by change (octets (transDig ⟨208, by decide⟩) ++ wFrame_6).drop 32 ≠ [2]; unfold wFrame_6; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 6 _) (by change Exchange.row (octets (transDig ⟨208, by decide⟩) ++ wFrame_6) = 6; unfold wFrame_6; rw [List.append_assoc]; exact row_of_frame _ 6 (by decide) _) (framed_of_frame (transDig ⟨208, by decide⟩) 6 [0] wBody_6 0 (by decide) rfl) (by decide) (by decide) ?_
    refine (back_succ _ 5 0 209 208 206 (transDig ⟨208, by decide⟩) (transDig ⟨206, by decide⟩) _ _
      (framed_of_frame (transDig ⟨208, by decide⟩) 6 [0] wBody_6 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨210, by decide⟩ ⟨208, by decide⟩ (by decide) (tr_notSq_b32 ⟨208, by decide⟩ (by change (octets (transDig ⟨206, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨210, by decide⟩ ⟨206, by decide⟩ (by decide) (tr_notSq_len ⟨206, by decide⟩ (by change (octets (transDig ⟨205, by decide⟩) ++ wFrame_5).length > 35; rw [List.length_append, octets_len, wFrame_len_5]; decide)))).trans ?_
    exact back_zero_eq _ 206 _ (framed_of_frame (transDig ⟨205, by decide⟩) 5 [0] wBody_5 0 (by decide) rfl)
  · change Exchange.slot v2EquivF_comp 6 ((octets (transDig ⟨209, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 6 [1] 0 .equality ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_213 :
    route v2EquivF_comp tr (⟨213, by decide⟩ : Fin 2535) =
      some ((⟨206, by decide⟩ : Fin 2535), ⟨.equality, ⟨2, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨213, by decide⟩ _ _ (tr_entry_trans ⟨213, by decide⟩) 206 7 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨213, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨212, by decide⟩) ++ [1]) 0) 0 8 = some (206, 7, 0)
    rw [digest_octets_append]
    refine locate_stop_eq _ (transDig ⟨212, by decide⟩) 212 206 7 7 _
      (tr_prod_before ⟨213, by decide⟩ ⟨212, by decide⟩ (by decide) (tr_notSq_len ⟨212, by decide⟩ (by change (octets (transDig ⟨211, by decide⟩) ++ wFrame_7).length > 35; rw [List.length_append, octets_len, wFrame_len_7]; decide)))
      (by change (octets (transDig ⟨211, by decide⟩) ++ wFrame_7).drop 32 ≠ [2]; unfold wFrame_7; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 7 _) (by change Exchange.row (octets (transDig ⟨211, by decide⟩) ++ wFrame_7) = 7; unfold wFrame_7; rw [List.append_assoc]; exact row_of_frame _ 7 (by decide) _) (framed_of_frame (transDig ⟨211, by decide⟩) 7 [0] wBody_7 0 (by decide) rfl) (by decide) (by decide) ?_
    refine (back_succ _ 5 1 212 211 209 (transDig ⟨211, by decide⟩) (transDig ⟨209, by decide⟩) _ _
      (framed_of_frame (transDig ⟨211, by decide⟩) 7 [0] wBody_7 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨213, by decide⟩ ⟨211, by decide⟩ (by decide) (tr_notSq_b32 ⟨211, by decide⟩ (by change (octets (transDig ⟨209, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨213, by decide⟩ ⟨209, by decide⟩ (by decide) (tr_notSq_len ⟨209, by decide⟩ (by change (octets (transDig ⟨208, by decide⟩) ++ wFrame_6).length > 35; rw [List.length_append, octets_len, wFrame_len_6]; decide)))).trans ?_
    refine (back_succ _ 5 0 209 208 206 (transDig ⟨208, by decide⟩) (transDig ⟨206, by decide⟩) _ _
      (framed_of_frame (transDig ⟨208, by decide⟩) 6 [0] wBody_6 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨213, by decide⟩ ⟨208, by decide⟩ (by decide) (tr_notSq_b32 ⟨208, by decide⟩ (by change (octets (transDig ⟨206, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨213, by decide⟩ ⟨206, by decide⟩ (by decide) (tr_notSq_len ⟨206, by decide⟩ (by change (octets (transDig ⟨205, by decide⟩) ++ wFrame_5).length > 35; rw [List.length_append, octets_len, wFrame_len_5]; decide)))).trans ?_
    exact back_zero_eq _ 206 _ (framed_of_frame (transDig ⟨205, by decide⟩) 5 [0] wBody_5 0 (by decide) rfl)
  · change Exchange.slot v2EquivF_comp 7 ((octets (transDig ⟨212, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 7 [1] 0 .equality ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_216 :
    route v2EquivF_comp tr (⟨216, by decide⟩ : Fin 2535) =
      some ((⟨206, by decide⟩ : Fin 2535), ⟨.equality, ⟨3, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨216, by decide⟩ _ _ (tr_entry_trans ⟨216, by decide⟩) 206 8 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨216, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨215, by decide⟩) ++ [1]) 0) 0 8 = some (206, 8, 0)
    rw [digest_octets_append]
    refine locate_stop_eq _ (transDig ⟨215, by decide⟩) 215 206 8 7 _
      (tr_prod_before ⟨216, by decide⟩ ⟨215, by decide⟩ (by decide) (tr_notSq_len ⟨215, by decide⟩ (by change (octets (transDig ⟨214, by decide⟩) ++ wFrame_8).length > 35; rw [List.length_append, octets_len, wFrame_len_8]; decide)))
      (by change (octets (transDig ⟨214, by decide⟩) ++ wFrame_8).drop 32 ≠ [2]; unfold wFrame_8; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 8 _) (by change Exchange.row (octets (transDig ⟨214, by decide⟩) ++ wFrame_8) = 8; unfold wFrame_8; rw [List.append_assoc]; exact row_of_frame _ 8 (by decide) _) (framed_of_frame (transDig ⟨214, by decide⟩) 8 [0] wBody_8 0 (by decide) rfl) (by decide) (by decide) ?_
    refine (back_succ _ 5 2 215 214 212 (transDig ⟨214, by decide⟩) (transDig ⟨212, by decide⟩) _ _
      (framed_of_frame (transDig ⟨214, by decide⟩) 8 [0] wBody_8 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨216, by decide⟩ ⟨214, by decide⟩ (by decide) (tr_notSq_b32 ⟨214, by decide⟩ (by change (octets (transDig ⟨212, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨216, by decide⟩ ⟨212, by decide⟩ (by decide) (tr_notSq_len ⟨212, by decide⟩ (by change (octets (transDig ⟨211, by decide⟩) ++ wFrame_7).length > 35; rw [List.length_append, octets_len, wFrame_len_7]; decide)))).trans ?_
    refine (back_succ _ 5 1 212 211 209 (transDig ⟨211, by decide⟩) (transDig ⟨209, by decide⟩) _ _
      (framed_of_frame (transDig ⟨211, by decide⟩) 7 [0] wBody_7 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨216, by decide⟩ ⟨211, by decide⟩ (by decide) (tr_notSq_b32 ⟨211, by decide⟩ (by change (octets (transDig ⟨209, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨216, by decide⟩ ⟨209, by decide⟩ (by decide) (tr_notSq_len ⟨209, by decide⟩ (by change (octets (transDig ⟨208, by decide⟩) ++ wFrame_6).length > 35; rw [List.length_append, octets_len, wFrame_len_6]; decide)))).trans ?_
    refine (back_succ _ 5 0 209 208 206 (transDig ⟨208, by decide⟩) (transDig ⟨206, by decide⟩) _ _
      (framed_of_frame (transDig ⟨208, by decide⟩) 6 [0] wBody_6 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨216, by decide⟩ ⟨208, by decide⟩ (by decide) (tr_notSq_b32 ⟨208, by decide⟩ (by change (octets (transDig ⟨206, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨216, by decide⟩ ⟨206, by decide⟩ (by decide) (tr_notSq_len ⟨206, by decide⟩ (by change (octets (transDig ⟨205, by decide⟩) ++ wFrame_5).length > 35; rw [List.length_append, octets_len, wFrame_len_5]; decide)))).trans ?_
    exact back_zero_eq _ 206 _ (framed_of_frame (transDig ⟨205, by decide⟩) 5 [0] wBody_5 0 (by decide) rfl)
  · change Exchange.slot v2EquivF_comp 8 ((octets (transDig ⟨215, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 8 [1] 0 .equality ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_219 :
    route v2EquivF_comp tr (⟨219, by decide⟩ : Fin 2535) =
      some ((⟨206, by decide⟩ : Fin 2535), ⟨.equality, ⟨4, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨219, by decide⟩ _ _ (tr_entry_trans ⟨219, by decide⟩) 206 9 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨219, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨218, by decide⟩) ++ [1]) 0) 0 8 = some (206, 9, 0)
    rw [digest_octets_append]
    refine locate_stop_eq _ (transDig ⟨218, by decide⟩) 218 206 9 7 _
      (tr_prod_before ⟨219, by decide⟩ ⟨218, by decide⟩ (by decide) (tr_notSq_len ⟨218, by decide⟩ (by change (octets (transDig ⟨217, by decide⟩) ++ wFrame_9).length > 35; rw [List.length_append, octets_len, wFrame_len_9]; decide)))
      (by change (octets (transDig ⟨217, by decide⟩) ++ wFrame_9).drop 32 ≠ [2]; unfold wFrame_9; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 9 _) (by change Exchange.row (octets (transDig ⟨217, by decide⟩) ++ wFrame_9) = 9; unfold wFrame_9; rw [List.append_assoc]; exact row_of_frame _ 9 (by decide) _) (framed_of_frame (transDig ⟨217, by decide⟩) 9 [0] wBody_9 0 (by decide) rfl) (by decide) (by decide) ?_
    refine (back_succ _ 5 3 218 217 215 (transDig ⟨217, by decide⟩) (transDig ⟨215, by decide⟩) _ _
      (framed_of_frame (transDig ⟨217, by decide⟩) 9 [0] wBody_9 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨219, by decide⟩ ⟨217, by decide⟩ (by decide) (tr_notSq_b32 ⟨217, by decide⟩ (by change (octets (transDig ⟨215, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨219, by decide⟩ ⟨215, by decide⟩ (by decide) (tr_notSq_len ⟨215, by decide⟩ (by change (octets (transDig ⟨214, by decide⟩) ++ wFrame_8).length > 35; rw [List.length_append, octets_len, wFrame_len_8]; decide)))).trans ?_
    refine (back_succ _ 5 2 215 214 212 (transDig ⟨214, by decide⟩) (transDig ⟨212, by decide⟩) _ _
      (framed_of_frame (transDig ⟨214, by decide⟩) 8 [0] wBody_8 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨219, by decide⟩ ⟨214, by decide⟩ (by decide) (tr_notSq_b32 ⟨214, by decide⟩ (by change (octets (transDig ⟨212, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨219, by decide⟩ ⟨212, by decide⟩ (by decide) (tr_notSq_len ⟨212, by decide⟩ (by change (octets (transDig ⟨211, by decide⟩) ++ wFrame_7).length > 35; rw [List.length_append, octets_len, wFrame_len_7]; decide)))).trans ?_
    refine (back_succ _ 5 1 212 211 209 (transDig ⟨211, by decide⟩) (transDig ⟨209, by decide⟩) _ _
      (framed_of_frame (transDig ⟨211, by decide⟩) 7 [0] wBody_7 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨219, by decide⟩ ⟨211, by decide⟩ (by decide) (tr_notSq_b32 ⟨211, by decide⟩ (by change (octets (transDig ⟨209, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨219, by decide⟩ ⟨209, by decide⟩ (by decide) (tr_notSq_len ⟨209, by decide⟩ (by change (octets (transDig ⟨208, by decide⟩) ++ wFrame_6).length > 35; rw [List.length_append, octets_len, wFrame_len_6]; decide)))).trans ?_
    refine (back_succ _ 5 0 209 208 206 (transDig ⟨208, by decide⟩) (transDig ⟨206, by decide⟩) _ _
      (framed_of_frame (transDig ⟨208, by decide⟩) 6 [0] wBody_6 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨219, by decide⟩ ⟨208, by decide⟩ (by decide) (tr_notSq_b32 ⟨208, by decide⟩ (by change (octets (transDig ⟨206, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨219, by decide⟩ ⟨206, by decide⟩ (by decide) (tr_notSq_len ⟨206, by decide⟩ (by change (octets (transDig ⟨205, by decide⟩) ++ wFrame_5).length > 35; rw [List.length_append, octets_len, wFrame_len_5]; decide)))).trans ?_
    exact back_zero_eq _ 206 _ (framed_of_frame (transDig ⟨205, by decide⟩) 5 [0] wBody_5 0 (by decide) rfl)
  · change Exchange.slot v2EquivF_comp 9 ((octets (transDig ⟨218, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 9 [1] 0 .equality ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_222 :
    route v2EquivF_comp tr (⟨222, by decide⟩ : Fin 2535) =
      some ((⟨206, by decide⟩ : Fin 2535), ⟨.equality, ⟨5, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨222, by decide⟩ _ _ (tr_entry_trans ⟨222, by decide⟩) 206 10 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨222, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨221, by decide⟩) ++ [1]) 0) 0 8 = some (206, 10, 0)
    rw [digest_octets_append]
    refine locate_stop_eq _ (transDig ⟨221, by decide⟩) 221 206 10 7 _
      (tr_prod_before ⟨222, by decide⟩ ⟨221, by decide⟩ (by decide) (tr_notSq_len ⟨221, by decide⟩ (by change (octets (transDig ⟨220, by decide⟩) ++ wFrame_10).length > 35; rw [List.length_append, octets_len, wFrame_len_10]; decide)))
      (by change (octets (transDig ⟨220, by decide⟩) ++ wFrame_10).drop 32 ≠ [2]; unfold wFrame_10; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 10 _) (by change Exchange.row (octets (transDig ⟨220, by decide⟩) ++ wFrame_10) = 10; unfold wFrame_10; rw [List.append_assoc]; exact row_of_frame _ 10 (by decide) _) (framed_of_frame (transDig ⟨220, by decide⟩) 10 [0] wBody_10 0 (by decide) rfl) (by decide) (by decide) ?_
    refine (back_succ _ 5 4 221 220 218 (transDig ⟨220, by decide⟩) (transDig ⟨218, by decide⟩) _ _
      (framed_of_frame (transDig ⟨220, by decide⟩) 10 [0] wBody_10 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨222, by decide⟩ ⟨220, by decide⟩ (by decide) (tr_notSq_b32 ⟨220, by decide⟩ (by change (octets (transDig ⟨218, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨222, by decide⟩ ⟨218, by decide⟩ (by decide) (tr_notSq_len ⟨218, by decide⟩ (by change (octets (transDig ⟨217, by decide⟩) ++ wFrame_9).length > 35; rw [List.length_append, octets_len, wFrame_len_9]; decide)))).trans ?_
    refine (back_succ _ 5 3 218 217 215 (transDig ⟨217, by decide⟩) (transDig ⟨215, by decide⟩) _ _
      (framed_of_frame (transDig ⟨217, by decide⟩) 9 [0] wBody_9 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨222, by decide⟩ ⟨217, by decide⟩ (by decide) (tr_notSq_b32 ⟨217, by decide⟩ (by change (octets (transDig ⟨215, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨222, by decide⟩ ⟨215, by decide⟩ (by decide) (tr_notSq_len ⟨215, by decide⟩ (by change (octets (transDig ⟨214, by decide⟩) ++ wFrame_8).length > 35; rw [List.length_append, octets_len, wFrame_len_8]; decide)))).trans ?_
    refine (back_succ _ 5 2 215 214 212 (transDig ⟨214, by decide⟩) (transDig ⟨212, by decide⟩) _ _
      (framed_of_frame (transDig ⟨214, by decide⟩) 8 [0] wBody_8 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨222, by decide⟩ ⟨214, by decide⟩ (by decide) (tr_notSq_b32 ⟨214, by decide⟩ (by change (octets (transDig ⟨212, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨222, by decide⟩ ⟨212, by decide⟩ (by decide) (tr_notSq_len ⟨212, by decide⟩ (by change (octets (transDig ⟨211, by decide⟩) ++ wFrame_7).length > 35; rw [List.length_append, octets_len, wFrame_len_7]; decide)))).trans ?_
    refine (back_succ _ 5 1 212 211 209 (transDig ⟨211, by decide⟩) (transDig ⟨209, by decide⟩) _ _
      (framed_of_frame (transDig ⟨211, by decide⟩) 7 [0] wBody_7 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨222, by decide⟩ ⟨211, by decide⟩ (by decide) (tr_notSq_b32 ⟨211, by decide⟩ (by change (octets (transDig ⟨209, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨222, by decide⟩ ⟨209, by decide⟩ (by decide) (tr_notSq_len ⟨209, by decide⟩ (by change (octets (transDig ⟨208, by decide⟩) ++ wFrame_6).length > 35; rw [List.length_append, octets_len, wFrame_len_6]; decide)))).trans ?_
    refine (back_succ _ 5 0 209 208 206 (transDig ⟨208, by decide⟩) (transDig ⟨206, by decide⟩) _ _
      (framed_of_frame (transDig ⟨208, by decide⟩) 6 [0] wBody_6 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨222, by decide⟩ ⟨208, by decide⟩ (by decide) (tr_notSq_b32 ⟨208, by decide⟩ (by change (octets (transDig ⟨206, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨222, by decide⟩ ⟨206, by decide⟩ (by decide) (tr_notSq_len ⟨206, by decide⟩ (by change (octets (transDig ⟨205, by decide⟩) ++ wFrame_5).length > 35; rw [List.length_append, octets_len, wFrame_len_5]; decide)))).trans ?_
    exact back_zero_eq _ 206 _ (framed_of_frame (transDig ⟨205, by decide⟩) 5 [0] wBody_5 0 (by decide) rfl)
  · change Exchange.slot v2EquivF_comp 10 ((octets (transDig ⟨221, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 10 [1] 0 .equality ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_225 :
    route v2EquivF_comp tr (⟨225, by decide⟩ : Fin 2535) =
      some ((⟨206, by decide⟩ : Fin 2535), ⟨.equality, ⟨6, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨225, by decide⟩ _ _ (tr_entry_trans ⟨225, by decide⟩) 206 11 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨225, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨224, by decide⟩) ++ [1]) 0) 0 8 = some (206, 11, 0)
    rw [digest_octets_append]
    refine locate_stop_eq _ (transDig ⟨224, by decide⟩) 224 206 11 7 _
      (tr_prod_before ⟨225, by decide⟩ ⟨224, by decide⟩ (by decide) (tr_notSq_len ⟨224, by decide⟩ (by change (octets (transDig ⟨223, by decide⟩) ++ wFrame_11).length > 35; rw [List.length_append, octets_len, wFrame_len_11]; decide)))
      (by change (octets (transDig ⟨223, by decide⟩) ++ wFrame_11).drop 32 ≠ [2]; unfold wFrame_11; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 11 _) (by change Exchange.row (octets (transDig ⟨223, by decide⟩) ++ wFrame_11) = 11; unfold wFrame_11; rw [List.append_assoc]; exact row_of_frame _ 11 (by decide) _) (framed_of_frame (transDig ⟨223, by decide⟩) 11 [0] wBody_11 0 (by decide) rfl) (by decide) (by decide) ?_
    refine (back_succ _ 5 5 224 223 221 (transDig ⟨223, by decide⟩) (transDig ⟨221, by decide⟩) _ _
      (framed_of_frame (transDig ⟨223, by decide⟩) 11 [0] wBody_11 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨225, by decide⟩ ⟨223, by decide⟩ (by decide) (tr_notSq_b32 ⟨223, by decide⟩ (by change (octets (transDig ⟨221, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨225, by decide⟩ ⟨221, by decide⟩ (by decide) (tr_notSq_len ⟨221, by decide⟩ (by change (octets (transDig ⟨220, by decide⟩) ++ wFrame_10).length > 35; rw [List.length_append, octets_len, wFrame_len_10]; decide)))).trans ?_
    refine (back_succ _ 5 4 221 220 218 (transDig ⟨220, by decide⟩) (transDig ⟨218, by decide⟩) _ _
      (framed_of_frame (transDig ⟨220, by decide⟩) 10 [0] wBody_10 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨225, by decide⟩ ⟨220, by decide⟩ (by decide) (tr_notSq_b32 ⟨220, by decide⟩ (by change (octets (transDig ⟨218, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨225, by decide⟩ ⟨218, by decide⟩ (by decide) (tr_notSq_len ⟨218, by decide⟩ (by change (octets (transDig ⟨217, by decide⟩) ++ wFrame_9).length > 35; rw [List.length_append, octets_len, wFrame_len_9]; decide)))).trans ?_
    refine (back_succ _ 5 3 218 217 215 (transDig ⟨217, by decide⟩) (transDig ⟨215, by decide⟩) _ _
      (framed_of_frame (transDig ⟨217, by decide⟩) 9 [0] wBody_9 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨225, by decide⟩ ⟨217, by decide⟩ (by decide) (tr_notSq_b32 ⟨217, by decide⟩ (by change (octets (transDig ⟨215, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨225, by decide⟩ ⟨215, by decide⟩ (by decide) (tr_notSq_len ⟨215, by decide⟩ (by change (octets (transDig ⟨214, by decide⟩) ++ wFrame_8).length > 35; rw [List.length_append, octets_len, wFrame_len_8]; decide)))).trans ?_
    refine (back_succ _ 5 2 215 214 212 (transDig ⟨214, by decide⟩) (transDig ⟨212, by decide⟩) _ _
      (framed_of_frame (transDig ⟨214, by decide⟩) 8 [0] wBody_8 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨225, by decide⟩ ⟨214, by decide⟩ (by decide) (tr_notSq_b32 ⟨214, by decide⟩ (by change (octets (transDig ⟨212, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨225, by decide⟩ ⟨212, by decide⟩ (by decide) (tr_notSq_len ⟨212, by decide⟩ (by change (octets (transDig ⟨211, by decide⟩) ++ wFrame_7).length > 35; rw [List.length_append, octets_len, wFrame_len_7]; decide)))).trans ?_
    refine (back_succ _ 5 1 212 211 209 (transDig ⟨211, by decide⟩) (transDig ⟨209, by decide⟩) _ _
      (framed_of_frame (transDig ⟨211, by decide⟩) 7 [0] wBody_7 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨225, by decide⟩ ⟨211, by decide⟩ (by decide) (tr_notSq_b32 ⟨211, by decide⟩ (by change (octets (transDig ⟨209, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨225, by decide⟩ ⟨209, by decide⟩ (by decide) (tr_notSq_len ⟨209, by decide⟩ (by change (octets (transDig ⟨208, by decide⟩) ++ wFrame_6).length > 35; rw [List.length_append, octets_len, wFrame_len_6]; decide)))).trans ?_
    refine (back_succ _ 5 0 209 208 206 (transDig ⟨208, by decide⟩) (transDig ⟨206, by decide⟩) _ _
      (framed_of_frame (transDig ⟨208, by decide⟩) 6 [0] wBody_6 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨225, by decide⟩ ⟨208, by decide⟩ (by decide) (tr_notSq_b32 ⟨208, by decide⟩ (by change (octets (transDig ⟨206, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨225, by decide⟩ ⟨206, by decide⟩ (by decide) (tr_notSq_len ⟨206, by decide⟩ (by change (octets (transDig ⟨205, by decide⟩) ++ wFrame_5).length > 35; rw [List.length_append, octets_len, wFrame_len_5]; decide)))).trans ?_
    exact back_zero_eq _ 206 _ (framed_of_frame (transDig ⟨205, by decide⟩) 5 [0] wBody_5 0 (by decide) rfl)
  · change Exchange.slot v2EquivF_comp 11 ((octets (transDig ⟨224, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 11 [1] 0 .equality ⟨6, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_228 :
    route v2EquivF_comp tr (⟨228, by decide⟩ : Fin 2535) =
      some ((⟨206, by decide⟩ : Fin 2535), ⟨.equality, ⟨7, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨228, by decide⟩ _ _ (tr_entry_trans ⟨228, by decide⟩) 206 12 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨228, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨227, by decide⟩) ++ [1]) 0) 0 8 = some (206, 12, 0)
    rw [digest_octets_append]
    refine locate_stop_eq _ (transDig ⟨227, by decide⟩) 227 206 12 7 _
      (tr_prod_before ⟨228, by decide⟩ ⟨227, by decide⟩ (by decide) (tr_notSq_len ⟨227, by decide⟩ (by change (octets (transDig ⟨226, by decide⟩) ++ wFrame_12).length > 35; rw [List.length_append, octets_len, wFrame_len_12]; decide)))
      (by change (octets (transDig ⟨226, by decide⟩) ++ wFrame_12).drop 32 ≠ [2]; unfold wFrame_12; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 12 _) (by change Exchange.row (octets (transDig ⟨226, by decide⟩) ++ wFrame_12) = 12; unfold wFrame_12; rw [List.append_assoc]; exact row_of_frame _ 12 (by decide) _) (framed_of_frame (transDig ⟨226, by decide⟩) 12 [0] wBody_12 0 (by decide) rfl) (by decide) (by decide) ?_
    refine (back_succ _ 5 6 227 226 224 (transDig ⟨226, by decide⟩) (transDig ⟨224, by decide⟩) _ _
      (framed_of_frame (transDig ⟨226, by decide⟩) 12 [0] wBody_12 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨228, by decide⟩ ⟨226, by decide⟩ (by decide) (tr_notSq_b32 ⟨226, by decide⟩ (by change (octets (transDig ⟨224, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨228, by decide⟩ ⟨224, by decide⟩ (by decide) (tr_notSq_len ⟨224, by decide⟩ (by change (octets (transDig ⟨223, by decide⟩) ++ wFrame_11).length > 35; rw [List.length_append, octets_len, wFrame_len_11]; decide)))).trans ?_
    refine (back_succ _ 5 5 224 223 221 (transDig ⟨223, by decide⟩) (transDig ⟨221, by decide⟩) _ _
      (framed_of_frame (transDig ⟨223, by decide⟩) 11 [0] wBody_11 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨228, by decide⟩ ⟨223, by decide⟩ (by decide) (tr_notSq_b32 ⟨223, by decide⟩ (by change (octets (transDig ⟨221, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨228, by decide⟩ ⟨221, by decide⟩ (by decide) (tr_notSq_len ⟨221, by decide⟩ (by change (octets (transDig ⟨220, by decide⟩) ++ wFrame_10).length > 35; rw [List.length_append, octets_len, wFrame_len_10]; decide)))).trans ?_
    refine (back_succ _ 5 4 221 220 218 (transDig ⟨220, by decide⟩) (transDig ⟨218, by decide⟩) _ _
      (framed_of_frame (transDig ⟨220, by decide⟩) 10 [0] wBody_10 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨228, by decide⟩ ⟨220, by decide⟩ (by decide) (tr_notSq_b32 ⟨220, by decide⟩ (by change (octets (transDig ⟨218, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨228, by decide⟩ ⟨218, by decide⟩ (by decide) (tr_notSq_len ⟨218, by decide⟩ (by change (octets (transDig ⟨217, by decide⟩) ++ wFrame_9).length > 35; rw [List.length_append, octets_len, wFrame_len_9]; decide)))).trans ?_
    refine (back_succ _ 5 3 218 217 215 (transDig ⟨217, by decide⟩) (transDig ⟨215, by decide⟩) _ _
      (framed_of_frame (transDig ⟨217, by decide⟩) 9 [0] wBody_9 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨228, by decide⟩ ⟨217, by decide⟩ (by decide) (tr_notSq_b32 ⟨217, by decide⟩ (by change (octets (transDig ⟨215, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨228, by decide⟩ ⟨215, by decide⟩ (by decide) (tr_notSq_len ⟨215, by decide⟩ (by change (octets (transDig ⟨214, by decide⟩) ++ wFrame_8).length > 35; rw [List.length_append, octets_len, wFrame_len_8]; decide)))).trans ?_
    refine (back_succ _ 5 2 215 214 212 (transDig ⟨214, by decide⟩) (transDig ⟨212, by decide⟩) _ _
      (framed_of_frame (transDig ⟨214, by decide⟩) 8 [0] wBody_8 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨228, by decide⟩ ⟨214, by decide⟩ (by decide) (tr_notSq_b32 ⟨214, by decide⟩ (by change (octets (transDig ⟨212, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨228, by decide⟩ ⟨212, by decide⟩ (by decide) (tr_notSq_len ⟨212, by decide⟩ (by change (octets (transDig ⟨211, by decide⟩) ++ wFrame_7).length > 35; rw [List.length_append, octets_len, wFrame_len_7]; decide)))).trans ?_
    refine (back_succ _ 5 1 212 211 209 (transDig ⟨211, by decide⟩) (transDig ⟨209, by decide⟩) _ _
      (framed_of_frame (transDig ⟨211, by decide⟩) 7 [0] wBody_7 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨228, by decide⟩ ⟨211, by decide⟩ (by decide) (tr_notSq_b32 ⟨211, by decide⟩ (by change (octets (transDig ⟨209, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨228, by decide⟩ ⟨209, by decide⟩ (by decide) (tr_notSq_len ⟨209, by decide⟩ (by change (octets (transDig ⟨208, by decide⟩) ++ wFrame_6).length > 35; rw [List.length_append, octets_len, wFrame_len_6]; decide)))).trans ?_
    refine (back_succ _ 5 0 209 208 206 (transDig ⟨208, by decide⟩) (transDig ⟨206, by decide⟩) _ _
      (framed_of_frame (transDig ⟨208, by decide⟩) 6 [0] wBody_6 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨228, by decide⟩ ⟨208, by decide⟩ (by decide) (tr_notSq_b32 ⟨208, by decide⟩ (by change (octets (transDig ⟨206, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨228, by decide⟩ ⟨206, by decide⟩ (by decide) (tr_notSq_len ⟨206, by decide⟩ (by change (octets (transDig ⟨205, by decide⟩) ++ wFrame_5).length > 35; rw [List.length_append, octets_len, wFrame_len_5]; decide)))).trans ?_
    exact back_zero_eq _ 206 _ (framed_of_frame (transDig ⟨205, by decide⟩) 5 [0] wBody_5 0 (by decide) rfl)
  · change Exchange.slot v2EquivF_comp 12 ((octets (transDig ⟨227, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 12 [1] 0 .equality ⟨7, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_231 :
    route v2EquivF_comp tr (⟨231, by decide⟩ : Fin 2535) =
      some ((⟨206, by decide⟩ : Fin 2535), ⟨.equality, ⟨8, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨231, by decide⟩ _ _ (tr_entry_trans ⟨231, by decide⟩) 206 13 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨231, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨230, by decide⟩) ++ [1]) 0) 0 8 = some (206, 13, 0)
    rw [digest_octets_append]
    refine locate_stop_eq _ (transDig ⟨230, by decide⟩) 230 206 13 7 _
      (tr_prod_before ⟨231, by decide⟩ ⟨230, by decide⟩ (by decide) (tr_notSq_len ⟨230, by decide⟩ (by change (octets (transDig ⟨229, by decide⟩) ++ wFrame_13).length > 35; rw [List.length_append, octets_len, wFrame_len_13]; decide)))
      (by change (octets (transDig ⟨229, by decide⟩) ++ wFrame_13).drop 32 ≠ [2]; unfold wFrame_13; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 13 _) (by change Exchange.row (octets (transDig ⟨229, by decide⟩) ++ wFrame_13) = 13; unfold wFrame_13; rw [List.append_assoc]; exact row_of_frame _ 13 (by decide) _) (framed_of_frame (transDig ⟨229, by decide⟩) 13 [0] wBody_13 0 (by decide) rfl) (by decide) (by decide) ?_
    refine (back_succ _ 5 7 230 229 227 (transDig ⟨229, by decide⟩) (transDig ⟨227, by decide⟩) _ _
      (framed_of_frame (transDig ⟨229, by decide⟩) 13 [0] wBody_13 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨231, by decide⟩ ⟨229, by decide⟩ (by decide) (tr_notSq_b32 ⟨229, by decide⟩ (by change (octets (transDig ⟨227, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨231, by decide⟩ ⟨227, by decide⟩ (by decide) (tr_notSq_len ⟨227, by decide⟩ (by change (octets (transDig ⟨226, by decide⟩) ++ wFrame_12).length > 35; rw [List.length_append, octets_len, wFrame_len_12]; decide)))).trans ?_
    refine (back_succ _ 5 6 227 226 224 (transDig ⟨226, by decide⟩) (transDig ⟨224, by decide⟩) _ _
      (framed_of_frame (transDig ⟨226, by decide⟩) 12 [0] wBody_12 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨231, by decide⟩ ⟨226, by decide⟩ (by decide) (tr_notSq_b32 ⟨226, by decide⟩ (by change (octets (transDig ⟨224, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨231, by decide⟩ ⟨224, by decide⟩ (by decide) (tr_notSq_len ⟨224, by decide⟩ (by change (octets (transDig ⟨223, by decide⟩) ++ wFrame_11).length > 35; rw [List.length_append, octets_len, wFrame_len_11]; decide)))).trans ?_
    refine (back_succ _ 5 5 224 223 221 (transDig ⟨223, by decide⟩) (transDig ⟨221, by decide⟩) _ _
      (framed_of_frame (transDig ⟨223, by decide⟩) 11 [0] wBody_11 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨231, by decide⟩ ⟨223, by decide⟩ (by decide) (tr_notSq_b32 ⟨223, by decide⟩ (by change (octets (transDig ⟨221, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨231, by decide⟩ ⟨221, by decide⟩ (by decide) (tr_notSq_len ⟨221, by decide⟩ (by change (octets (transDig ⟨220, by decide⟩) ++ wFrame_10).length > 35; rw [List.length_append, octets_len, wFrame_len_10]; decide)))).trans ?_
    refine (back_succ _ 5 4 221 220 218 (transDig ⟨220, by decide⟩) (transDig ⟨218, by decide⟩) _ _
      (framed_of_frame (transDig ⟨220, by decide⟩) 10 [0] wBody_10 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨231, by decide⟩ ⟨220, by decide⟩ (by decide) (tr_notSq_b32 ⟨220, by decide⟩ (by change (octets (transDig ⟨218, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨231, by decide⟩ ⟨218, by decide⟩ (by decide) (tr_notSq_len ⟨218, by decide⟩ (by change (octets (transDig ⟨217, by decide⟩) ++ wFrame_9).length > 35; rw [List.length_append, octets_len, wFrame_len_9]; decide)))).trans ?_
    refine (back_succ _ 5 3 218 217 215 (transDig ⟨217, by decide⟩) (transDig ⟨215, by decide⟩) _ _
      (framed_of_frame (transDig ⟨217, by decide⟩) 9 [0] wBody_9 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨231, by decide⟩ ⟨217, by decide⟩ (by decide) (tr_notSq_b32 ⟨217, by decide⟩ (by change (octets (transDig ⟨215, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨231, by decide⟩ ⟨215, by decide⟩ (by decide) (tr_notSq_len ⟨215, by decide⟩ (by change (octets (transDig ⟨214, by decide⟩) ++ wFrame_8).length > 35; rw [List.length_append, octets_len, wFrame_len_8]; decide)))).trans ?_
    refine (back_succ _ 5 2 215 214 212 (transDig ⟨214, by decide⟩) (transDig ⟨212, by decide⟩) _ _
      (framed_of_frame (transDig ⟨214, by decide⟩) 8 [0] wBody_8 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨231, by decide⟩ ⟨214, by decide⟩ (by decide) (tr_notSq_b32 ⟨214, by decide⟩ (by change (octets (transDig ⟨212, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨231, by decide⟩ ⟨212, by decide⟩ (by decide) (tr_notSq_len ⟨212, by decide⟩ (by change (octets (transDig ⟨211, by decide⟩) ++ wFrame_7).length > 35; rw [List.length_append, octets_len, wFrame_len_7]; decide)))).trans ?_
    refine (back_succ _ 5 1 212 211 209 (transDig ⟨211, by decide⟩) (transDig ⟨209, by decide⟩) _ _
      (framed_of_frame (transDig ⟨211, by decide⟩) 7 [0] wBody_7 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨231, by decide⟩ ⟨211, by decide⟩ (by decide) (tr_notSq_b32 ⟨211, by decide⟩ (by change (octets (transDig ⟨209, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨231, by decide⟩ ⟨209, by decide⟩ (by decide) (tr_notSq_len ⟨209, by decide⟩ (by change (octets (transDig ⟨208, by decide⟩) ++ wFrame_6).length > 35; rw [List.length_append, octets_len, wFrame_len_6]; decide)))).trans ?_
    refine (back_succ _ 5 0 209 208 206 (transDig ⟨208, by decide⟩) (transDig ⟨206, by decide⟩) _ _
      (framed_of_frame (transDig ⟨208, by decide⟩) 6 [0] wBody_6 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨231, by decide⟩ ⟨208, by decide⟩ (by decide) (tr_notSq_b32 ⟨208, by decide⟩ (by change (octets (transDig ⟨206, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨231, by decide⟩ ⟨206, by decide⟩ (by decide) (tr_notSq_len ⟨206, by decide⟩ (by change (octets (transDig ⟨205, by decide⟩) ++ wFrame_5).length > 35; rw [List.length_append, octets_len, wFrame_len_5]; decide)))).trans ?_
    exact back_zero_eq _ 206 _ (framed_of_frame (transDig ⟨205, by decide⟩) 5 [0] wBody_5 0 (by decide) rfl)
  · change Exchange.slot v2EquivF_comp 13 ((octets (transDig ⟨230, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 13 [1] 0 .equality ⟨8, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_234 :
    route v2EquivF_comp tr (⟨234, by decide⟩ : Fin 2535) =
      some ((⟨206, by decide⟩ : Fin 2535), ⟨.equality, ⟨9, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨234, by decide⟩ _ _ (tr_entry_trans ⟨234, by decide⟩) 206 14 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨234, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨233, by decide⟩) ++ [1]) 0) 0 8 = some (206, 14, 0)
    rw [digest_octets_append]
    refine locate_stop_eq _ (transDig ⟨233, by decide⟩) 233 206 14 7 _
      (tr_prod_before ⟨234, by decide⟩ ⟨233, by decide⟩ (by decide) (tr_notSq_len ⟨233, by decide⟩ (by change (octets (transDig ⟨232, by decide⟩) ++ wFrame_14).length > 35; rw [List.length_append, octets_len, wFrame_len_14]; decide)))
      (by change (octets (transDig ⟨232, by decide⟩) ++ wFrame_14).drop 32 ≠ [2]; unfold wFrame_14; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 14 _) (by change Exchange.row (octets (transDig ⟨232, by decide⟩) ++ wFrame_14) = 14; unfold wFrame_14; rw [List.append_assoc]; exact row_of_frame _ 14 (by decide) _) (framed_of_frame (transDig ⟨232, by decide⟩) 14 [0] wBody_14 0 (by decide) rfl) (by decide) (by decide) ?_
    refine (back_succ _ 5 8 233 232 230 (transDig ⟨232, by decide⟩) (transDig ⟨230, by decide⟩) _ _
      (framed_of_frame (transDig ⟨232, by decide⟩) 14 [0] wBody_14 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨234, by decide⟩ ⟨232, by decide⟩ (by decide) (tr_notSq_b32 ⟨232, by decide⟩ (by change (octets (transDig ⟨230, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨234, by decide⟩ ⟨230, by decide⟩ (by decide) (tr_notSq_len ⟨230, by decide⟩ (by change (octets (transDig ⟨229, by decide⟩) ++ wFrame_13).length > 35; rw [List.length_append, octets_len, wFrame_len_13]; decide)))).trans ?_
    refine (back_succ _ 5 7 230 229 227 (transDig ⟨229, by decide⟩) (transDig ⟨227, by decide⟩) _ _
      (framed_of_frame (transDig ⟨229, by decide⟩) 13 [0] wBody_13 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨234, by decide⟩ ⟨229, by decide⟩ (by decide) (tr_notSq_b32 ⟨229, by decide⟩ (by change (octets (transDig ⟨227, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨234, by decide⟩ ⟨227, by decide⟩ (by decide) (tr_notSq_len ⟨227, by decide⟩ (by change (octets (transDig ⟨226, by decide⟩) ++ wFrame_12).length > 35; rw [List.length_append, octets_len, wFrame_len_12]; decide)))).trans ?_
    refine (back_succ _ 5 6 227 226 224 (transDig ⟨226, by decide⟩) (transDig ⟨224, by decide⟩) _ _
      (framed_of_frame (transDig ⟨226, by decide⟩) 12 [0] wBody_12 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨234, by decide⟩ ⟨226, by decide⟩ (by decide) (tr_notSq_b32 ⟨226, by decide⟩ (by change (octets (transDig ⟨224, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨234, by decide⟩ ⟨224, by decide⟩ (by decide) (tr_notSq_len ⟨224, by decide⟩ (by change (octets (transDig ⟨223, by decide⟩) ++ wFrame_11).length > 35; rw [List.length_append, octets_len, wFrame_len_11]; decide)))).trans ?_
    refine (back_succ _ 5 5 224 223 221 (transDig ⟨223, by decide⟩) (transDig ⟨221, by decide⟩) _ _
      (framed_of_frame (transDig ⟨223, by decide⟩) 11 [0] wBody_11 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨234, by decide⟩ ⟨223, by decide⟩ (by decide) (tr_notSq_b32 ⟨223, by decide⟩ (by change (octets (transDig ⟨221, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨234, by decide⟩ ⟨221, by decide⟩ (by decide) (tr_notSq_len ⟨221, by decide⟩ (by change (octets (transDig ⟨220, by decide⟩) ++ wFrame_10).length > 35; rw [List.length_append, octets_len, wFrame_len_10]; decide)))).trans ?_
    refine (back_succ _ 5 4 221 220 218 (transDig ⟨220, by decide⟩) (transDig ⟨218, by decide⟩) _ _
      (framed_of_frame (transDig ⟨220, by decide⟩) 10 [0] wBody_10 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨234, by decide⟩ ⟨220, by decide⟩ (by decide) (tr_notSq_b32 ⟨220, by decide⟩ (by change (octets (transDig ⟨218, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨234, by decide⟩ ⟨218, by decide⟩ (by decide) (tr_notSq_len ⟨218, by decide⟩ (by change (octets (transDig ⟨217, by decide⟩) ++ wFrame_9).length > 35; rw [List.length_append, octets_len, wFrame_len_9]; decide)))).trans ?_
    refine (back_succ _ 5 3 218 217 215 (transDig ⟨217, by decide⟩) (transDig ⟨215, by decide⟩) _ _
      (framed_of_frame (transDig ⟨217, by decide⟩) 9 [0] wBody_9 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨234, by decide⟩ ⟨217, by decide⟩ (by decide) (tr_notSq_b32 ⟨217, by decide⟩ (by change (octets (transDig ⟨215, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨234, by decide⟩ ⟨215, by decide⟩ (by decide) (tr_notSq_len ⟨215, by decide⟩ (by change (octets (transDig ⟨214, by decide⟩) ++ wFrame_8).length > 35; rw [List.length_append, octets_len, wFrame_len_8]; decide)))).trans ?_
    refine (back_succ _ 5 2 215 214 212 (transDig ⟨214, by decide⟩) (transDig ⟨212, by decide⟩) _ _
      (framed_of_frame (transDig ⟨214, by decide⟩) 8 [0] wBody_8 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨234, by decide⟩ ⟨214, by decide⟩ (by decide) (tr_notSq_b32 ⟨214, by decide⟩ (by change (octets (transDig ⟨212, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨234, by decide⟩ ⟨212, by decide⟩ (by decide) (tr_notSq_len ⟨212, by decide⟩ (by change (octets (transDig ⟨211, by decide⟩) ++ wFrame_7).length > 35; rw [List.length_append, octets_len, wFrame_len_7]; decide)))).trans ?_
    refine (back_succ _ 5 1 212 211 209 (transDig ⟨211, by decide⟩) (transDig ⟨209, by decide⟩) _ _
      (framed_of_frame (transDig ⟨211, by decide⟩) 7 [0] wBody_7 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨234, by decide⟩ ⟨211, by decide⟩ (by decide) (tr_notSq_b32 ⟨211, by decide⟩ (by change (octets (transDig ⟨209, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨234, by decide⟩ ⟨209, by decide⟩ (by decide) (tr_notSq_len ⟨209, by decide⟩ (by change (octets (transDig ⟨208, by decide⟩) ++ wFrame_6).length > 35; rw [List.length_append, octets_len, wFrame_len_6]; decide)))).trans ?_
    refine (back_succ _ 5 0 209 208 206 (transDig ⟨208, by decide⟩) (transDig ⟨206, by decide⟩) _ _
      (framed_of_frame (transDig ⟨208, by decide⟩) 6 [0] wBody_6 0 (by decide) rfl) (digest_octets_append _ _)
      (tr_prod_before ⟨234, by decide⟩ ⟨208, by decide⟩ (by decide) (tr_notSq_b32 ⟨208, by decide⟩ (by change (octets (transDig ⟨206, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))
      (tr_prod_before ⟨234, by decide⟩ ⟨206, by decide⟩ (by decide) (tr_notSq_len ⟨206, by decide⟩ (by change (octets (transDig ⟨205, by decide⟩) ++ wFrame_5).length > 35; rw [List.length_append, octets_len, wFrame_len_5]; decide)))).trans ?_
    exact back_zero_eq _ 206 _ (framed_of_frame (transDig ⟨205, by decide⟩) 5 [0] wBody_5 0 (by decide) rfl)
  · change Exchange.slot v2EquivF_comp 14 ((octets (transDig ⟨233, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 14 [1] 0 .equality ⟨9, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_237 :
    route v2EquivF_comp tr (⟨237, by decide⟩ : Fin 2535) =
      some ((⟨236, by decide⟩ : Fin 2535), ⟨.mu, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨237, by decide⟩ _ _ (tr_entry_trans ⟨237, by decide⟩) 236 15 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨237, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨236, by decide⟩) ++ [1]) 0) 0 8 = some (236, 15, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨236, by decide⟩) 236 15 0 7 _
      (tr_prod_before ⟨237, by decide⟩ ⟨236, by decide⟩ (by decide) (tr_notSq_len ⟨236, by decide⟩ (by change (octets (transDig ⟨235, by decide⟩) ++ wFrame_15).length > 35; rw [List.length_append, octets_len, wFrame_len_15]; decide)))
      (by change (octets (transDig ⟨235, by decide⟩) ++ wFrame_15).drop 32 ≠ [2]; unfold wFrame_15; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 15 _) (by change Exchange.row (octets (transDig ⟨235, by decide⟩) ++ wFrame_15) = 15; unfold wFrame_15; rw [List.append_assoc]; exact row_of_frame _ 15 (by decide) _) (framed_of_frame (transDig ⟨235, by decide⟩) 15 [0] wBody_15 0 (by decide) rfl) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 15 ((octets (transDig ⟨236, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 15 [1] 0 .mu ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_240 :
    route v2EquivF_comp tr (⟨240, by decide⟩ : Fin 2535) =
      some ((⟨239, by decide⟩ : Fin 2535), ⟨.eta, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨240, by decide⟩ _ _ (tr_entry_trans ⟨240, by decide⟩) 239 16 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨240, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨239, by decide⟩) ++ [1]) 0) 0 8 = some (239, 16, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨239, by decide⟩) 239 16 0 7 _
      (tr_prod_before ⟨240, by decide⟩ ⟨239, by decide⟩ (by decide) (tr_notSq_len ⟨239, by decide⟩ (by change (octets (transDig ⟨238, by decide⟩) ++ wFrame_16).length > 35; rw [List.length_append, octets_len, wFrame_len_16]; decide)))
      (by change (octets (transDig ⟨238, by decide⟩) ++ wFrame_16).drop 32 ≠ [2]; unfold wFrame_16; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 16 _) (by change Exchange.row (octets (transDig ⟨238, by decide⟩) ++ wFrame_16) = 16; unfold wFrame_16; rw [List.append_assoc]; exact row_of_frame _ 16 (by decide) _) (framed_of_frame (transDig ⟨238, by decide⟩) 16 [2] wBody_16 20 (by decide) (by unfold wBody_16; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 16 ((octets (transDig ⟨239, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 16 [1] 0 .eta ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_243 :
    route v2EquivF_comp tr (⟨243, by decide⟩ : Fin 2535) =
      some ((⟨242, by decide⟩ : Fin 2535), ⟨.masked, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨243, by decide⟩ _ _ (tr_entry_trans ⟨243, by decide⟩) 242 17 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨243, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨242, by decide⟩) ++ [1]) 0) 0 8 = some (242, 17, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨242, by decide⟩) 242 17 0 7 _
      (tr_prod_before ⟨243, by decide⟩ ⟨242, by decide⟩ (by decide) (tr_notSq_len ⟨242, by decide⟩ (by change (octets (transDig ⟨241, by decide⟩) ++ wFrame_17).length > 35; rw [List.length_append, octets_len, wFrame_len_17]; decide)))
      (by change (octets (transDig ⟨241, by decide⟩) ++ wFrame_17).drop 32 ≠ [2]; unfold wFrame_17; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 17 _) (by change Exchange.row (octets (transDig ⟨241, by decide⟩) ++ wFrame_17) = 17; unfold wFrame_17; rw [List.append_assoc]; exact row_of_frame _ 17 (by decide) _) (framed_of_frame (transDig ⟨241, by decide⟩) 17 [2] wBody_17 540 (by decide) (by unfold wBody_17; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 17 ((octets (transDig ⟨242, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 17 [1] 0 .masked ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_246 :
    route v2EquivF_comp tr (⟨246, by decide⟩ : Fin 2535) =
      some ((⟨245, by decide⟩ : Fin 2535), ⟨.masked, ⟨1, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨246, by decide⟩ _ _ (tr_entry_trans ⟨246, by decide⟩) 245 18 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨246, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨245, by decide⟩) ++ [1]) 0) 0 8 = some (245, 18, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨245, by decide⟩) 245 18 0 7 _
      (tr_prod_before ⟨246, by decide⟩ ⟨245, by decide⟩ (by decide) (tr_notSq_len ⟨245, by decide⟩ (by change (octets (transDig ⟨244, by decide⟩) ++ wFrame_18).length > 35; rw [List.length_append, octets_len, wFrame_len_18]; decide)))
      (by change (octets (transDig ⟨244, by decide⟩) ++ wFrame_18).drop 32 ≠ [2]; unfold wFrame_18; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 18 _) (by change Exchange.row (octets (transDig ⟨244, by decide⟩) ++ wFrame_18) = 18; unfold wFrame_18; rw [List.append_assoc]; exact row_of_frame _ 18 (by decide) _) (framed_of_frame (transDig ⟨244, by decide⟩) 18 [2] wBody_18 540 (by decide) (by unfold wBody_18; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 18 ((octets (transDig ⟨245, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 18 [1] 0 .masked ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_249 :
    route v2EquivF_comp tr (⟨249, by decide⟩ : Fin 2535) =
      some ((⟨248, by decide⟩ : Fin 2535), ⟨.masked, ⟨2, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨249, by decide⟩ _ _ (tr_entry_trans ⟨249, by decide⟩) 248 19 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨249, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨248, by decide⟩) ++ [1]) 0) 0 8 = some (248, 19, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨248, by decide⟩) 248 19 0 7 _
      (tr_prod_before ⟨249, by decide⟩ ⟨248, by decide⟩ (by decide) (tr_notSq_len ⟨248, by decide⟩ (by change (octets (transDig ⟨247, by decide⟩) ++ wFrame_19).length > 35; rw [List.length_append, octets_len, wFrame_len_19]; decide)))
      (by change (octets (transDig ⟨247, by decide⟩) ++ wFrame_19).drop 32 ≠ [2]; unfold wFrame_19; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 19 _) (by change Exchange.row (octets (transDig ⟨247, by decide⟩) ++ wFrame_19) = 19; unfold wFrame_19; rw [List.append_assoc]; exact row_of_frame _ 19 (by decide) _) (framed_of_frame (transDig ⟨247, by decide⟩) 19 [2] wBody_19 540 (by decide) (by unfold wBody_19; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 19 ((octets (transDig ⟨248, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 19 [1] 0 .masked ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_252 :
    route v2EquivF_comp tr (⟨252, by decide⟩ : Fin 2535) =
      some ((⟨251, by decide⟩ : Fin 2535), ⟨.masked, ⟨3, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨252, by decide⟩ _ _ (tr_entry_trans ⟨252, by decide⟩) 251 20 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨252, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨251, by decide⟩) ++ [1]) 0) 0 8 = some (251, 20, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨251, by decide⟩) 251 20 0 7 _
      (tr_prod_before ⟨252, by decide⟩ ⟨251, by decide⟩ (by decide) (tr_notSq_len ⟨251, by decide⟩ (by change (octets (transDig ⟨250, by decide⟩) ++ wFrame_20).length > 35; rw [List.length_append, octets_len, wFrame_len_20]; decide)))
      (by change (octets (transDig ⟨250, by decide⟩) ++ wFrame_20).drop 32 ≠ [2]; unfold wFrame_20; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 20 _) (by change Exchange.row (octets (transDig ⟨250, by decide⟩) ++ wFrame_20) = 20; unfold wFrame_20; rw [List.append_assoc]; exact row_of_frame _ 20 (by decide) _) (framed_of_frame (transDig ⟨250, by decide⟩) 20 [2] wBody_20 540 (by decide) (by unfold wBody_20; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 20 ((octets (transDig ⟨251, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 20 [1] 0 .masked ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_255 :
    route v2EquivF_comp tr (⟨255, by decide⟩ : Fin 2535) =
      some ((⟨254, by decide⟩ : Fin 2535), ⟨.masked, ⟨4, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨255, by decide⟩ _ _ (tr_entry_trans ⟨255, by decide⟩) 254 21 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨255, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨254, by decide⟩) ++ [1]) 0) 0 8 = some (254, 21, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨254, by decide⟩) 254 21 0 7 _
      (tr_prod_before ⟨255, by decide⟩ ⟨254, by decide⟩ (by decide) (tr_notSq_len ⟨254, by decide⟩ (by change (octets (transDig ⟨253, by decide⟩) ++ wFrame_21).length > 35; rw [List.length_append, octets_len, wFrame_len_21]; decide)))
      (by change (octets (transDig ⟨253, by decide⟩) ++ wFrame_21).drop 32 ≠ [2]; unfold wFrame_21; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 21 _) (by change Exchange.row (octets (transDig ⟨253, by decide⟩) ++ wFrame_21) = 21; unfold wFrame_21; rw [List.append_assoc]; exact row_of_frame _ 21 (by decide) _) (framed_of_frame (transDig ⟨253, by decide⟩) 21 [2] wBody_21 540 (by decide) (by unfold wBody_21; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 21 ((octets (transDig ⟨254, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 21 [1] 0 .masked ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_258 :
    route v2EquivF_comp tr (⟨258, by decide⟩ : Fin 2535) =
      some ((⟨257, by decide⟩ : Fin 2535), ⟨.masked, ⟨5, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨258, by decide⟩ _ _ (tr_entry_trans ⟨258, by decide⟩) 257 22 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨258, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨257, by decide⟩) ++ [1]) 0) 0 8 = some (257, 22, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨257, by decide⟩) 257 22 0 7 _
      (tr_prod_before ⟨258, by decide⟩ ⟨257, by decide⟩ (by decide) (tr_notSq_len ⟨257, by decide⟩ (by change (octets (transDig ⟨256, by decide⟩) ++ wFrame_22).length > 35; rw [List.length_append, octets_len, wFrame_len_22]; decide)))
      (by change (octets (transDig ⟨256, by decide⟩) ++ wFrame_22).drop 32 ≠ [2]; unfold wFrame_22; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 22 _) (by change Exchange.row (octets (transDig ⟨256, by decide⟩) ++ wFrame_22) = 22; unfold wFrame_22; rw [List.append_assoc]; exact row_of_frame _ 22 (by decide) _) (framed_of_frame (transDig ⟨256, by decide⟩) 22 [2] wBody_22 540 (by decide) (by unfold wBody_22; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 22 ((octets (transDig ⟨257, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 22 [1] 0 .masked ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_261 :
    route v2EquivF_comp tr (⟨261, by decide⟩ : Fin 2535) =
      some ((⟨260, by decide⟩ : Fin 2535), ⟨.masked, ⟨6, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨261, by decide⟩ _ _ (tr_entry_trans ⟨261, by decide⟩) 260 23 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨261, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨260, by decide⟩) ++ [1]) 0) 0 8 = some (260, 23, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨260, by decide⟩) 260 23 0 7 _
      (tr_prod_before ⟨261, by decide⟩ ⟨260, by decide⟩ (by decide) (tr_notSq_len ⟨260, by decide⟩ (by change (octets (transDig ⟨259, by decide⟩) ++ wFrame_23).length > 35; rw [List.length_append, octets_len, wFrame_len_23]; decide)))
      (by change (octets (transDig ⟨259, by decide⟩) ++ wFrame_23).drop 32 ≠ [2]; unfold wFrame_23; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 23 _) (by change Exchange.row (octets (transDig ⟨259, by decide⟩) ++ wFrame_23) = 23; unfold wFrame_23; rw [List.append_assoc]; exact row_of_frame _ 23 (by decide) _) (framed_of_frame (transDig ⟨259, by decide⟩) 23 [2] wBody_23 540 (by decide) (by unfold wBody_23; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 23 ((octets (transDig ⟨260, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 23 [1] 0 .masked ⟨6, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_264 :
    route v2EquivF_comp tr (⟨264, by decide⟩ : Fin 2535) =
      some ((⟨263, by decide⟩ : Fin 2535), ⟨.masked, ⟨7, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨264, by decide⟩ _ _ (tr_entry_trans ⟨264, by decide⟩) 263 24 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨264, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨263, by decide⟩) ++ [1]) 0) 0 8 = some (263, 24, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨263, by decide⟩) 263 24 0 7 _
      (tr_prod_before ⟨264, by decide⟩ ⟨263, by decide⟩ (by decide) (tr_notSq_len ⟨263, by decide⟩ (by change (octets (transDig ⟨262, by decide⟩) ++ wFrame_24).length > 35; rw [List.length_append, octets_len, wFrame_len_24]; decide)))
      (by change (octets (transDig ⟨262, by decide⟩) ++ wFrame_24).drop 32 ≠ [2]; unfold wFrame_24; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 24 _) (by change Exchange.row (octets (transDig ⟨262, by decide⟩) ++ wFrame_24) = 24; unfold wFrame_24; rw [List.append_assoc]; exact row_of_frame _ 24 (by decide) _) (framed_of_frame (transDig ⟨262, by decide⟩) 24 [2] wBody_24 540 (by decide) (by unfold wBody_24; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 24 ((octets (transDig ⟨263, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 24 [1] 0 .masked ⟨7, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_267 :
    route v2EquivF_comp tr (⟨267, by decide⟩ : Fin 2535) =
      some ((⟨266, by decide⟩ : Fin 2535), ⟨.masked, ⟨8, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨267, by decide⟩ _ _ (tr_entry_trans ⟨267, by decide⟩) 266 25 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨267, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨266, by decide⟩) ++ [1]) 0) 0 8 = some (266, 25, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨266, by decide⟩) 266 25 0 7 _
      (tr_prod_before ⟨267, by decide⟩ ⟨266, by decide⟩ (by decide) (tr_notSq_len ⟨266, by decide⟩ (by change (octets (transDig ⟨265, by decide⟩) ++ wFrame_25).length > 35; rw [List.length_append, octets_len, wFrame_len_25]; decide)))
      (by change (octets (transDig ⟨265, by decide⟩) ++ wFrame_25).drop 32 ≠ [2]; unfold wFrame_25; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 25 _) (by change Exchange.row (octets (transDig ⟨265, by decide⟩) ++ wFrame_25) = 25; unfold wFrame_25; rw [List.append_assoc]; exact row_of_frame _ 25 (by decide) _) (framed_of_frame (transDig ⟨265, by decide⟩) 25 [2] wBody_25 540 (by decide) (by unfold wBody_25; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 25 ((octets (transDig ⟨266, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 25 [1] 0 .masked ⟨8, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_270 :
    route v2EquivF_comp tr (⟨270, by decide⟩ : Fin 2535) =
      some ((⟨269, by decide⟩ : Fin 2535), ⟨.masked, ⟨9, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨270, by decide⟩ _ _ (tr_entry_trans ⟨270, by decide⟩) 269 26 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨270, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨269, by decide⟩) ++ [1]) 0) 0 8 = some (269, 26, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨269, by decide⟩) 269 26 0 7 _
      (tr_prod_before ⟨270, by decide⟩ ⟨269, by decide⟩ (by decide) (tr_notSq_len ⟨269, by decide⟩ (by change (octets (transDig ⟨268, by decide⟩) ++ wFrame_26).length > 35; rw [List.length_append, octets_len, wFrame_len_26]; decide)))
      (by change (octets (transDig ⟨268, by decide⟩) ++ wFrame_26).drop 32 ≠ [2]; unfold wFrame_26; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 26 _) (by change Exchange.row (octets (transDig ⟨268, by decide⟩) ++ wFrame_26) = 26; unfold wFrame_26; rw [List.append_assoc]; exact row_of_frame _ 26 (by decide) _) (framed_of_frame (transDig ⟨268, by decide⟩) 26 [2] wBody_26 540 (by decide) (by unfold wBody_26; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 26 ((octets (transDig ⟨269, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 26 [1] 0 .masked ⟨9, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_273 :
    route v2EquivF_comp tr (⟨273, by decide⟩ : Fin 2535) =
      some ((⟨272, by decide⟩ : Fin 2535), ⟨.ood, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨273, by decide⟩ _ _ (tr_entry_trans ⟨273, by decide⟩) 272 27 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨273, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨272, by decide⟩) ++ [1, 0, 0]) 0) 0 8 = some (272, 27, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨272, by decide⟩) 272 27 0 7 _
      (tr_prod_before ⟨273, by decide⟩ ⟨272, by decide⟩ (by decide) (tr_notSq_len ⟨272, by decide⟩ (by change (octets (transDig ⟨271, by decide⟩) ++ wFrame_27).length > 35; rw [List.length_append, octets_len, wFrame_len_27]; decide)))
      (by change (octets (transDig ⟨271, by decide⟩) ++ wFrame_27).drop 32 ≠ [2]; unfold wFrame_27; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 27 _) (by change Exchange.row (octets (transDig ⟨271, by decide⟩) ++ wFrame_27) = 27; unfold wFrame_27; rw [List.append_assoc]; exact row_of_frame _ 27 (by decide) _) (framed_of_frame (transDig ⟨271, by decide⟩) 27 [3] wBody_27 2400 (by decide) (by unfold wBody_27; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 27 ((octets (transDig ⟨272, by decide⟩) ++ [1, 0, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 27 [1, 0, 0] 0 .ood ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_274 :
    route v2EquivF_comp tr (⟨274, by decide⟩ : Fin 2535) =
      some ((⟨272, by decide⟩ : Fin 2535), ⟨.ood, ⟨1, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨274, by decide⟩ _ _ (tr_entry_trans ⟨274, by decide⟩) 272 27 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨274, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨272, by decide⟩) ++ [1, 1, 0]) 0) 0 8 = some (272, 27, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨272, by decide⟩) 272 27 0 7 _
      (tr_prod_before ⟨274, by decide⟩ ⟨272, by decide⟩ (by decide) (tr_notSq_len ⟨272, by decide⟩ (by change (octets (transDig ⟨271, by decide⟩) ++ wFrame_27).length > 35; rw [List.length_append, octets_len, wFrame_len_27]; decide)))
      (by change (octets (transDig ⟨271, by decide⟩) ++ wFrame_27).drop 32 ≠ [2]; unfold wFrame_27; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 27 _) (by change Exchange.row (octets (transDig ⟨271, by decide⟩) ++ wFrame_27) = 27; unfold wFrame_27; rw [List.append_assoc]; exact row_of_frame _ 27 (by decide) _) (framed_of_frame (transDig ⟨271, by decide⟩) 27 [3] wBody_27 2400 (by decide) (by unfold wBody_27; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 27 ((octets (transDig ⟨272, by decide⟩) ++ [1, 1, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 27 [1, 1, 0] 0 .ood ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_275 :
    route v2EquivF_comp tr (⟨275, by decide⟩ : Fin 2535) =
      some ((⟨272, by decide⟩ : Fin 2535), ⟨.ood, ⟨2, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨275, by decide⟩ _ _ (tr_entry_trans ⟨275, by decide⟩) 272 27 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨275, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨272, by decide⟩) ++ [1, 2, 0]) 0) 0 8 = some (272, 27, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨272, by decide⟩) 272 27 0 7 _
      (tr_prod_before ⟨275, by decide⟩ ⟨272, by decide⟩ (by decide) (tr_notSq_len ⟨272, by decide⟩ (by change (octets (transDig ⟨271, by decide⟩) ++ wFrame_27).length > 35; rw [List.length_append, octets_len, wFrame_len_27]; decide)))
      (by change (octets (transDig ⟨271, by decide⟩) ++ wFrame_27).drop 32 ≠ [2]; unfold wFrame_27; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 27 _) (by change Exchange.row (octets (transDig ⟨271, by decide⟩) ++ wFrame_27) = 27; unfold wFrame_27; rw [List.append_assoc]; exact row_of_frame _ 27 (by decide) _) (framed_of_frame (transDig ⟨271, by decide⟩) 27 [3] wBody_27 2400 (by decide) (by unfold wBody_27; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 27 ((octets (transDig ⟨272, by decide⟩) ++ [1, 2, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 27 [1, 2, 0] 0 .ood ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_279 :
    route v2EquivF_comp tr (⟨279, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨279, by decide⟩ _ _ (tr_entry_trans ⟨279, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨279, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 1, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨279, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 1, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 1, 0] 0 .affineBatch ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_280 :
    route v2EquivF_comp tr (⟨280, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨1, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨280, by decide⟩ _ _ (tr_entry_trans ⟨280, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨280, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 1, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨280, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 1, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 1, 1] 0 .affineBatch ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_281 :
    route v2EquivF_comp tr (⟨281, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨2, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨281, by decide⟩ _ _ (tr_entry_trans ⟨281, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨281, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 2, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨281, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 2, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 2, 0] 0 .affineBatch ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_282 :
    route v2EquivF_comp tr (⟨282, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨3, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨282, by decide⟩ _ _ (tr_entry_trans ⟨282, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨282, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 2, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨282, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 2, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 2, 1] 0 .affineBatch ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_283 :
    route v2EquivF_comp tr (⟨283, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨4, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨283, by decide⟩ _ _ (tr_entry_trans ⟨283, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨283, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 3, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨283, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 3, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 3, 0] 0 .affineBatch ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_284 :
    route v2EquivF_comp tr (⟨284, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨5, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨284, by decide⟩ _ _ (tr_entry_trans ⟨284, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨284, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 3, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨284, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 3, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 3, 1] 0 .affineBatch ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_285 :
    route v2EquivF_comp tr (⟨285, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨6, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨285, by decide⟩ _ _ (tr_entry_trans ⟨285, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨285, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 4, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨285, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 4, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 4, 0] 0 .affineBatch ⟨6, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_286 :
    route v2EquivF_comp tr (⟨286, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨7, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨286, by decide⟩ _ _ (tr_entry_trans ⟨286, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨286, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 4, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨286, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 4, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 4, 1] 0 .affineBatch ⟨7, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_287 :
    route v2EquivF_comp tr (⟨287, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨8, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨287, by decide⟩ _ _ (tr_entry_trans ⟨287, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨287, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 5, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨287, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 5, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 5, 0] 0 .affineBatch ⟨8, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_288 :
    route v2EquivF_comp tr (⟨288, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨9, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨288, by decide⟩ _ _ (tr_entry_trans ⟨288, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨288, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 5, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨288, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 5, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 5, 1] 0 .affineBatch ⟨9, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_289 :
    route v2EquivF_comp tr (⟨289, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨10, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨289, by decide⟩ _ _ (tr_entry_trans ⟨289, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨289, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 6, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨289, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 6, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 6, 0] 0 .affineBatch ⟨10, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_290 :
    route v2EquivF_comp tr (⟨290, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨11, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨290, by decide⟩ _ _ (tr_entry_trans ⟨290, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨290, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 6, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨290, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 6, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 6, 1] 0 .affineBatch ⟨11, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_291 :
    route v2EquivF_comp tr (⟨291, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨12, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨291, by decide⟩ _ _ (tr_entry_trans ⟨291, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨291, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 7, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨291, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 7, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 7, 0] 0 .affineBatch ⟨12, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_292 :
    route v2EquivF_comp tr (⟨292, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨13, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨292, by decide⟩ _ _ (tr_entry_trans ⟨292, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨292, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 7, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨292, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 7, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 7, 1] 0 .affineBatch ⟨13, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_293 :
    route v2EquivF_comp tr (⟨293, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨14, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨293, by decide⟩ _ _ (tr_entry_trans ⟨293, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨293, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 8, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨293, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 8, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 8, 0] 0 .affineBatch ⟨14, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_294 :
    route v2EquivF_comp tr (⟨294, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨15, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨294, by decide⟩ _ _ (tr_entry_trans ⟨294, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨294, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 8, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨294, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 8, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 8, 1] 0 .affineBatch ⟨15, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_295 :
    route v2EquivF_comp tr (⟨295, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨16, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨295, by decide⟩ _ _ (tr_entry_trans ⟨295, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨295, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 9, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨295, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 9, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 9, 0] 0 .affineBatch ⟨16, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_296 :
    route v2EquivF_comp tr (⟨296, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨17, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨296, by decide⟩ _ _ (tr_entry_trans ⟨296, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨296, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 9, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨296, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 9, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 9, 1] 0 .affineBatch ⟨17, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_297 :
    route v2EquivF_comp tr (⟨297, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨18, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨297, by decide⟩ _ _ (tr_entry_trans ⟨297, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨297, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 10, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨297, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 10, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 10, 0] 0 .affineBatch ⟨18, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_298 :
    route v2EquivF_comp tr (⟨298, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨19, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨298, by decide⟩ _ _ (tr_entry_trans ⟨298, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨298, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 10, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨298, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 10, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 10, 1] 0 .affineBatch ⟨19, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_299 :
    route v2EquivF_comp tr (⟨299, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨20, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨299, by decide⟩ _ _ (tr_entry_trans ⟨299, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨299, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 11, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨299, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 11, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 11, 0] 0 .affineBatch ⟨20, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_300 :
    route v2EquivF_comp tr (⟨300, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨21, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨300, by decide⟩ _ _ (tr_entry_trans ⟨300, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨300, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 11, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨300, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 11, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 11, 1] 0 .affineBatch ⟨21, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_301 :
    route v2EquivF_comp tr (⟨301, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨22, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨301, by decide⟩ _ _ (tr_entry_trans ⟨301, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨301, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 12, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨301, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 12, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 12, 0] 0 .affineBatch ⟨22, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_302 :
    route v2EquivF_comp tr (⟨302, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨23, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨302, by decide⟩ _ _ (tr_entry_trans ⟨302, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨302, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 12, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨302, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 12, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 12, 1] 0 .affineBatch ⟨23, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_303 :
    route v2EquivF_comp tr (⟨303, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨24, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨303, by decide⟩ _ _ (tr_entry_trans ⟨303, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨303, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 13, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨303, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 13, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 13, 0] 0 .affineBatch ⟨24, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_304 :
    route v2EquivF_comp tr (⟨304, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨25, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨304, by decide⟩ _ _ (tr_entry_trans ⟨304, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨304, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 13, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨304, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 13, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 13, 1] 0 .affineBatch ⟨25, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_305 :
    route v2EquivF_comp tr (⟨305, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨26, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨305, by decide⟩ _ _ (tr_entry_trans ⟨305, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨305, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 14, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨305, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 14, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 14, 0] 0 .affineBatch ⟨26, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_306 :
    route v2EquivF_comp tr (⟨306, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨27, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨306, by decide⟩ _ _ (tr_entry_trans ⟨306, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨306, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 14, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨306, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 14, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 14, 1] 0 .affineBatch ⟨27, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_307 :
    route v2EquivF_comp tr (⟨307, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨28, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨307, by decide⟩ _ _ (tr_entry_trans ⟨307, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨307, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 15, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨307, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 15, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 15, 0] 0 .affineBatch ⟨28, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_308 :
    route v2EquivF_comp tr (⟨308, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨29, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨308, by decide⟩ _ _ (tr_entry_trans ⟨308, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨308, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 15, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨308, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 15, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 15, 1] 0 .affineBatch ⟨29, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_309 :
    route v2EquivF_comp tr (⟨309, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨30, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨309, by decide⟩ _ _ (tr_entry_trans ⟨309, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨309, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 16, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨309, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 16, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 16, 0] 0 .affineBatch ⟨30, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_310 :
    route v2EquivF_comp tr (⟨310, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨31, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨310, by decide⟩ _ _ (tr_entry_trans ⟨310, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨310, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 16, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨310, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 16, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 16, 1] 0 .affineBatch ⟨31, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_311 :
    route v2EquivF_comp tr (⟨311, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨32, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨311, by decide⟩ _ _ (tr_entry_trans ⟨311, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨311, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 17, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨311, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 17, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 17, 0] 0 .affineBatch ⟨32, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_312 :
    route v2EquivF_comp tr (⟨312, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨33, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨312, by decide⟩ _ _ (tr_entry_trans ⟨312, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨312, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 17, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨312, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 17, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 17, 1] 0 .affineBatch ⟨33, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_313 :
    route v2EquivF_comp tr (⟨313, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨34, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨313, by decide⟩ _ _ (tr_entry_trans ⟨313, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨313, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 18, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨313, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 18, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 18, 0] 0 .affineBatch ⟨34, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_314 :
    route v2EquivF_comp tr (⟨314, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨35, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨314, by decide⟩ _ _ (tr_entry_trans ⟨314, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨314, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 18, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨314, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 18, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 18, 1] 0 .affineBatch ⟨35, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_315 :
    route v2EquivF_comp tr (⟨315, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨36, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨315, by decide⟩ _ _ (tr_entry_trans ⟨315, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨315, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 19, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨315, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 19, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 19, 0] 0 .affineBatch ⟨36, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_316 :
    route v2EquivF_comp tr (⟨316, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨37, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨316, by decide⟩ _ _ (tr_entry_trans ⟨316, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨316, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 19, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨316, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 19, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 19, 1] 0 .affineBatch ⟨37, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_317 :
    route v2EquivF_comp tr (⟨317, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨38, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨317, by decide⟩ _ _ (tr_entry_trans ⟨317, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨317, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 20, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨317, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 20, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 20, 0] 0 .affineBatch ⟨38, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_318 :
    route v2EquivF_comp tr (⟨318, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨39, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨318, by decide⟩ _ _ (tr_entry_trans ⟨318, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨318, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 20, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨318, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 20, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 20, 1] 0 .affineBatch ⟨39, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_319 :
    route v2EquivF_comp tr (⟨319, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨40, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨319, by decide⟩ _ _ (tr_entry_trans ⟨319, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨319, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 21, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨319, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 21, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 21, 0] 0 .affineBatch ⟨40, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_320 :
    route v2EquivF_comp tr (⟨320, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨41, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨320, by decide⟩ _ _ (tr_entry_trans ⟨320, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨320, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 21, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨320, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 21, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 21, 1] 0 .affineBatch ⟨41, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_321 :
    route v2EquivF_comp tr (⟨321, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨42, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨321, by decide⟩ _ _ (tr_entry_trans ⟨321, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨321, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 22, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨321, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 22, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 22, 0] 0 .affineBatch ⟨42, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_322 :
    route v2EquivF_comp tr (⟨322, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨43, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨322, by decide⟩ _ _ (tr_entry_trans ⟨322, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨322, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 22, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨322, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 22, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 22, 1] 0 .affineBatch ⟨43, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_323 :
    route v2EquivF_comp tr (⟨323, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨44, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨323, by decide⟩ _ _ (tr_entry_trans ⟨323, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨323, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 23, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨323, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 23, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 23, 0] 0 .affineBatch ⟨44, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_324 :
    route v2EquivF_comp tr (⟨324, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨45, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨324, by decide⟩ _ _ (tr_entry_trans ⟨324, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨324, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 23, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨324, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 23, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 23, 1] 0 .affineBatch ⟨45, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_325 :
    route v2EquivF_comp tr (⟨325, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨46, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨325, by decide⟩ _ _ (tr_entry_trans ⟨325, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨325, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 24, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨325, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 24, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 24, 0] 0 .affineBatch ⟨46, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_326 :
    route v2EquivF_comp tr (⟨326, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨47, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨326, by decide⟩ _ _ (tr_entry_trans ⟨326, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨326, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 24, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨326, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 24, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 24, 1] 0 .affineBatch ⟨47, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_327 :
    route v2EquivF_comp tr (⟨327, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨48, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨327, by decide⟩ _ _ (tr_entry_trans ⟨327, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨327, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 25, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨327, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 25, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 25, 0] 0 .affineBatch ⟨48, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_328 :
    route v2EquivF_comp tr (⟨328, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨49, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨328, by decide⟩ _ _ (tr_entry_trans ⟨328, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨328, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 25, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨328, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 25, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 25, 1] 0 .affineBatch ⟨49, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_329 :
    route v2EquivF_comp tr (⟨329, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨50, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨329, by decide⟩ _ _ (tr_entry_trans ⟨329, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨329, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 26, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨329, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 26, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 26, 0] 0 .affineBatch ⟨50, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_330 :
    route v2EquivF_comp tr (⟨330, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨51, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨330, by decide⟩ _ _ (tr_entry_trans ⟨330, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨330, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 26, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨330, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 26, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 26, 1] 0 .affineBatch ⟨51, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_331 :
    route v2EquivF_comp tr (⟨331, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨52, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨331, by decide⟩ _ _ (tr_entry_trans ⟨331, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨331, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 27, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨331, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 27, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 27, 0] 0 .affineBatch ⟨52, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_332 :
    route v2EquivF_comp tr (⟨332, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨53, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨332, by decide⟩ _ _ (tr_entry_trans ⟨332, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨332, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 27, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨332, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 27, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 27, 1] 0 .affineBatch ⟨53, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_333 :
    route v2EquivF_comp tr (⟨333, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨54, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨333, by decide⟩ _ _ (tr_entry_trans ⟨333, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨333, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 28, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨333, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 28, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 28, 0] 0 .affineBatch ⟨54, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_334 :
    route v2EquivF_comp tr (⟨334, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨55, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨334, by decide⟩ _ _ (tr_entry_trans ⟨334, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨334, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 28, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨334, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 28, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 28, 1] 0 .affineBatch ⟨55, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_335 :
    route v2EquivF_comp tr (⟨335, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨56, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨335, by decide⟩ _ _ (tr_entry_trans ⟨335, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨335, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 29, 0]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨335, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 29, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 29, 0] 0 .affineBatch ⟨56, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_336 :
    route v2EquivF_comp tr (⟨336, by decide⟩ : Fin 2535) =
      some ((⟨278, by decide⟩ : Fin 2535), ⟨.affineBatch, ⟨57, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨336, by decide⟩ _ _ (tr_entry_trans ⟨336, by decide⟩) 278 30 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨336, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨278, by decide⟩) ++ [1, 29, 1]) 0) 0 8 = some (278, 30, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨278, by decide⟩) 278 30 0 7 _
      (tr_prod_before ⟨336, by decide⟩ ⟨278, by decide⟩ (by decide) (tr_notSq_len ⟨278, by decide⟩ (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide)))
      (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).drop 32 ≠ [2]; unfold wFrame_30; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 30 _) (by change Exchange.row (octets (transDig ⟨277, by decide⟩) ++ wFrame_30) = 30; unfold wFrame_30; rw [List.append_assoc]; exact row_of_frame _ 30 (by decide) _) (framed_of_frame (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800 (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 30 ((octets (transDig ⟨278, by decide⟩) ++ [1, 29, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 30 [1, 29, 1] 0 .affineBatch ⟨57, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_339 :
    route v2EquivF_comp tr (⟨339, by decide⟩ : Fin 2535) =
      some ((⟨338, by decide⟩ : Fin 2535), ⟨.kappa, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨339, by decide⟩ _ _ (tr_entry_trans ⟨339, by decide⟩) 338 31 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨339, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨338, by decide⟩) ++ [1]) 0) 0 8 = some (338, 31, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨338, by decide⟩) 338 31 0 7 _
      (tr_prod_before ⟨339, by decide⟩ ⟨338, by decide⟩ (by decide) (tr_notSq_len ⟨338, by decide⟩ (by change (octets (transDig ⟨337, by decide⟩) ++ wFrame_31).length > 35; rw [List.length_append, octets_len, wFrame_len_31]; decide)))
      (by change (octets (transDig ⟨337, by decide⟩) ++ wFrame_31).drop 32 ≠ [2]; unfold wFrame_31; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 31 _) (by change Exchange.row (octets (transDig ⟨337, by decide⟩) ++ wFrame_31) = 31; unfold wFrame_31; rw [List.append_assoc]; exact row_of_frame _ 31 (by decide) _) (framed_of_frame (transDig ⟨337, by decide⟩) 31 [] wBody_31 40 (by decide) (by unfold wBody_31; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 31 ((octets (transDig ⟨338, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 31 [1] 0 .kappa ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_342 :
    route v2EquivF_comp tr (⟨342, by decide⟩ : Fin 2535) =
      some ((⟨341, by decide⟩ : Fin 2535), ⟨.fold₀, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨342, by decide⟩ _ _ (tr_entry_trans ⟨342, by decide⟩) 341 32 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨342, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨341, by decide⟩) ++ [1, 0]) 0) 0 8 = some (341, 32, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨341, by decide⟩) 341 32 0 7 _
      (tr_prod_before ⟨342, by decide⟩ ⟨341, by decide⟩ (by decide) (tr_notSq_len ⟨341, by decide⟩ (by change (octets (transDig ⟨340, by decide⟩) ++ wFrame_32).length > 35; rw [List.length_append, octets_len, wFrame_len_32]; decide)))
      (by change (octets (transDig ⟨340, by decide⟩) ++ wFrame_32).drop 32 ≠ [2]; unfold wFrame_32; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 32 _) (by change Exchange.row (octets (transDig ⟨340, by decide⟩) ++ wFrame_32) = 32; unfold wFrame_32; rw [List.append_assoc]; exact row_of_frame _ 32 (by decide) _) (framed_of_frame (transDig ⟨340, by decide⟩) 32 [] wBody_32 240 (by decide) (by unfold wBody_32; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 32 ((octets (transDig ⟨341, by decide⟩) ++ [1, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 32 [1, 0] 0 .fold₀ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_343 :
    route v2EquivF_comp tr (⟨343, by decide⟩ : Fin 2535) =
      some ((⟨341, by decide⟩ : Fin 2535), ⟨.fold₀, ⟨1, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨343, by decide⟩ _ _ (tr_entry_trans ⟨343, by decide⟩) 341 32 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨343, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨341, by decide⟩) ++ [1, 1]) 0) 0 8 = some (341, 32, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨341, by decide⟩) 341 32 0 7 _
      (tr_prod_before ⟨343, by decide⟩ ⟨341, by decide⟩ (by decide) (tr_notSq_len ⟨341, by decide⟩ (by change (octets (transDig ⟨340, by decide⟩) ++ wFrame_32).length > 35; rw [List.length_append, octets_len, wFrame_len_32]; decide)))
      (by change (octets (transDig ⟨340, by decide⟩) ++ wFrame_32).drop 32 ≠ [2]; unfold wFrame_32; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 32 _) (by change Exchange.row (octets (transDig ⟨340, by decide⟩) ++ wFrame_32) = 32; unfold wFrame_32; rw [List.append_assoc]; exact row_of_frame _ 32 (by decide) _) (framed_of_frame (transDig ⟨340, by decide⟩) 32 [] wBody_32 240 (by decide) (by unfold wBody_32; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 32 ((octets (transDig ⟨341, by decide⟩) ++ [1, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 32 [1, 1] 0 .fold₀ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_346 :
    route v2EquivF_comp tr (⟨346, by decide⟩ : Fin 2535) =
      some ((⟨345, by decide⟩ : Fin 2535), ⟨.fold₁, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨346, by decide⟩ _ _ (tr_entry_trans ⟨346, by decide⟩) 345 33 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨346, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨345, by decide⟩) ++ [1, 0]) 0) 0 8 = some (345, 33, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨345, by decide⟩) 345 33 0 7 _
      (tr_prod_before ⟨346, by decide⟩ ⟨345, by decide⟩ (by decide) (tr_notSq_len ⟨345, by decide⟩ (by change (octets (transDig ⟨344, by decide⟩) ++ wFrame_33).length > 35; rw [List.length_append, octets_len, wFrame_len_33]; decide)))
      (by change (octets (transDig ⟨344, by decide⟩) ++ wFrame_33).drop 32 ≠ [2]; unfold wFrame_33; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 33 _) (by change Exchange.row (octets (transDig ⟨344, by decide⟩) ++ wFrame_33) = 33; unfold wFrame_33; rw [List.append_assoc]; exact row_of_frame _ 33 (by decide) _) (framed_of_frame (transDig ⟨344, by decide⟩) 33 [] wBody_33 272 (by decide) (by unfold wBody_33; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 33 ((octets (transDig ⟨345, by decide⟩) ++ [1, 0]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 33 [1, 0] 0 .fold₁ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_347 :
    route v2EquivF_comp tr (⟨347, by decide⟩ : Fin 2535) =
      some ((⟨345, by decide⟩ : Fin 2535), ⟨.fold₁, ⟨1, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨347, by decide⟩ _ _ (tr_entry_trans ⟨347, by decide⟩) 345 33 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨347, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨345, by decide⟩) ++ [1, 1]) 0) 0 8 = some (345, 33, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨345, by decide⟩) 345 33 0 7 _
      (tr_prod_before ⟨347, by decide⟩ ⟨345, by decide⟩ (by decide) (tr_notSq_len ⟨345, by decide⟩ (by change (octets (transDig ⟨344, by decide⟩) ++ wFrame_33).length > 35; rw [List.length_append, octets_len, wFrame_len_33]; decide)))
      (by change (octets (transDig ⟨344, by decide⟩) ++ wFrame_33).drop 32 ≠ [2]; unfold wFrame_33; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 33 _) (by change Exchange.row (octets (transDig ⟨344, by decide⟩) ++ wFrame_33) = 33; unfold wFrame_33; rw [List.append_assoc]; exact row_of_frame _ 33 (by decide) _) (framed_of_frame (transDig ⟨344, by decide⟩) 33 [] wBody_33 272 (by decide) (by unfold wBody_33; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 33 ((octets (transDig ⟨345, by decide⟩) ++ [1, 1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 33 [1, 1] 0 .fold₁ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_350 :
    route v2EquivF_comp tr (⟨350, by decide⟩ : Fin 2535) =
      some ((⟨349, by decide⟩ : Fin 2535), ⟨.queries, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨350, by decide⟩ _ _ (tr_entry_trans ⟨350, by decide⟩) 349 34 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨350, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨349, by decide⟩) ++ [1]) 0) 0 8 = some (349, 34, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨349, by decide⟩) 349 34 0 7 _
      (tr_prod_before ⟨350, by decide⟩ ⟨349, by decide⟩ (by decide) (tr_notSq_len ⟨349, by decide⟩ (by change (octets (transDig ⟨348, by decide⟩) ++ wFrame_34).length > 35; rw [List.length_append, octets_len, wFrame_len_34]; decide)))
      (by change (octets (transDig ⟨348, by decide⟩) ++ wFrame_34).drop 32 ≠ [2]; unfold wFrame_34; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 34 _) (by change Exchange.row (octets (transDig ⟨348, by decide⟩) ++ wFrame_34) = 34; unfold wFrame_34; rw [List.append_assoc]; exact row_of_frame _ 34 (by decide) _) (framed_of_frame (transDig ⟨348, by decide⟩) 34 [] wBody_34 2560 (by decide) (by unfold wBody_34; simp [D1Inst.T.Sized.size])) (Or.inr rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 34 ((octets (transDig ⟨349, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 34 [1] 0 .queries ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_352 :
    route v2EquivF_comp tr (⟨352, by decide⟩ : Fin 2535) =
      some ((⟨349, by decide⟩ : Fin 2535), ⟨.queries, ⟨0, by decide⟩, ⟨1, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨352, by decide⟩ _ _ (tr_entry_trans ⟨352, by decide⟩) 349 34 1 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨352, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨351, by decide⟩) ++ [1]) 0) 0 8 = some (349, 34, 1)
    rw [digest_octets_append]
    refine (locate_step_adv _ (transDig ⟨351, by decide⟩) (transDig ⟨349, by decide⟩) 351 0 7
      (tr_prod_before ⟨352, by decide⟩ ⟨351, by decide⟩ (by decide) (tr_notSq_b32 ⟨351, by decide⟩ (by change (octets (transDig ⟨349, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))).trans ?_
    exact locate_stop_direct _ (transDig ⟨349, by decide⟩) 349 34 1 6 _
      (tr_prod_before ⟨352, by decide⟩ ⟨349, by decide⟩ (by decide) (tr_notSq_len ⟨349, by decide⟩ (by change (octets (transDig ⟨348, by decide⟩) ++ wFrame_34).length > 35; rw [List.length_append, octets_len, wFrame_len_34]; decide)))
      (by change (octets (transDig ⟨348, by decide⟩) ++ wFrame_34).drop 32 ≠ [2]; unfold wFrame_34; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 34 _) (by change Exchange.row (octets (transDig ⟨348, by decide⟩) ++ wFrame_34) = 34; unfold wFrame_34; rw [List.append_assoc]; exact row_of_frame _ 34 (by decide) _) (framed_of_frame (transDig ⟨348, by decide⟩) 34 [] wBody_34 2560 (by decide) (by unfold wBody_34; simp [D1Inst.T.Sized.size])) (Or.inr rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 34 ((octets (transDig ⟨351, by decide⟩) ++ [1]).drop 32) 1 = _
    rw [drop32_octets_append]
    exact slot_of_pos 34 [1] 1 .queries ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide)
theorem route_sq_354 :
    route v2EquivF_comp tr (⟨354, by decide⟩ : Fin 2535) =
      some ((⟨349, by decide⟩ : Fin 2535), ⟨.queries, ⟨0, by decide⟩, ⟨2, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨354, by decide⟩ _ _ (tr_entry_trans ⟨354, by decide⟩) 349 34 2 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨354, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨353, by decide⟩) ++ [1]) 0) 0 8 = some (349, 34, 2)
    rw [digest_octets_append]
    refine (locate_step_adv _ (transDig ⟨353, by decide⟩) (transDig ⟨351, by decide⟩) 353 0 7
      (tr_prod_before ⟨354, by decide⟩ ⟨353, by decide⟩ (by decide) (tr_notSq_b32 ⟨353, by decide⟩ (by change (octets (transDig ⟨351, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))).trans ?_
    refine (locate_step_adv _ (transDig ⟨351, by decide⟩) (transDig ⟨349, by decide⟩) 351 1 6
      (tr_prod_before ⟨354, by decide⟩ ⟨351, by decide⟩ (by decide) (tr_notSq_b32 ⟨351, by decide⟩ (by change (octets (transDig ⟨349, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide)))).trans ?_
    exact locate_stop_direct _ (transDig ⟨349, by decide⟩) 349 34 2 5 _
      (tr_prod_before ⟨354, by decide⟩ ⟨349, by decide⟩ (by decide) (tr_notSq_len ⟨349, by decide⟩ (by change (octets (transDig ⟨348, by decide⟩) ++ wFrame_34).length > 35; rw [List.length_append, octets_len, wFrame_len_34]; decide)))
      (by change (octets (transDig ⟨348, by decide⟩) ++ wFrame_34).drop 32 ≠ [2]; unfold wFrame_34; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 34 _) (by change Exchange.row (octets (transDig ⟨348, by decide⟩) ++ wFrame_34) = 34; unfold wFrame_34; rw [List.append_assoc]; exact row_of_frame _ 34 (by decide) _) (framed_of_frame (transDig ⟨348, by decide⟩) 34 [] wBody_34 2560 (by decide) (by unfold wBody_34; simp [D1Inst.T.Sized.size])) (Or.inr rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 34 ((octets (transDig ⟨353, by decide⟩) ++ [1]).drop 32) 2 = _
    rw [drop32_octets_append]
    exact slot_of_pos 34 [1] 2 .queries ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
theorem route_sq_357 :
    route v2EquivF_comp tr (⟨357, by decide⟩ : Fin 2535) =
      some ((⟨356, by decide⟩ : Fin 2535), ⟨.residual, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨357, by decide⟩ _ _ (tr_entry_trans ⟨357, by decide⟩) 356 35 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨357, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨356, by decide⟩) ++ [1]) 0) 0 8 = some (356, 35, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨356, by decide⟩) 356 35 0 7 _
      (tr_prod_before ⟨357, by decide⟩ ⟨356, by decide⟩ (by decide) (tr_notSq_len ⟨356, by decide⟩ (by change (octets (transDig ⟨355, by decide⟩) ++ wFrame_35).length > 35; rw [List.length_append, octets_len, wFrame_len_35]; decide)))
      (by change (octets (transDig ⟨355, by decide⟩) ++ wFrame_35).drop 32 ≠ [2]; unfold wFrame_35; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 35 _) (by change Exchange.row (octets (transDig ⟨355, by decide⟩) ++ wFrame_35) = 35; unfold wFrame_35; rw [List.append_assoc]; exact row_of_frame _ 35 (by decide) _) (framed_of_frame (transDig ⟨355, by decide⟩) 35 [] wBody_35 0 (by decide) rfl) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 35 ((octets (transDig ⟨356, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 35 [1] 0 .residual ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_360 :
    route v2EquivF_comp tr (⟨360, by decide⟩ : Fin 2535) =
      some ((⟨359, by decide⟩ : Fin 2535), ⟨.finalBatch, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨360, by decide⟩ _ _ (tr_entry_trans ⟨360, by decide⟩) 359 49 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨360, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨359, by decide⟩) ++ [1]) 0) 0 8 = some (359, 49, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨359, by decide⟩) 359 49 0 7 _
      (tr_prod_before ⟨360, by decide⟩ ⟨359, by decide⟩ (by decide) (tr_notSq_len ⟨359, by decide⟩ (by change (octets (transDig ⟨358, by decide⟩) ++ wFrame_49).length > 35; rw [List.length_append, octets_len, wFrame_len_49]; decide)))
      (by change (octets (transDig ⟨358, by decide⟩) ++ wFrame_49).drop 32 ≠ [2]; unfold wFrame_49; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 49 _) (by change Exchange.row (octets (transDig ⟨358, by decide⟩) ++ wFrame_49) = 49; unfold wFrame_49; rw [List.append_assoc]; exact row_of_frame _ 49 (by decide) _) (framed_of_frame (transDig ⟨358, by decide⟩) 49 [] wBody_49 80 (by decide) (D1Inst.T.packed 80 _).size) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 49 ((octets (transDig ⟨359, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 49 [1] 0 .finalBatch ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_363 :
    route v2EquivF_comp tr (⟨363, by decide⟩ : Fin 2535) =
      some ((⟨362, by decide⟩ : Fin 2535), ⟨.finalRounds, ⟨0, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨363, by decide⟩ _ _ (tr_entry_trans ⟨363, by decide⟩) 362 50 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨363, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨362, by decide⟩) ++ [1]) 0) 0 8 = some (362, 50, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨362, by decide⟩) 362 50 0 7 _
      (tr_prod_before ⟨363, by decide⟩ ⟨362, by decide⟩ (by decide) (tr_notSq_len ⟨362, by decide⟩ (by change (octets (transDig ⟨361, by decide⟩) ++ wFrame_50).length > 35; rw [List.length_append, octets_len, wFrame_len_50]; decide)))
      (by change (octets (transDig ⟨361, by decide⟩) ++ wFrame_50).drop 32 ≠ [2]; unfold wFrame_50; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 50 _) (by change Exchange.row (octets (transDig ⟨361, by decide⟩) ++ wFrame_50) = 50; unfold wFrame_50; rw [List.append_assoc]; exact row_of_frame _ 50 (by decide) _) (framed_of_frame (transDig ⟨361, by decide⟩) 50 [] wBody_50 80 (by decide) (by unfold wBody_50; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 50 ((octets (transDig ⟨362, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 50 [1] 0 .finalRounds ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_366 :
    route v2EquivF_comp tr (⟨366, by decide⟩ : Fin 2535) =
      some ((⟨365, by decide⟩ : Fin 2535), ⟨.finalRounds, ⟨1, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨366, by decide⟩ _ _ (tr_entry_trans ⟨366, by decide⟩) 365 51 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨366, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨365, by decide⟩) ++ [1]) 0) 0 8 = some (365, 51, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨365, by decide⟩) 365 51 0 7 _
      (tr_prod_before ⟨366, by decide⟩ ⟨365, by decide⟩ (by decide) (tr_notSq_len ⟨365, by decide⟩ (by change (octets (transDig ⟨364, by decide⟩) ++ wFrame_51).length > 35; rw [List.length_append, octets_len, wFrame_len_51]; decide)))
      (by change (octets (transDig ⟨364, by decide⟩) ++ wFrame_51).drop 32 ≠ [2]; unfold wFrame_51; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 51 _) (by change Exchange.row (octets (transDig ⟨364, by decide⟩) ++ wFrame_51) = 51; unfold wFrame_51; rw [List.append_assoc]; exact row_of_frame _ 51 (by decide) _) (framed_of_frame (transDig ⟨364, by decide⟩) 51 [] wBody_51 80 (by decide) (by unfold wBody_51; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 51 ((octets (transDig ⟨365, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 51 [1] 0 .finalRounds ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_369 :
    route v2EquivF_comp tr (⟨369, by decide⟩ : Fin 2535) =
      some ((⟨368, by decide⟩ : Fin 2535), ⟨.finalRounds, ⟨2, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨369, by decide⟩ _ _ (tr_entry_trans ⟨369, by decide⟩) 368 52 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨369, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨368, by decide⟩) ++ [1]) 0) 0 8 = some (368, 52, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨368, by decide⟩) 368 52 0 7 _
      (tr_prod_before ⟨369, by decide⟩ ⟨368, by decide⟩ (by decide) (tr_notSq_len ⟨368, by decide⟩ (by change (octets (transDig ⟨367, by decide⟩) ++ wFrame_52).length > 35; rw [List.length_append, octets_len, wFrame_len_52]; decide)))
      (by change (octets (transDig ⟨367, by decide⟩) ++ wFrame_52).drop 32 ≠ [2]; unfold wFrame_52; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 52 _) (by change Exchange.row (octets (transDig ⟨367, by decide⟩) ++ wFrame_52) = 52; unfold wFrame_52; rw [List.append_assoc]; exact row_of_frame _ 52 (by decide) _) (framed_of_frame (transDig ⟨367, by decide⟩) 52 [] wBody_52 80 (by decide) (by unfold wBody_52; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 52 ((octets (transDig ⟨368, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 52 [1] 0 .finalRounds ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_372 :
    route v2EquivF_comp tr (⟨372, by decide⟩ : Fin 2535) =
      some ((⟨371, by decide⟩ : Fin 2535), ⟨.finalRounds, ⟨3, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨372, by decide⟩ _ _ (tr_entry_trans ⟨372, by decide⟩) 371 53 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨372, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨371, by decide⟩) ++ [1]) 0) 0 8 = some (371, 53, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨371, by decide⟩) 371 53 0 7 _
      (tr_prod_before ⟨372, by decide⟩ ⟨371, by decide⟩ (by decide) (tr_notSq_len ⟨371, by decide⟩ (by change (octets (transDig ⟨370, by decide⟩) ++ wFrame_53).length > 35; rw [List.length_append, octets_len, wFrame_len_53]; decide)))
      (by change (octets (transDig ⟨370, by decide⟩) ++ wFrame_53).drop 32 ≠ [2]; unfold wFrame_53; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 53 _) (by change Exchange.row (octets (transDig ⟨370, by decide⟩) ++ wFrame_53) = 53; unfold wFrame_53; rw [List.append_assoc]; exact row_of_frame _ 53 (by decide) _) (framed_of_frame (transDig ⟨370, by decide⟩) 53 [] wBody_53 80 (by decide) (by unfold wBody_53; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 53 ((octets (transDig ⟨371, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 53 [1] 0 .finalRounds ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_375 :
    route v2EquivF_comp tr (⟨375, by decide⟩ : Fin 2535) =
      some ((⟨374, by decide⟩ : Fin 2535), ⟨.finalRounds, ⟨4, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨375, by decide⟩ _ _ (tr_entry_trans ⟨375, by decide⟩) 374 54 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨375, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨374, by decide⟩) ++ [1]) 0) 0 8 = some (374, 54, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨374, by decide⟩) 374 54 0 7 _
      (tr_prod_before ⟨375, by decide⟩ ⟨374, by decide⟩ (by decide) (tr_notSq_len ⟨374, by decide⟩ (by change (octets (transDig ⟨373, by decide⟩) ++ wFrame_54).length > 35; rw [List.length_append, octets_len, wFrame_len_54]; decide)))
      (by change (octets (transDig ⟨373, by decide⟩) ++ wFrame_54).drop 32 ≠ [2]; unfold wFrame_54; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 54 _) (by change Exchange.row (octets (transDig ⟨373, by decide⟩) ++ wFrame_54) = 54; unfold wFrame_54; rw [List.append_assoc]; exact row_of_frame _ 54 (by decide) _) (framed_of_frame (transDig ⟨373, by decide⟩) 54 [] wBody_54 80 (by decide) (by unfold wBody_54; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 54 ((octets (transDig ⟨374, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 54 [1] 0 .finalRounds ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
theorem route_sq_378 :
    route v2EquivF_comp tr (⟨378, by decide⟩ : Fin 2535) =
      some ((⟨377, by decide⟩ : Fin 2535), ⟨.finalRounds, ⟨5, by decide⟩, ⟨0, by decide⟩⟩) := by
  refine tr_route_of_loc ⟨378, by decide⟩ _ _ (tr_entry_trans ⟨378, by decide⟩) 377 55 0 (by decide) _ ?_ ?_
  · change Exchange.locate (beforeRead tr (⟨378, by decide⟩ : Fin 2535)) (digest (octets (transDig ⟨377, by decide⟩) ++ [1]) 0) 0 8 = some (377, 55, 0)
    rw [digest_octets_append]
    exact locate_stop_direct _ (transDig ⟨377, by decide⟩) 377 55 0 7 _
      (tr_prod_before ⟨378, by decide⟩ ⟨377, by decide⟩ (by decide) (tr_notSq_len ⟨377, by decide⟩ (by change (octets (transDig ⟨376, by decide⟩) ++ wFrame_55).length > 35; rw [List.length_append, octets_len, wFrame_len_55]; decide)))
      (by change (octets (transDig ⟨376, by decide⟩) ++ wFrame_55).drop 32 ≠ [2]; unfold wFrame_55; rw [List.append_assoc]; exact drop32_ne_two_of_framed _ 55 _) (by change Exchange.row (octets (transDig ⟨376, by decide⟩) ++ wFrame_55) = 55; unfold wFrame_55; rw [List.append_assoc]; exact row_of_frame _ 55 (by decide) _) (framed_of_frame (transDig ⟨376, by decide⟩) 55 [] wBody_55 80 (by decide) (by unfold wBody_55; simp [D1Inst.T.Sized.size])) (Or.inl rfl) (by decide) (by decide)
  · change Exchange.slot v2EquivF_comp 55 ((octets (transDig ⟨377, by decide⟩) ++ [1]).drop 32) 0 = _
    rw [drop32_octets_append]
    exact slot_of_pos 55 [1] 0 .finalRounds ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
private theorem route_tag_c0 (i : Fin 380) (hlo : 0 ≤ i.val) (hhi : i.val < 32) :
    resTag (route v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535)) = tagFn i := by
  rcases i with ⟨v, hv⟩; dsimp only at hlo hhi ⊢; interval_cases v
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨0, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨0, by decide⟩) (Or.inr (by change (header ++ V2Model.D1Route.Linked.transferStatement.data ++ octets tRoot1).length > 35; rw [List.length_append, List.length_append, V2Model.D1Route.Linked.transferStatement.size, octets_len]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨1, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨1, by decide⟩) (Or.inr (by change (octets (transDig ⟨0, by decide⟩) ++ tFrame_0).length > 35; rw [List.length_append, octets_len, tFrame_len_0]; decide))]; rfl
  · rw [route_sq_2]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨3, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨3, by decide⟩) (Or.inl (by change (octets (transDig ⟨1, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨4, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨4, by decide⟩) (Or.inr (by change (octets (transDig ⟨3, by decide⟩) ++ tFrame_1).length > 35; rw [List.length_append, octets_len, tFrame_len_1]; decide))]; rfl
  · rw [route_sq_5]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨6, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨6, by decide⟩) (Or.inl (by change (octets (transDig ⟨4, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨7, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨7, by decide⟩) (Or.inr (by change (octets (transDig ⟨6, by decide⟩) ++ tFrame_2).length > 35; rw [List.length_append, octets_len, tFrame_len_2]; decide))]; rfl
  · rw [route_sq_8]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨9, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨9, by decide⟩) (Or.inl (by change (octets (transDig ⟨7, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨10, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨10, by decide⟩) (Or.inr (by change (octets (transDig ⟨9, by decide⟩) ++ tFrame_3).length > 35; rw [List.length_append, octets_len, tFrame_len_3]; decide))]; rfl
  · rw [route_sq_11]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨12, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨12, by decide⟩) (Or.inl (by change (octets (transDig ⟨10, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨13, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨13, by decide⟩) (Or.inr (by change (octets (transDig ⟨12, by decide⟩) ++ tFrame_4).length > 35; rw [List.length_append, octets_len, tFrame_len_4]; decide))]; rfl
  · rw [route_sq_14]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨15, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨15, by decide⟩) (Or.inl (by change (octets (transDig ⟨13, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨16, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨16, by decide⟩) (Or.inr (by change (octets (transDig ⟨15, by decide⟩) ++ tFrame_5).length > 35; rw [List.length_append, octets_len, tFrame_len_5]; decide))]; rfl
  · rw [route_sq_17]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨18, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨18, by decide⟩) (Or.inl (by change (octets (transDig ⟨16, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨19, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨19, by decide⟩) (Or.inr (by change (octets (transDig ⟨18, by decide⟩) ++ tFrame_6).length > 35; rw [List.length_append, octets_len, tFrame_len_6]; decide))]; rfl
  · rw [route_sq_20]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨21, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨21, by decide⟩) (Or.inl (by change (octets (transDig ⟨19, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨22, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨22, by decide⟩) (Or.inr (by change (octets (transDig ⟨21, by decide⟩) ++ tFrame_7).length > 35; rw [List.length_append, octets_len, tFrame_len_7]; decide))]; rfl
  · rw [route_sq_23]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨24, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨24, by decide⟩) (Or.inl (by change (octets (transDig ⟨22, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨25, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨25, by decide⟩) (Or.inr (by change (octets (transDig ⟨24, by decide⟩) ++ tFrame_8).length > 35; rw [List.length_append, octets_len, tFrame_len_8]; decide))]; rfl
  · rw [route_sq_26]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨27, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨27, by decide⟩) (Or.inl (by change (octets (transDig ⟨25, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨28, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨28, by decide⟩) (Or.inr (by change (octets (transDig ⟨27, by decide⟩) ++ tFrame_9).length > 35; rw [List.length_append, octets_len, tFrame_len_9]; decide))]; rfl
  · rw [route_sq_29]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨30, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨30, by decide⟩) (Or.inl (by change (octets (transDig ⟨28, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨31, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨31, by decide⟩) (Or.inr (by change (octets (transDig ⟨30, by decide⟩) ++ tFrame_10).length > 35; rw [List.length_append, octets_len, tFrame_len_10]; decide))]; rfl

private theorem route_tag_c1 (i : Fin 380) (hlo : 32 ≤ i.val) (hhi : i.val < 64) :
    resTag (route v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535)) = tagFn i := by
  rcases i with ⟨v, hv⟩; dsimp only at hlo hhi ⊢; interval_cases v
  · rw [route_sq_32]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨33, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨33, by decide⟩) (Or.inl (by change (octets (transDig ⟨31, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨34, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨34, by decide⟩) (Or.inr (by change (octets (transDig ⟨33, by decide⟩) ++ tFrame_11).length > 35; rw [List.length_append, octets_len, tFrame_len_11]; decide))]; rfl
  · rw [route_sq_35]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨36, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨36, by decide⟩) (Or.inl (by change (octets (transDig ⟨34, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨37, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨37, by decide⟩) (Or.inr (by change (octets (transDig ⟨36, by decide⟩) ++ tFrame_12).length > 35; rw [List.length_append, octets_len, tFrame_len_12]; decide))]; rfl
  · rw [route_sq_38]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨39, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨39, by decide⟩) (Or.inl (by change (octets (transDig ⟨37, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨40, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨40, by decide⟩) (Or.inr (by change (octets (transDig ⟨39, by decide⟩) ++ tFrame_13).length > 35; rw [List.length_append, octets_len, tFrame_len_13]; decide))]; rfl
  · rw [route_sq_41]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨42, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨42, by decide⟩) (Or.inl (by change (octets (transDig ⟨40, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨43, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨43, by decide⟩) (Or.inr (by change (octets (transDig ⟨42, by decide⟩) ++ tFrame_14).length > 35; rw [List.length_append, octets_len, tFrame_len_14]; decide))]; rfl
  · rw [route_sq_44]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨45, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨45, by decide⟩) (Or.inl (by change (octets (transDig ⟨43, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨46, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨46, by decide⟩) (Or.inr (by change (octets (transDig ⟨45, by decide⟩) ++ tFrame_15).length > 35; rw [List.length_append, octets_len, tFrame_len_15]; decide))]; rfl
  · rw [route_sq_47]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨48, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨48, by decide⟩) (Or.inl (by change (octets (transDig ⟨46, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨49, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨49, by decide⟩) (Or.inr (by change (octets (transDig ⟨48, by decide⟩) ++ tFrame_16).length > 35; rw [List.length_append, octets_len, tFrame_len_16]; decide))]; rfl
  · rw [route_sq_50]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨51, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨51, by decide⟩) (Or.inl (by change (octets (transDig ⟨49, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨52, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨52, by decide⟩) (Or.inr (by change (octets (transDig ⟨51, by decide⟩) ++ tFrame_17).length > 35; rw [List.length_append, octets_len, tFrame_len_17]; decide))]; rfl
  · rw [route_sq_53]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨54, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨54, by decide⟩) (Or.inl (by change (octets (transDig ⟨52, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨55, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨55, by decide⟩) (Or.inr (by change (octets (transDig ⟨54, by decide⟩) ++ tFrame_18).length > 35; rw [List.length_append, octets_len, tFrame_len_18]; decide))]; rfl
  · rw [route_sq_56]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨57, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨57, by decide⟩) (Or.inl (by change (octets (transDig ⟨55, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨58, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨58, by decide⟩) (Or.inr (by change (octets (transDig ⟨57, by decide⟩) ++ tFrame_19).length > 35; rw [List.length_append, octets_len, tFrame_len_19]; decide))]; rfl
  · rw [route_sq_59]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨60, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨60, by decide⟩) (Or.inl (by change (octets (transDig ⟨58, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨61, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨61, by decide⟩) (Or.inr (by change (octets (transDig ⟨60, by decide⟩) ++ tFrame_20).length > 35; rw [List.length_append, octets_len, tFrame_len_20]; decide))]; rfl
  · rw [route_sq_62]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨63, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨63, by decide⟩) (Or.inl (by change (octets (transDig ⟨61, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl

private theorem route_tag_c2 (i : Fin 380) (hlo : 64 ≤ i.val) (hhi : i.val < 96) :
    resTag (route v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535)) = tagFn i := by
  rcases i with ⟨v, hv⟩; dsimp only at hlo hhi ⊢; interval_cases v
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨64, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨64, by decide⟩) (Or.inr (by change (octets (transDig ⟨63, by decide⟩) ++ tFrame_21).length > 35; rw [List.length_append, octets_len, tFrame_len_21]; decide))]; rfl
  · rw [route_sq_65]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨66, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨66, by decide⟩) (Or.inl (by change (octets (transDig ⟨64, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨67, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨67, by decide⟩) (Or.inr (by change (octets (transDig ⟨66, by decide⟩) ++ tFrame_22).length > 35; rw [List.length_append, octets_len, tFrame_len_22]; decide))]; rfl
  · rw [route_sq_68]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨69, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨69, by decide⟩) (Or.inl (by change (octets (transDig ⟨67, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨70, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨70, by decide⟩) (Or.inr (by change (octets (transDig ⟨69, by decide⟩) ++ tFrame_23).length > 35; rw [List.length_append, octets_len, tFrame_len_23]; decide))]; rfl
  · rw [route_sq_71]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨72, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨72, by decide⟩) (Or.inl (by change (octets (transDig ⟨70, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨73, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨73, by decide⟩) (Or.inr (by change (octets (transDig ⟨72, by decide⟩) ++ tFrame_24).length > 35; rw [List.length_append, octets_len, tFrame_len_24]; decide))]; rfl
  · rw [route_sq_74]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨75, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨75, by decide⟩) (Or.inl (by change (octets (transDig ⟨73, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨76, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨76, by decide⟩) (Or.inr (by change (octets (transDig ⟨75, by decide⟩) ++ tFrame_25).length > 35; rw [List.length_append, octets_len, tFrame_len_25]; decide))]; rfl
  · rw [route_sq_77]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨78, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨78, by decide⟩) (Or.inl (by change (octets (transDig ⟨76, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨79, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨79, by decide⟩) (Or.inr (by change (octets (transDig ⟨78, by decide⟩) ++ tFrame_26).length > 35; rw [List.length_append, octets_len, tFrame_len_26]; decide))]; rfl
  · rw [route_sq_80]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨81, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨81, by decide⟩) (Or.inl (by change (octets (transDig ⟨79, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨82, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨82, by decide⟩) (Or.inr (by change (octets (transDig ⟨81, by decide⟩) ++ tFrame_27).length > 35; rw [List.length_append, octets_len, tFrame_len_27]; decide))]; rfl
  · rw [route_sq_83]; rfl
  · rw [route_sq_84]; rfl
  · rw [route_sq_85]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨86, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨86, by decide⟩) (Or.inl (by change (octets (transDig ⟨82, by decide⟩) ++ [2, 0, 0, 0])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨87, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨87, by decide⟩) (Or.inr (by change (reseed ++ octets (transDig ⟨86, by decide⟩)).length > 35; rw [List.length_append, octets_len]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨88, by decide⟩) (Or.inr (by change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35; rw [List.length_append, octets_len, tFrame_len_30]; decide))]; rfl
  · rw [route_sq_89]; rfl
  · rw [route_sq_90]; rfl
  · rw [route_sq_91]; rfl
  · rw [route_sq_92]; rfl
  · rw [route_sq_93]; rfl
  · rw [route_sq_94]; rfl
  · rw [route_sq_95]; rfl

private theorem route_tag_c3 (i : Fin 380) (hlo : 96 ≤ i.val) (hhi : i.val < 128) :
    resTag (route v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535)) = tagFn i := by
  rcases i with ⟨v, hv⟩; dsimp only at hlo hhi ⊢; interval_cases v
  · rw [route_sq_96]; rfl
  · rw [route_sq_97]; rfl
  · rw [route_sq_98]; rfl
  · rw [route_sq_99]; rfl
  · rw [route_sq_100]; rfl
  · rw [route_sq_101]; rfl
  · rw [route_sq_102]; rfl
  · rw [route_sq_103]; rfl
  · rw [route_sq_104]; rfl
  · rw [route_sq_105]; rfl
  · rw [route_sq_106]; rfl
  · rw [route_sq_107]; rfl
  · rw [route_sq_108]; rfl
  · rw [route_sq_109]; rfl
  · rw [route_sq_110]; rfl
  · rw [route_sq_111]; rfl
  · rw [route_sq_112]; rfl
  · rw [route_sq_113]; rfl
  · rw [route_sq_114]; rfl
  · rw [route_sq_115]; rfl
  · rw [route_sq_116]; rfl
  · rw [route_sq_117]; rfl
  · rw [route_sq_118]; rfl
  · rw [route_sq_119]; rfl
  · rw [route_sq_120]; rfl
  · rw [route_sq_121]; rfl
  · rw [route_sq_122]; rfl
  · rw [route_sq_123]; rfl
  · rw [route_sq_124]; rfl
  · rw [route_sq_125]; rfl
  · rw [route_sq_126]; rfl
  · rw [route_sq_127]; rfl

private theorem route_tag_c4 (i : Fin 380) (hlo : 128 ≤ i.val) (hhi : i.val < 160) :
    resTag (route v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535)) = tagFn i := by
  rcases i with ⟨v, hv⟩; dsimp only at hlo hhi ⊢; interval_cases v
  · rw [route_sq_128]; rfl
  · rw [route_sq_129]; rfl
  · rw [route_sq_130]; rfl
  · rw [route_sq_131]; rfl
  · rw [route_sq_132]; rfl
  · rw [route_sq_133]; rfl
  · rw [route_sq_134]; rfl
  · rw [route_sq_135]; rfl
  · rw [route_sq_136]; rfl
  · rw [route_sq_137]; rfl
  · rw [route_sq_138]; rfl
  · rw [route_sq_139]; rfl
  · rw [route_sq_140]; rfl
  · rw [route_sq_141]; rfl
  · rw [route_sq_142]; rfl
  · rw [route_sq_143]; rfl
  · rw [route_sq_144]; rfl
  · rw [route_sq_145]; rfl
  · rw [route_sq_146]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨147, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨147, by decide⟩) (Or.inl (by change (octets (transDig ⟨88, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨148, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨148, by decide⟩) (Or.inr (by change (octets (transDig ⟨147, by decide⟩) ++ tFrame_31).length > 35; rw [List.length_append, octets_len, tFrame_len_31]; decide))]; rfl
  · rw [route_sq_149]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨150, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨150, by decide⟩) (Or.inl (by change (octets (transDig ⟨148, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨151, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨151, by decide⟩) (Or.inr (by change (octets (transDig ⟨150, by decide⟩) ++ tFrame_32).length > 35; rw [List.length_append, octets_len, tFrame_len_32]; decide))]; rfl
  · rw [route_sq_152]; rfl
  · rw [route_sq_153]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨154, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨154, by decide⟩) (Or.inl (by change (octets (transDig ⟨151, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨155, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨155, by decide⟩) (Or.inr (by change (octets (transDig ⟨154, by decide⟩) ++ tFrame_33).length > 35; rw [List.length_append, octets_len, tFrame_len_33]; decide))]; rfl
  · rw [route_sq_156]; rfl
  · rw [route_sq_157]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨158, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨158, by decide⟩) (Or.inl (by change (octets (transDig ⟨155, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨159, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨159, by decide⟩) (Or.inr (by change (octets (transDig ⟨158, by decide⟩) ++ tFrame_34).length > 35; rw [List.length_append, octets_len, tFrame_len_34]; decide))]; rfl

private theorem route_tag_c5 (i : Fin 380) (hlo : 160 ≤ i.val) (hhi : i.val < 192) :
    resTag (route v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535)) = tagFn i := by
  rcases i with ⟨v, hv⟩; dsimp only at hlo hhi ⊢; interval_cases v
  · rw [route_sq_160]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨161, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨161, by decide⟩) (Or.inl (by change (octets (transDig ⟨159, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_sq_162]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨163, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨163, by decide⟩) (Or.inl (by change (octets (transDig ⟨161, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_sq_164]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨165, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨165, by decide⟩) (Or.inl (by change (octets (transDig ⟨163, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨166, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨166, by decide⟩) (Or.inr (by change (octets (transDig ⟨165, by decide⟩) ++ tFrame_35).length > 35; rw [List.length_append, octets_len, tFrame_len_35]; decide))]; rfl
  · rw [route_sq_167]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨168, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨168, by decide⟩) (Or.inl (by change (octets (transDig ⟨166, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨169, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨169, by decide⟩) (Or.inr (by change (octets (transDig ⟨168, by decide⟩) ++ tFrame_49).length > 35; rw [List.length_append, octets_len, tFrame_len_49]; decide))]; rfl
  · rw [route_sq_170]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨171, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨171, by decide⟩) (Or.inl (by change (octets (transDig ⟨169, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨172, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨172, by decide⟩) (Or.inr (by change (octets (transDig ⟨171, by decide⟩) ++ tFrame_50).length > 35; rw [List.length_append, octets_len, tFrame_len_50]; decide))]; rfl
  · rw [route_sq_173]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨174, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨174, by decide⟩) (Or.inl (by change (octets (transDig ⟨172, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨175, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨175, by decide⟩) (Or.inr (by change (octets (transDig ⟨174, by decide⟩) ++ tFrame_51).length > 35; rw [List.length_append, octets_len, tFrame_len_51]; decide))]; rfl
  · rw [route_sq_176]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨177, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨177, by decide⟩) (Or.inl (by change (octets (transDig ⟨175, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨178, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨178, by decide⟩) (Or.inr (by change (octets (transDig ⟨177, by decide⟩) ++ tFrame_52).length > 35; rw [List.length_append, octets_len, tFrame_len_52]; decide))]; rfl
  · rw [route_sq_179]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨180, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨180, by decide⟩) (Or.inl (by change (octets (transDig ⟨178, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨181, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨181, by decide⟩) (Or.inr (by change (octets (transDig ⟨180, by decide⟩) ++ tFrame_53).length > 35; rw [List.length_append, octets_len, tFrame_len_53]; decide))]; rfl
  · rw [route_sq_182]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨183, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨183, by decide⟩) (Or.inl (by change (octets (transDig ⟨181, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨184, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨184, by decide⟩) (Or.inr (by change (octets (transDig ⟨183, by decide⟩) ++ tFrame_54).length > 35; rw [List.length_append, octets_len, tFrame_len_54]; decide))]; rfl
  · rw [route_sq_185]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨186, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨186, by decide⟩) (Or.inl (by change (octets (transDig ⟨184, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨187, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨187, by decide⟩) (Or.inr (by change (octets (transDig ⟨186, by decide⟩) ++ tFrame_55).length > 35; rw [List.length_append, octets_len, tFrame_len_55]; decide))]; rfl
  · rw [route_sq_188]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨189, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨189, by decide⟩) (Or.inl (by change (octets (transDig ⟨187, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨190, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨190, by decide⟩) (Or.inr (by change (header ++ V2Model.D1Route.Linked.withdrawalStatement.data ++ octets wRoot1).length > 35; rw [List.length_append, List.length_append, V2Model.D1Route.Linked.withdrawalStatement.size, octets_len]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨191, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨191, by decide⟩) (Or.inr (by change (octets (transDig ⟨190, by decide⟩) ++ wFrame_0).length > 35; rw [List.length_append, octets_len, wFrame_len_0]; decide))]; rfl

private theorem route_tag_c6 (i : Fin 380) (hlo : 192 ≤ i.val) (hhi : i.val < 224) :
    resTag (route v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535)) = tagFn i := by
  rcases i with ⟨v, hv⟩; dsimp only at hlo hhi ⊢; interval_cases v
  · rw [route_sq_192]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨193, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨193, by decide⟩) (Or.inl (by change (octets (transDig ⟨191, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨194, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨194, by decide⟩) (Or.inr (by change (octets (transDig ⟨193, by decide⟩) ++ wFrame_1).length > 35; rw [List.length_append, octets_len, wFrame_len_1]; decide))]; rfl
  · rw [route_sq_195]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨196, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨196, by decide⟩) (Or.inl (by change (octets (transDig ⟨194, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨197, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨197, by decide⟩) (Or.inr (by change (octets (transDig ⟨196, by decide⟩) ++ wFrame_2).length > 35; rw [List.length_append, octets_len, wFrame_len_2]; decide))]; rfl
  · rw [route_sq_198]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨199, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨199, by decide⟩) (Or.inl (by change (octets (transDig ⟨197, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨200, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨200, by decide⟩) (Or.inr (by change (octets (transDig ⟨199, by decide⟩) ++ wFrame_3).length > 35; rw [List.length_append, octets_len, wFrame_len_3]; decide))]; rfl
  · rw [route_sq_201]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨202, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨202, by decide⟩) (Or.inl (by change (octets (transDig ⟨200, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨203, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨203, by decide⟩) (Or.inr (by change (octets (transDig ⟨202, by decide⟩) ++ wFrame_4).length > 35; rw [List.length_append, octets_len, wFrame_len_4]; decide))]; rfl
  · rw [route_sq_204]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨205, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨205, by decide⟩) (Or.inl (by change (octets (transDig ⟨203, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨206, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨206, by decide⟩) (Or.inr (by change (octets (transDig ⟨205, by decide⟩) ++ wFrame_5).length > 35; rw [List.length_append, octets_len, wFrame_len_5]; decide))]; rfl
  · rw [route_sq_207]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨208, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨208, by decide⟩) (Or.inl (by change (octets (transDig ⟨206, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨209, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨209, by decide⟩) (Or.inr (by change (octets (transDig ⟨208, by decide⟩) ++ wFrame_6).length > 35; rw [List.length_append, octets_len, wFrame_len_6]; decide))]; rfl
  · rw [route_sq_210]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨211, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨211, by decide⟩) (Or.inl (by change (octets (transDig ⟨209, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨212, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨212, by decide⟩) (Or.inr (by change (octets (transDig ⟨211, by decide⟩) ++ wFrame_7).length > 35; rw [List.length_append, octets_len, wFrame_len_7]; decide))]; rfl
  · rw [route_sq_213]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨214, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨214, by decide⟩) (Or.inl (by change (octets (transDig ⟨212, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨215, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨215, by decide⟩) (Or.inr (by change (octets (transDig ⟨214, by decide⟩) ++ wFrame_8).length > 35; rw [List.length_append, octets_len, wFrame_len_8]; decide))]; rfl
  · rw [route_sq_216]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨217, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨217, by decide⟩) (Or.inl (by change (octets (transDig ⟨215, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨218, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨218, by decide⟩) (Or.inr (by change (octets (transDig ⟨217, by decide⟩) ++ wFrame_9).length > 35; rw [List.length_append, octets_len, wFrame_len_9]; decide))]; rfl
  · rw [route_sq_219]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨220, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨220, by decide⟩) (Or.inl (by change (octets (transDig ⟨218, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨221, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨221, by decide⟩) (Or.inr (by change (octets (transDig ⟨220, by decide⟩) ++ wFrame_10).length > 35; rw [List.length_append, octets_len, wFrame_len_10]; decide))]; rfl
  · rw [route_sq_222]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨223, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨223, by decide⟩) (Or.inl (by change (octets (transDig ⟨221, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl

private theorem route_tag_c7 (i : Fin 380) (hlo : 224 ≤ i.val) (hhi : i.val < 256) :
    resTag (route v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535)) = tagFn i := by
  rcases i with ⟨v, hv⟩; dsimp only at hlo hhi ⊢; interval_cases v
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨224, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨224, by decide⟩) (Or.inr (by change (octets (transDig ⟨223, by decide⟩) ++ wFrame_11).length > 35; rw [List.length_append, octets_len, wFrame_len_11]; decide))]; rfl
  · rw [route_sq_225]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨226, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨226, by decide⟩) (Or.inl (by change (octets (transDig ⟨224, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨227, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨227, by decide⟩) (Or.inr (by change (octets (transDig ⟨226, by decide⟩) ++ wFrame_12).length > 35; rw [List.length_append, octets_len, wFrame_len_12]; decide))]; rfl
  · rw [route_sq_228]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨229, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨229, by decide⟩) (Or.inl (by change (octets (transDig ⟨227, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨230, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨230, by decide⟩) (Or.inr (by change (octets (transDig ⟨229, by decide⟩) ++ wFrame_13).length > 35; rw [List.length_append, octets_len, wFrame_len_13]; decide))]; rfl
  · rw [route_sq_231]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨232, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨232, by decide⟩) (Or.inl (by change (octets (transDig ⟨230, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨233, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨233, by decide⟩) (Or.inr (by change (octets (transDig ⟨232, by decide⟩) ++ wFrame_14).length > 35; rw [List.length_append, octets_len, wFrame_len_14]; decide))]; rfl
  · rw [route_sq_234]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨235, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨235, by decide⟩) (Or.inl (by change (octets (transDig ⟨233, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨236, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨236, by decide⟩) (Or.inr (by change (octets (transDig ⟨235, by decide⟩) ++ wFrame_15).length > 35; rw [List.length_append, octets_len, wFrame_len_15]; decide))]; rfl
  · rw [route_sq_237]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨238, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨238, by decide⟩) (Or.inl (by change (octets (transDig ⟨236, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨239, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨239, by decide⟩) (Or.inr (by change (octets (transDig ⟨238, by decide⟩) ++ wFrame_16).length > 35; rw [List.length_append, octets_len, wFrame_len_16]; decide))]; rfl
  · rw [route_sq_240]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨241, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨241, by decide⟩) (Or.inl (by change (octets (transDig ⟨239, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨242, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨242, by decide⟩) (Or.inr (by change (octets (transDig ⟨241, by decide⟩) ++ wFrame_17).length > 35; rw [List.length_append, octets_len, wFrame_len_17]; decide))]; rfl
  · rw [route_sq_243]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨244, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨244, by decide⟩) (Or.inl (by change (octets (transDig ⟨242, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨245, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨245, by decide⟩) (Or.inr (by change (octets (transDig ⟨244, by decide⟩) ++ wFrame_18).length > 35; rw [List.length_append, octets_len, wFrame_len_18]; decide))]; rfl
  · rw [route_sq_246]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨247, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨247, by decide⟩) (Or.inl (by change (octets (transDig ⟨245, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨248, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨248, by decide⟩) (Or.inr (by change (octets (transDig ⟨247, by decide⟩) ++ wFrame_19).length > 35; rw [List.length_append, octets_len, wFrame_len_19]; decide))]; rfl
  · rw [route_sq_249]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨250, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨250, by decide⟩) (Or.inl (by change (octets (transDig ⟨248, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨251, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨251, by decide⟩) (Or.inr (by change (octets (transDig ⟨250, by decide⟩) ++ wFrame_20).length > 35; rw [List.length_append, octets_len, wFrame_len_20]; decide))]; rfl
  · rw [route_sq_252]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨253, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨253, by decide⟩) (Or.inl (by change (octets (transDig ⟨251, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨254, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨254, by decide⟩) (Or.inr (by change (octets (transDig ⟨253, by decide⟩) ++ wFrame_21).length > 35; rw [List.length_append, octets_len, wFrame_len_21]; decide))]; rfl
  · rw [route_sq_255]; rfl

private theorem route_tag_c8 (i : Fin 380) (hlo : 256 ≤ i.val) (hhi : i.val < 288) :
    resTag (route v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535)) = tagFn i := by
  rcases i with ⟨v, hv⟩; dsimp only at hlo hhi ⊢; interval_cases v
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨256, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨256, by decide⟩) (Or.inl (by change (octets (transDig ⟨254, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨257, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨257, by decide⟩) (Or.inr (by change (octets (transDig ⟨256, by decide⟩) ++ wFrame_22).length > 35; rw [List.length_append, octets_len, wFrame_len_22]; decide))]; rfl
  · rw [route_sq_258]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨259, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨259, by decide⟩) (Or.inl (by change (octets (transDig ⟨257, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨260, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨260, by decide⟩) (Or.inr (by change (octets (transDig ⟨259, by decide⟩) ++ wFrame_23).length > 35; rw [List.length_append, octets_len, wFrame_len_23]; decide))]; rfl
  · rw [route_sq_261]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨262, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨262, by decide⟩) (Or.inl (by change (octets (transDig ⟨260, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨263, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨263, by decide⟩) (Or.inr (by change (octets (transDig ⟨262, by decide⟩) ++ wFrame_24).length > 35; rw [List.length_append, octets_len, wFrame_len_24]; decide))]; rfl
  · rw [route_sq_264]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨265, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨265, by decide⟩) (Or.inl (by change (octets (transDig ⟨263, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨266, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨266, by decide⟩) (Or.inr (by change (octets (transDig ⟨265, by decide⟩) ++ wFrame_25).length > 35; rw [List.length_append, octets_len, wFrame_len_25]; decide))]; rfl
  · rw [route_sq_267]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨268, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨268, by decide⟩) (Or.inl (by change (octets (transDig ⟨266, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨269, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨269, by decide⟩) (Or.inr (by change (octets (transDig ⟨268, by decide⟩) ++ wFrame_26).length > 35; rw [List.length_append, octets_len, wFrame_len_26]; decide))]; rfl
  · rw [route_sq_270]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨271, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨271, by decide⟩) (Or.inl (by change (octets (transDig ⟨269, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨272, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨272, by decide⟩) (Or.inr (by change (octets (transDig ⟨271, by decide⟩) ++ wFrame_27).length > 35; rw [List.length_append, octets_len, wFrame_len_27]; decide))]; rfl
  · rw [route_sq_273]; rfl
  · rw [route_sq_274]; rfl
  · rw [route_sq_275]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨276, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨276, by decide⟩) (Or.inl (by change (octets (transDig ⟨272, by decide⟩) ++ [2, 0, 0, 0])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨277, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨277, by decide⟩) (Or.inr (by change (reseed ++ octets (transDig ⟨276, by decide⟩)).length > 35; rw [List.length_append, octets_len]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨278, by decide⟩) (Or.inr (by change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35; rw [List.length_append, octets_len, wFrame_len_30]; decide))]; rfl
  · rw [route_sq_279]; rfl
  · rw [route_sq_280]; rfl
  · rw [route_sq_281]; rfl
  · rw [route_sq_282]; rfl
  · rw [route_sq_283]; rfl
  · rw [route_sq_284]; rfl
  · rw [route_sq_285]; rfl
  · rw [route_sq_286]; rfl
  · rw [route_sq_287]; rfl

private theorem route_tag_c9 (i : Fin 380) (hlo : 288 ≤ i.val) (hhi : i.val < 320) :
    resTag (route v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535)) = tagFn i := by
  rcases i with ⟨v, hv⟩; dsimp only at hlo hhi ⊢; interval_cases v
  · rw [route_sq_288]; rfl
  · rw [route_sq_289]; rfl
  · rw [route_sq_290]; rfl
  · rw [route_sq_291]; rfl
  · rw [route_sq_292]; rfl
  · rw [route_sq_293]; rfl
  · rw [route_sq_294]; rfl
  · rw [route_sq_295]; rfl
  · rw [route_sq_296]; rfl
  · rw [route_sq_297]; rfl
  · rw [route_sq_298]; rfl
  · rw [route_sq_299]; rfl
  · rw [route_sq_300]; rfl
  · rw [route_sq_301]; rfl
  · rw [route_sq_302]; rfl
  · rw [route_sq_303]; rfl
  · rw [route_sq_304]; rfl
  · rw [route_sq_305]; rfl
  · rw [route_sq_306]; rfl
  · rw [route_sq_307]; rfl
  · rw [route_sq_308]; rfl
  · rw [route_sq_309]; rfl
  · rw [route_sq_310]; rfl
  · rw [route_sq_311]; rfl
  · rw [route_sq_312]; rfl
  · rw [route_sq_313]; rfl
  · rw [route_sq_314]; rfl
  · rw [route_sq_315]; rfl
  · rw [route_sq_316]; rfl
  · rw [route_sq_317]; rfl
  · rw [route_sq_318]; rfl
  · rw [route_sq_319]; rfl

private theorem route_tag_c10 (i : Fin 380) (hlo : 320 ≤ i.val) (hhi : i.val < 352) :
    resTag (route v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535)) = tagFn i := by
  rcases i with ⟨v, hv⟩; dsimp only at hlo hhi ⊢; interval_cases v
  · rw [route_sq_320]; rfl
  · rw [route_sq_321]; rfl
  · rw [route_sq_322]; rfl
  · rw [route_sq_323]; rfl
  · rw [route_sq_324]; rfl
  · rw [route_sq_325]; rfl
  · rw [route_sq_326]; rfl
  · rw [route_sq_327]; rfl
  · rw [route_sq_328]; rfl
  · rw [route_sq_329]; rfl
  · rw [route_sq_330]; rfl
  · rw [route_sq_331]; rfl
  · rw [route_sq_332]; rfl
  · rw [route_sq_333]; rfl
  · rw [route_sq_334]; rfl
  · rw [route_sq_335]; rfl
  · rw [route_sq_336]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨337, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨337, by decide⟩) (Or.inl (by change (octets (transDig ⟨278, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨338, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨338, by decide⟩) (Or.inr (by change (octets (transDig ⟨337, by decide⟩) ++ wFrame_31).length > 35; rw [List.length_append, octets_len, wFrame_len_31]; decide))]; rfl
  · rw [route_sq_339]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨340, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨340, by decide⟩) (Or.inl (by change (octets (transDig ⟨338, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨341, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨341, by decide⟩) (Or.inr (by change (octets (transDig ⟨340, by decide⟩) ++ wFrame_32).length > 35; rw [List.length_append, octets_len, wFrame_len_32]; decide))]; rfl
  · rw [route_sq_342]; rfl
  · rw [route_sq_343]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨344, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨344, by decide⟩) (Or.inl (by change (octets (transDig ⟨341, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨345, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨345, by decide⟩) (Or.inr (by change (octets (transDig ⟨344, by decide⟩) ++ wFrame_33).length > 35; rw [List.length_append, octets_len, wFrame_len_33]; decide))]; rfl
  · rw [route_sq_346]; rfl
  · rw [route_sq_347]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨348, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨348, by decide⟩) (Or.inl (by change (octets (transDig ⟨345, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨349, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨349, by decide⟩) (Or.inr (by change (octets (transDig ⟨348, by decide⟩) ++ wFrame_34).length > 35; rw [List.length_append, octets_len, wFrame_len_34]; decide))]; rfl
  · rw [route_sq_350]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨351, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨351, by decide⟩) (Or.inl (by change (octets (transDig ⟨349, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl

private theorem route_tag_c11 (i : Fin 380) (hlo : 352 ≤ i.val) (hhi : i.val < 380) :
    resTag (route v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535)) = tagFn i := by
  rcases i with ⟨v, hv⟩; dsimp only at hlo hhi ⊢; interval_cases v
  · rw [route_sq_352]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨353, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨353, by decide⟩) (Or.inl (by change (octets (transDig ⟨351, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_sq_354]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨355, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨355, by decide⟩) (Or.inl (by change (octets (transDig ⟨353, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨356, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨356, by decide⟩) (Or.inr (by change (octets (transDig ⟨355, by decide⟩) ++ wFrame_35).length > 35; rw [List.length_append, octets_len, wFrame_len_35]; decide))]; rfl
  · rw [route_sq_357]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨358, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨358, by decide⟩) (Or.inl (by change (octets (transDig ⟨356, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨359, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨359, by decide⟩) (Or.inr (by change (octets (transDig ⟨358, by decide⟩) ++ wFrame_49).length > 35; rw [List.length_append, octets_len, wFrame_len_49]; decide))]; rfl
  · rw [route_sq_360]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨361, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨361, by decide⟩) (Or.inl (by change (octets (transDig ⟨359, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨362, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨362, by decide⟩) (Or.inr (by change (octets (transDig ⟨361, by decide⟩) ++ wFrame_50).length > 35; rw [List.length_append, octets_len, wFrame_len_50]; decide))]; rfl
  · rw [route_sq_363]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨364, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨364, by decide⟩) (Or.inl (by change (octets (transDig ⟨362, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨365, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨365, by decide⟩) (Or.inr (by change (octets (transDig ⟨364, by decide⟩) ++ wFrame_51).length > 35; rw [List.length_append, octets_len, wFrame_len_51]; decide))]; rfl
  · rw [route_sq_366]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨367, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨367, by decide⟩) (Or.inl (by change (octets (transDig ⟨365, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨368, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨368, by decide⟩) (Or.inr (by change (octets (transDig ⟨367, by decide⟩) ++ wFrame_52).length > 35; rw [List.length_append, octets_len, wFrame_len_52]; decide))]; rfl
  · rw [route_sq_369]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨370, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨370, by decide⟩) (Or.inl (by change (octets (transDig ⟨368, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨371, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨371, by decide⟩) (Or.inr (by change (octets (transDig ⟨370, by decide⟩) ++ wFrame_53).length > 35; rw [List.length_append, octets_len, wFrame_len_53]; decide))]; rfl
  · rw [route_sq_372]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨373, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨373, by decide⟩) (Or.inl (by change (octets (transDig ⟨371, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨374, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨374, by decide⟩) (Or.inr (by change (octets (transDig ⟨373, by decide⟩) ++ wFrame_54).length > 35; rw [List.length_append, octets_len, wFrame_len_54]; decide))]; rfl
  · rw [route_sq_375]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨376, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨376, by decide⟩) (Or.inl (by change (octets (transDig ⟨374, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨377, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨377, by decide⟩) (Or.inr (by change (octets (transDig ⟨376, by decide⟩) ++ wFrame_55).length > 35; rw [List.length_append, octets_len, wFrame_len_55]; decide))]; rfl
  · rw [route_sq_378]; rfl
  · rw [route_eq_none_of_drop32 v2EquivF_comp tr (⟨379, by decide⟩ : Fin 2535) _ _ (tr_entry_trans ⟨379, by decide⟩) (Or.inl (by change (octets (transDig ⟨377, by decide⟩) ++ [2])[32]? ≠ some 1; rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide))]; rfl

private theorem route_tag_eq (i : Fin 380) :
    resTag (route v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535)) = tagFn i := by
  have hb : i.val / 32 < 12 := by have := i.isLt; omega
  generalize hq : i.val / 32 = q at hb
  interval_cases q
  · exact route_tag_c0 i (by omega) (by have := i.isLt; omega)
  · exact route_tag_c1 i (by omega) (by have := i.isLt; omega)
  · exact route_tag_c2 i (by omega) (by have := i.isLt; omega)
  · exact route_tag_c3 i (by omega) (by have := i.isLt; omega)
  · exact route_tag_c4 i (by omega) (by have := i.isLt; omega)
  · exact route_tag_c5 i (by omega) (by have := i.isLt; omega)
  · exact route_tag_c6 i (by omega) (by have := i.isLt; omega)
  · exact route_tag_c7 i (by omega) (by have := i.isLt; omega)
  · exact route_tag_c8 i (by omega) (by have := i.isLt; omega)
  · exact route_tag_c9 i (by omega) (by have := i.isLt; omega)
  · exact route_tag_c10 i (by omega) (by have := i.isLt; omega)
  · exact route_tag_c11 i (by omega) (by have := i.isLt; omega)
private def tagOrdFn (i : Fin 380) : Fin 380 :=
  cond (Nat.blt i.val 190)
    (cond (Nat.blt i.val 95)
      (cond (Nat.blt i.val 47)
        (cond (Nat.blt i.val 23)
          (cond (Nat.blt i.val 11)
            (cond (Nat.blt i.val 5)
              (cond (Nat.blt i.val 2)
                (cond (Nat.blt i.val 1)
                  (⟨0, by decide⟩)
                  (⟨1, by decide⟩))
                (cond (Nat.blt i.val 3)
                  (⟨3, by decide⟩)
                  (cond (Nat.blt i.val 4)
                    (⟨4, by decide⟩)
                    (⟨6, by decide⟩))))
              (cond (Nat.blt i.val 8)
                (cond (Nat.blt i.val 6)
                  (⟨7, by decide⟩)
                  (cond (Nat.blt i.val 7)
                    (⟨9, by decide⟩)
                    (⟨10, by decide⟩)))
                (cond (Nat.blt i.val 9)
                  (⟨12, by decide⟩)
                  (cond (Nat.blt i.val 10)
                    (⟨13, by decide⟩)
                    (⟨15, by decide⟩)))))
            (cond (Nat.blt i.val 17)
              (cond (Nat.blt i.val 14)
                (cond (Nat.blt i.val 12)
                  (⟨16, by decide⟩)
                  (cond (Nat.blt i.val 13)
                    (⟨18, by decide⟩)
                    (⟨19, by decide⟩)))
                (cond (Nat.blt i.val 15)
                  (⟨21, by decide⟩)
                  (cond (Nat.blt i.val 16)
                    (⟨22, by decide⟩)
                    (⟨24, by decide⟩))))
              (cond (Nat.blt i.val 20)
                (cond (Nat.blt i.val 18)
                  (⟨25, by decide⟩)
                  (cond (Nat.blt i.val 19)
                    (⟨27, by decide⟩)
                    (⟨28, by decide⟩)))
                (cond (Nat.blt i.val 21)
                  (⟨30, by decide⟩)
                  (cond (Nat.blt i.val 22)
                    (⟨31, by decide⟩)
                    (⟨33, by decide⟩))))))
          (cond (Nat.blt i.val 35)
            (cond (Nat.blt i.val 29)
              (cond (Nat.blt i.val 26)
                (cond (Nat.blt i.val 24)
                  (⟨34, by decide⟩)
                  (cond (Nat.blt i.val 25)
                    (⟨36, by decide⟩)
                    (⟨37, by decide⟩)))
                (cond (Nat.blt i.val 27)
                  (⟨39, by decide⟩)
                  (cond (Nat.blt i.val 28)
                    (⟨40, by decide⟩)
                    (⟨42, by decide⟩))))
              (cond (Nat.blt i.val 32)
                (cond (Nat.blt i.val 30)
                  (⟨43, by decide⟩)
                  (cond (Nat.blt i.val 31)
                    (⟨45, by decide⟩)
                    (⟨46, by decide⟩)))
                (cond (Nat.blt i.val 33)
                  (⟨48, by decide⟩)
                  (cond (Nat.blt i.val 34)
                    (⟨49, by decide⟩)
                    (⟨51, by decide⟩)))))
            (cond (Nat.blt i.val 41)
              (cond (Nat.blt i.val 38)
                (cond (Nat.blt i.val 36)
                  (⟨52, by decide⟩)
                  (cond (Nat.blt i.val 37)
                    (⟨54, by decide⟩)
                    (⟨55, by decide⟩)))
                (cond (Nat.blt i.val 39)
                  (⟨57, by decide⟩)
                  (cond (Nat.blt i.val 40)
                    (⟨58, by decide⟩)
                    (⟨60, by decide⟩))))
              (cond (Nat.blt i.val 44)
                (cond (Nat.blt i.val 42)
                  (⟨61, by decide⟩)
                  (cond (Nat.blt i.val 43)
                    (⟨63, by decide⟩)
                    (⟨64, by decide⟩)))
                (cond (Nat.blt i.val 45)
                  (⟨66, by decide⟩)
                  (cond (Nat.blt i.val 46)
                    (⟨67, by decide⟩)
                    (⟨69, by decide⟩)))))))
        (cond (Nat.blt i.val 71)
          (cond (Nat.blt i.val 59)
            (cond (Nat.blt i.val 53)
              (cond (Nat.blt i.val 50)
                (cond (Nat.blt i.val 48)
                  (⟨70, by decide⟩)
                  (cond (Nat.blt i.val 49)
                    (⟨72, by decide⟩)
                    (⟨73, by decide⟩)))
                (cond (Nat.blt i.val 51)
                  (⟨75, by decide⟩)
                  (cond (Nat.blt i.val 52)
                    (⟨76, by decide⟩)
                    (⟨78, by decide⟩))))
              (cond (Nat.blt i.val 56)
                (cond (Nat.blt i.val 54)
                  (⟨79, by decide⟩)
                  (cond (Nat.blt i.val 55)
                    (⟨81, by decide⟩)
                    (⟨82, by decide⟩)))
                (cond (Nat.blt i.val 57)
                  (⟨86, by decide⟩)
                  (cond (Nat.blt i.val 58)
                    (⟨87, by decide⟩)
                    (⟨88, by decide⟩)))))
            (cond (Nat.blt i.val 65)
              (cond (Nat.blt i.val 62)
                (cond (Nat.blt i.val 60)
                  (⟨147, by decide⟩)
                  (cond (Nat.blt i.val 61)
                    (⟨148, by decide⟩)
                    (⟨150, by decide⟩)))
                (cond (Nat.blt i.val 63)
                  (⟨151, by decide⟩)
                  (cond (Nat.blt i.val 64)
                    (⟨154, by decide⟩)
                    (⟨155, by decide⟩))))
              (cond (Nat.blt i.val 68)
                (cond (Nat.blt i.val 66)
                  (⟨158, by decide⟩)
                  (cond (Nat.blt i.val 67)
                    (⟨159, by decide⟩)
                    (⟨161, by decide⟩)))
                (cond (Nat.blt i.val 69)
                  (⟨163, by decide⟩)
                  (cond (Nat.blt i.val 70)
                    (⟨165, by decide⟩)
                    (⟨166, by decide⟩))))))
          (cond (Nat.blt i.val 83)
            (cond (Nat.blt i.val 77)
              (cond (Nat.blt i.val 74)
                (cond (Nat.blt i.val 72)
                  (⟨168, by decide⟩)
                  (cond (Nat.blt i.val 73)
                    (⟨169, by decide⟩)
                    (⟨171, by decide⟩)))
                (cond (Nat.blt i.val 75)
                  (⟨172, by decide⟩)
                  (cond (Nat.blt i.val 76)
                    (⟨174, by decide⟩)
                    (⟨175, by decide⟩))))
              (cond (Nat.blt i.val 80)
                (cond (Nat.blt i.val 78)
                  (⟨177, by decide⟩)
                  (cond (Nat.blt i.val 79)
                    (⟨178, by decide⟩)
                    (⟨180, by decide⟩)))
                (cond (Nat.blt i.val 81)
                  (⟨181, by decide⟩)
                  (cond (Nat.blt i.val 82)
                    (⟨183, by decide⟩)
                    (⟨184, by decide⟩)))))
            (cond (Nat.blt i.val 89)
              (cond (Nat.blt i.val 86)
                (cond (Nat.blt i.val 84)
                  (⟨186, by decide⟩)
                  (cond (Nat.blt i.val 85)
                    (⟨187, by decide⟩)
                    (⟨189, by decide⟩)))
                (cond (Nat.blt i.val 87)
                  (⟨190, by decide⟩)
                  (cond (Nat.blt i.val 88)
                    (⟨191, by decide⟩)
                    (⟨193, by decide⟩))))
              (cond (Nat.blt i.val 92)
                (cond (Nat.blt i.val 90)
                  (⟨194, by decide⟩)
                  (cond (Nat.blt i.val 91)
                    (⟨196, by decide⟩)
                    (⟨197, by decide⟩)))
                (cond (Nat.blt i.val 93)
                  (⟨199, by decide⟩)
                  (cond (Nat.blt i.val 94)
                    (⟨200, by decide⟩)
                    (⟨202, by decide⟩))))))))
      (cond (Nat.blt i.val 142)
        (cond (Nat.blt i.val 118)
          (cond (Nat.blt i.val 106)
            (cond (Nat.blt i.val 100)
              (cond (Nat.blt i.val 97)
                (cond (Nat.blt i.val 96)
                  (⟨203, by decide⟩)
                  (⟨205, by decide⟩))
                (cond (Nat.blt i.val 98)
                  (⟨206, by decide⟩)
                  (cond (Nat.blt i.val 99)
                    (⟨208, by decide⟩)
                    (⟨209, by decide⟩))))
              (cond (Nat.blt i.val 103)
                (cond (Nat.blt i.val 101)
                  (⟨211, by decide⟩)
                  (cond (Nat.blt i.val 102)
                    (⟨212, by decide⟩)
                    (⟨214, by decide⟩)))
                (cond (Nat.blt i.val 104)
                  (⟨215, by decide⟩)
                  (cond (Nat.blt i.val 105)
                    (⟨217, by decide⟩)
                    (⟨218, by decide⟩)))))
            (cond (Nat.blt i.val 112)
              (cond (Nat.blt i.val 109)
                (cond (Nat.blt i.val 107)
                  (⟨220, by decide⟩)
                  (cond (Nat.blt i.val 108)
                    (⟨221, by decide⟩)
                    (⟨223, by decide⟩)))
                (cond (Nat.blt i.val 110)
                  (⟨224, by decide⟩)
                  (cond (Nat.blt i.val 111)
                    (⟨226, by decide⟩)
                    (⟨227, by decide⟩))))
              (cond (Nat.blt i.val 115)
                (cond (Nat.blt i.val 113)
                  (⟨229, by decide⟩)
                  (cond (Nat.blt i.val 114)
                    (⟨230, by decide⟩)
                    (⟨232, by decide⟩)))
                (cond (Nat.blt i.val 116)
                  (⟨233, by decide⟩)
                  (cond (Nat.blt i.val 117)
                    (⟨235, by decide⟩)
                    (⟨236, by decide⟩))))))
          (cond (Nat.blt i.val 130)
            (cond (Nat.blt i.val 124)
              (cond (Nat.blt i.val 121)
                (cond (Nat.blt i.val 119)
                  (⟨238, by decide⟩)
                  (cond (Nat.blt i.val 120)
                    (⟨239, by decide⟩)
                    (⟨241, by decide⟩)))
                (cond (Nat.blt i.val 122)
                  (⟨242, by decide⟩)
                  (cond (Nat.blt i.val 123)
                    (⟨244, by decide⟩)
                    (⟨245, by decide⟩))))
              (cond (Nat.blt i.val 127)
                (cond (Nat.blt i.val 125)
                  (⟨247, by decide⟩)
                  (cond (Nat.blt i.val 126)
                    (⟨248, by decide⟩)
                    (⟨250, by decide⟩)))
                (cond (Nat.blt i.val 128)
                  (⟨251, by decide⟩)
                  (cond (Nat.blt i.val 129)
                    (⟨253, by decide⟩)
                    (⟨254, by decide⟩)))))
            (cond (Nat.blt i.val 136)
              (cond (Nat.blt i.val 133)
                (cond (Nat.blt i.val 131)
                  (⟨256, by decide⟩)
                  (cond (Nat.blt i.val 132)
                    (⟨257, by decide⟩)
                    (⟨259, by decide⟩)))
                (cond (Nat.blt i.val 134)
                  (⟨260, by decide⟩)
                  (cond (Nat.blt i.val 135)
                    (⟨262, by decide⟩)
                    (⟨263, by decide⟩))))
              (cond (Nat.blt i.val 139)
                (cond (Nat.blt i.val 137)
                  (⟨265, by decide⟩)
                  (cond (Nat.blt i.val 138)
                    (⟨266, by decide⟩)
                    (⟨268, by decide⟩)))
                (cond (Nat.blt i.val 140)
                  (⟨269, by decide⟩)
                  (cond (Nat.blt i.val 141)
                    (⟨271, by decide⟩)
                    (⟨272, by decide⟩)))))))
        (cond (Nat.blt i.val 166)
          (cond (Nat.blt i.val 154)
            (cond (Nat.blt i.val 148)
              (cond (Nat.blt i.val 145)
                (cond (Nat.blt i.val 143)
                  (⟨276, by decide⟩)
                  (cond (Nat.blt i.val 144)
                    (⟨277, by decide⟩)
                    (⟨278, by decide⟩)))
                (cond (Nat.blt i.val 146)
                  (⟨337, by decide⟩)
                  (cond (Nat.blt i.val 147)
                    (⟨338, by decide⟩)
                    (⟨340, by decide⟩))))
              (cond (Nat.blt i.val 151)
                (cond (Nat.blt i.val 149)
                  (⟨341, by decide⟩)
                  (cond (Nat.blt i.val 150)
                    (⟨344, by decide⟩)
                    (⟨345, by decide⟩)))
                (cond (Nat.blt i.val 152)
                  (⟨348, by decide⟩)
                  (cond (Nat.blt i.val 153)
                    (⟨349, by decide⟩)
                    (⟨351, by decide⟩)))))
            (cond (Nat.blt i.val 160)
              (cond (Nat.blt i.val 157)
                (cond (Nat.blt i.val 155)
                  (⟨353, by decide⟩)
                  (cond (Nat.blt i.val 156)
                    (⟨355, by decide⟩)
                    (⟨356, by decide⟩)))
                (cond (Nat.blt i.val 158)
                  (⟨358, by decide⟩)
                  (cond (Nat.blt i.val 159)
                    (⟨359, by decide⟩)
                    (⟨361, by decide⟩))))
              (cond (Nat.blt i.val 163)
                (cond (Nat.blt i.val 161)
                  (⟨362, by decide⟩)
                  (cond (Nat.blt i.val 162)
                    (⟨364, by decide⟩)
                    (⟨365, by decide⟩)))
                (cond (Nat.blt i.val 164)
                  (⟨367, by decide⟩)
                  (cond (Nat.blt i.val 165)
                    (⟨368, by decide⟩)
                    (⟨370, by decide⟩))))))
          (cond (Nat.blt i.val 178)
            (cond (Nat.blt i.val 172)
              (cond (Nat.blt i.val 169)
                (cond (Nat.blt i.val 167)
                  (⟨371, by decide⟩)
                  (cond (Nat.blt i.val 168)
                    (⟨373, by decide⟩)
                    (⟨374, by decide⟩)))
                (cond (Nat.blt i.val 170)
                  (⟨376, by decide⟩)
                  (cond (Nat.blt i.val 171)
                    (⟨377, by decide⟩)
                    (⟨379, by decide⟩))))
              (cond (Nat.blt i.val 175)
                (cond (Nat.blt i.val 173)
                  (⟨2, by decide⟩)
                  (cond (Nat.blt i.val 174)
                    (⟨5, by decide⟩)
                    (⟨8, by decide⟩)))
                (cond (Nat.blt i.val 176)
                  (⟨11, by decide⟩)
                  (cond (Nat.blt i.val 177)
                    (⟨14, by decide⟩)
                    (⟨17, by decide⟩)))))
            (cond (Nat.blt i.val 184)
              (cond (Nat.blt i.val 181)
                (cond (Nat.blt i.val 179)
                  (⟨20, by decide⟩)
                  (cond (Nat.blt i.val 180)
                    (⟨23, by decide⟩)
                    (⟨26, by decide⟩)))
                (cond (Nat.blt i.val 182)
                  (⟨29, by decide⟩)
                  (cond (Nat.blt i.val 183)
                    (⟨32, by decide⟩)
                    (⟨35, by decide⟩))))
              (cond (Nat.blt i.val 187)
                (cond (Nat.blt i.val 185)
                  (⟨38, by decide⟩)
                  (cond (Nat.blt i.val 186)
                    (⟨41, by decide⟩)
                    (⟨44, by decide⟩)))
                (cond (Nat.blt i.val 188)
                  (⟨47, by decide⟩)
                  (cond (Nat.blt i.val 189)
                    (⟨50, by decide⟩)
                    (⟨53, by decide⟩)))))))))
    (cond (Nat.blt i.val 285)
      (cond (Nat.blt i.val 237)
        (cond (Nat.blt i.val 213)
          (cond (Nat.blt i.val 201)
            (cond (Nat.blt i.val 195)
              (cond (Nat.blt i.val 192)
                (cond (Nat.blt i.val 191)
                  (⟨56, by decide⟩)
                  (⟨59, by decide⟩))
                (cond (Nat.blt i.val 193)
                  (⟨62, by decide⟩)
                  (cond (Nat.blt i.val 194)
                    (⟨65, by decide⟩)
                    (⟨68, by decide⟩))))
              (cond (Nat.blt i.val 198)
                (cond (Nat.blt i.val 196)
                  (⟨71, by decide⟩)
                  (cond (Nat.blt i.val 197)
                    (⟨74, by decide⟩)
                    (⟨77, by decide⟩)))
                (cond (Nat.blt i.val 199)
                  (⟨80, by decide⟩)
                  (cond (Nat.blt i.val 200)
                    (⟨83, by decide⟩)
                    (⟨84, by decide⟩)))))
            (cond (Nat.blt i.val 207)
              (cond (Nat.blt i.val 204)
                (cond (Nat.blt i.val 202)
                  (⟨85, by decide⟩)
                  (cond (Nat.blt i.val 203)
                    (⟨89, by decide⟩)
                    (⟨90, by decide⟩)))
                (cond (Nat.blt i.val 205)
                  (⟨91, by decide⟩)
                  (cond (Nat.blt i.val 206)
                    (⟨92, by decide⟩)
                    (⟨93, by decide⟩))))
              (cond (Nat.blt i.val 210)
                (cond (Nat.blt i.val 208)
                  (⟨94, by decide⟩)
                  (cond (Nat.blt i.val 209)
                    (⟨95, by decide⟩)
                    (⟨96, by decide⟩)))
                (cond (Nat.blt i.val 211)
                  (⟨97, by decide⟩)
                  (cond (Nat.blt i.val 212)
                    (⟨98, by decide⟩)
                    (⟨99, by decide⟩))))))
          (cond (Nat.blt i.val 225)
            (cond (Nat.blt i.val 219)
              (cond (Nat.blt i.val 216)
                (cond (Nat.blt i.val 214)
                  (⟨100, by decide⟩)
                  (cond (Nat.blt i.val 215)
                    (⟨101, by decide⟩)
                    (⟨102, by decide⟩)))
                (cond (Nat.blt i.val 217)
                  (⟨103, by decide⟩)
                  (cond (Nat.blt i.val 218)
                    (⟨104, by decide⟩)
                    (⟨105, by decide⟩))))
              (cond (Nat.blt i.val 222)
                (cond (Nat.blt i.val 220)
                  (⟨106, by decide⟩)
                  (cond (Nat.blt i.val 221)
                    (⟨107, by decide⟩)
                    (⟨108, by decide⟩)))
                (cond (Nat.blt i.val 223)
                  (⟨109, by decide⟩)
                  (cond (Nat.blt i.val 224)
                    (⟨110, by decide⟩)
                    (⟨111, by decide⟩)))))
            (cond (Nat.blt i.val 231)
              (cond (Nat.blt i.val 228)
                (cond (Nat.blt i.val 226)
                  (⟨112, by decide⟩)
                  (cond (Nat.blt i.val 227)
                    (⟨113, by decide⟩)
                    (⟨114, by decide⟩)))
                (cond (Nat.blt i.val 229)
                  (⟨115, by decide⟩)
                  (cond (Nat.blt i.val 230)
                    (⟨116, by decide⟩)
                    (⟨117, by decide⟩))))
              (cond (Nat.blt i.val 234)
                (cond (Nat.blt i.val 232)
                  (⟨118, by decide⟩)
                  (cond (Nat.blt i.val 233)
                    (⟨119, by decide⟩)
                    (⟨120, by decide⟩)))
                (cond (Nat.blt i.val 235)
                  (⟨121, by decide⟩)
                  (cond (Nat.blt i.val 236)
                    (⟨122, by decide⟩)
                    (⟨123, by decide⟩)))))))
        (cond (Nat.blt i.val 261)
          (cond (Nat.blt i.val 249)
            (cond (Nat.blt i.val 243)
              (cond (Nat.blt i.val 240)
                (cond (Nat.blt i.val 238)
                  (⟨124, by decide⟩)
                  (cond (Nat.blt i.val 239)
                    (⟨125, by decide⟩)
                    (⟨126, by decide⟩)))
                (cond (Nat.blt i.val 241)
                  (⟨127, by decide⟩)
                  (cond (Nat.blt i.val 242)
                    (⟨128, by decide⟩)
                    (⟨129, by decide⟩))))
              (cond (Nat.blt i.val 246)
                (cond (Nat.blt i.val 244)
                  (⟨130, by decide⟩)
                  (cond (Nat.blt i.val 245)
                    (⟨131, by decide⟩)
                    (⟨132, by decide⟩)))
                (cond (Nat.blt i.val 247)
                  (⟨133, by decide⟩)
                  (cond (Nat.blt i.val 248)
                    (⟨134, by decide⟩)
                    (⟨135, by decide⟩)))))
            (cond (Nat.blt i.val 255)
              (cond (Nat.blt i.val 252)
                (cond (Nat.blt i.val 250)
                  (⟨136, by decide⟩)
                  (cond (Nat.blt i.val 251)
                    (⟨137, by decide⟩)
                    (⟨138, by decide⟩)))
                (cond (Nat.blt i.val 253)
                  (⟨139, by decide⟩)
                  (cond (Nat.blt i.val 254)
                    (⟨140, by decide⟩)
                    (⟨141, by decide⟩))))
              (cond (Nat.blt i.val 258)
                (cond (Nat.blt i.val 256)
                  (⟨142, by decide⟩)
                  (cond (Nat.blt i.val 257)
                    (⟨143, by decide⟩)
                    (⟨144, by decide⟩)))
                (cond (Nat.blt i.val 259)
                  (⟨145, by decide⟩)
                  (cond (Nat.blt i.val 260)
                    (⟨146, by decide⟩)
                    (⟨149, by decide⟩))))))
          (cond (Nat.blt i.val 273)
            (cond (Nat.blt i.val 267)
              (cond (Nat.blt i.val 264)
                (cond (Nat.blt i.val 262)
                  (⟨152, by decide⟩)
                  (cond (Nat.blt i.val 263)
                    (⟨153, by decide⟩)
                    (⟨156, by decide⟩)))
                (cond (Nat.blt i.val 265)
                  (⟨157, by decide⟩)
                  (cond (Nat.blt i.val 266)
                    (⟨160, by decide⟩)
                    (⟨162, by decide⟩))))
              (cond (Nat.blt i.val 270)
                (cond (Nat.blt i.val 268)
                  (⟨164, by decide⟩)
                  (cond (Nat.blt i.val 269)
                    (⟨167, by decide⟩)
                    (⟨170, by decide⟩)))
                (cond (Nat.blt i.val 271)
                  (⟨173, by decide⟩)
                  (cond (Nat.blt i.val 272)
                    (⟨176, by decide⟩)
                    (⟨179, by decide⟩)))))
            (cond (Nat.blt i.val 279)
              (cond (Nat.blt i.val 276)
                (cond (Nat.blt i.val 274)
                  (⟨182, by decide⟩)
                  (cond (Nat.blt i.val 275)
                    (⟨185, by decide⟩)
                    (⟨188, by decide⟩)))
                (cond (Nat.blt i.val 277)
                  (⟨192, by decide⟩)
                  (cond (Nat.blt i.val 278)
                    (⟨195, by decide⟩)
                    (⟨198, by decide⟩))))
              (cond (Nat.blt i.val 282)
                (cond (Nat.blt i.val 280)
                  (⟨201, by decide⟩)
                  (cond (Nat.blt i.val 281)
                    (⟨204, by decide⟩)
                    (⟨207, by decide⟩)))
                (cond (Nat.blt i.val 283)
                  (⟨210, by decide⟩)
                  (cond (Nat.blt i.val 284)
                    (⟨213, by decide⟩)
                    (⟨216, by decide⟩))))))))
      (cond (Nat.blt i.val 332)
        (cond (Nat.blt i.val 308)
          (cond (Nat.blt i.val 296)
            (cond (Nat.blt i.val 290)
              (cond (Nat.blt i.val 287)
                (cond (Nat.blt i.val 286)
                  (⟨219, by decide⟩)
                  (⟨222, by decide⟩))
                (cond (Nat.blt i.val 288)
                  (⟨225, by decide⟩)
                  (cond (Nat.blt i.val 289)
                    (⟨228, by decide⟩)
                    (⟨231, by decide⟩))))
              (cond (Nat.blt i.val 293)
                (cond (Nat.blt i.val 291)
                  (⟨234, by decide⟩)
                  (cond (Nat.blt i.val 292)
                    (⟨237, by decide⟩)
                    (⟨240, by decide⟩)))
                (cond (Nat.blt i.val 294)
                  (⟨243, by decide⟩)
                  (cond (Nat.blt i.val 295)
                    (⟨246, by decide⟩)
                    (⟨249, by decide⟩)))))
            (cond (Nat.blt i.val 302)
              (cond (Nat.blt i.val 299)
                (cond (Nat.blt i.val 297)
                  (⟨252, by decide⟩)
                  (cond (Nat.blt i.val 298)
                    (⟨255, by decide⟩)
                    (⟨258, by decide⟩)))
                (cond (Nat.blt i.val 300)
                  (⟨261, by decide⟩)
                  (cond (Nat.blt i.val 301)
                    (⟨264, by decide⟩)
                    (⟨267, by decide⟩))))
              (cond (Nat.blt i.val 305)
                (cond (Nat.blt i.val 303)
                  (⟨270, by decide⟩)
                  (cond (Nat.blt i.val 304)
                    (⟨273, by decide⟩)
                    (⟨274, by decide⟩)))
                (cond (Nat.blt i.val 306)
                  (⟨275, by decide⟩)
                  (cond (Nat.blt i.val 307)
                    (⟨279, by decide⟩)
                    (⟨280, by decide⟩))))))
          (cond (Nat.blt i.val 320)
            (cond (Nat.blt i.val 314)
              (cond (Nat.blt i.val 311)
                (cond (Nat.blt i.val 309)
                  (⟨281, by decide⟩)
                  (cond (Nat.blt i.val 310)
                    (⟨282, by decide⟩)
                    (⟨283, by decide⟩)))
                (cond (Nat.blt i.val 312)
                  (⟨284, by decide⟩)
                  (cond (Nat.blt i.val 313)
                    (⟨285, by decide⟩)
                    (⟨286, by decide⟩))))
              (cond (Nat.blt i.val 317)
                (cond (Nat.blt i.val 315)
                  (⟨287, by decide⟩)
                  (cond (Nat.blt i.val 316)
                    (⟨288, by decide⟩)
                    (⟨289, by decide⟩)))
                (cond (Nat.blt i.val 318)
                  (⟨290, by decide⟩)
                  (cond (Nat.blt i.val 319)
                    (⟨291, by decide⟩)
                    (⟨292, by decide⟩)))))
            (cond (Nat.blt i.val 326)
              (cond (Nat.blt i.val 323)
                (cond (Nat.blt i.val 321)
                  (⟨293, by decide⟩)
                  (cond (Nat.blt i.val 322)
                    (⟨294, by decide⟩)
                    (⟨295, by decide⟩)))
                (cond (Nat.blt i.val 324)
                  (⟨296, by decide⟩)
                  (cond (Nat.blt i.val 325)
                    (⟨297, by decide⟩)
                    (⟨298, by decide⟩))))
              (cond (Nat.blt i.val 329)
                (cond (Nat.blt i.val 327)
                  (⟨299, by decide⟩)
                  (cond (Nat.blt i.val 328)
                    (⟨300, by decide⟩)
                    (⟨301, by decide⟩)))
                (cond (Nat.blt i.val 330)
                  (⟨302, by decide⟩)
                  (cond (Nat.blt i.val 331)
                    (⟨303, by decide⟩)
                    (⟨304, by decide⟩)))))))
        (cond (Nat.blt i.val 356)
          (cond (Nat.blt i.val 344)
            (cond (Nat.blt i.val 338)
              (cond (Nat.blt i.val 335)
                (cond (Nat.blt i.val 333)
                  (⟨305, by decide⟩)
                  (cond (Nat.blt i.val 334)
                    (⟨306, by decide⟩)
                    (⟨307, by decide⟩)))
                (cond (Nat.blt i.val 336)
                  (⟨308, by decide⟩)
                  (cond (Nat.blt i.val 337)
                    (⟨309, by decide⟩)
                    (⟨310, by decide⟩))))
              (cond (Nat.blt i.val 341)
                (cond (Nat.blt i.val 339)
                  (⟨311, by decide⟩)
                  (cond (Nat.blt i.val 340)
                    (⟨312, by decide⟩)
                    (⟨313, by decide⟩)))
                (cond (Nat.blt i.val 342)
                  (⟨314, by decide⟩)
                  (cond (Nat.blt i.val 343)
                    (⟨315, by decide⟩)
                    (⟨316, by decide⟩)))))
            (cond (Nat.blt i.val 350)
              (cond (Nat.blt i.val 347)
                (cond (Nat.blt i.val 345)
                  (⟨317, by decide⟩)
                  (cond (Nat.blt i.val 346)
                    (⟨318, by decide⟩)
                    (⟨319, by decide⟩)))
                (cond (Nat.blt i.val 348)
                  (⟨320, by decide⟩)
                  (cond (Nat.blt i.val 349)
                    (⟨321, by decide⟩)
                    (⟨322, by decide⟩))))
              (cond (Nat.blt i.val 353)
                (cond (Nat.blt i.val 351)
                  (⟨323, by decide⟩)
                  (cond (Nat.blt i.val 352)
                    (⟨324, by decide⟩)
                    (⟨325, by decide⟩)))
                (cond (Nat.blt i.val 354)
                  (⟨326, by decide⟩)
                  (cond (Nat.blt i.val 355)
                    (⟨327, by decide⟩)
                    (⟨328, by decide⟩))))))
          (cond (Nat.blt i.val 368)
            (cond (Nat.blt i.val 362)
              (cond (Nat.blt i.val 359)
                (cond (Nat.blt i.val 357)
                  (⟨329, by decide⟩)
                  (cond (Nat.blt i.val 358)
                    (⟨330, by decide⟩)
                    (⟨331, by decide⟩)))
                (cond (Nat.blt i.val 360)
                  (⟨332, by decide⟩)
                  (cond (Nat.blt i.val 361)
                    (⟨333, by decide⟩)
                    (⟨334, by decide⟩))))
              (cond (Nat.blt i.val 365)
                (cond (Nat.blt i.val 363)
                  (⟨335, by decide⟩)
                  (cond (Nat.blt i.val 364)
                    (⟨336, by decide⟩)
                    (⟨339, by decide⟩)))
                (cond (Nat.blt i.val 366)
                  (⟨342, by decide⟩)
                  (cond (Nat.blt i.val 367)
                    (⟨343, by decide⟩)
                    (⟨346, by decide⟩)))))
            (cond (Nat.blt i.val 374)
              (cond (Nat.blt i.val 371)
                (cond (Nat.blt i.val 369)
                  (⟨347, by decide⟩)
                  (cond (Nat.blt i.val 370)
                    (⟨350, by decide⟩)
                    (⟨352, by decide⟩)))
                (cond (Nat.blt i.val 372)
                  (⟨354, by decide⟩)
                  (cond (Nat.blt i.val 373)
                    (⟨357, by decide⟩)
                    (⟨360, by decide⟩))))
              (cond (Nat.blt i.val 377)
                (cond (Nat.blt i.val 375)
                  (⟨363, by decide⟩)
                  (cond (Nat.blt i.val 376)
                    (⟨366, by decide⟩)
                    (⟨369, by decide⟩)))
                (cond (Nat.blt i.val 378)
                  (⟨372, by decide⟩)
                  (cond (Nat.blt i.val 379)
                    (⟨375, by decide⟩)
                    (⟨378, by decide⟩)))))))))
private def tagRankFn (i : Fin 380) : Fin 380 :=
  cond (Nat.blt i.val 190)
    (cond (Nat.blt i.val 95)
      (cond (Nat.blt i.val 47)
        (cond (Nat.blt i.val 23)
          (cond (Nat.blt i.val 11)
            (cond (Nat.blt i.val 5)
              (cond (Nat.blt i.val 2)
                (cond (Nat.blt i.val 1)
                  (⟨0, by decide⟩)
                  (⟨1, by decide⟩))
                (cond (Nat.blt i.val 3)
                  (⟨172, by decide⟩)
                  (cond (Nat.blt i.val 4)
                    (⟨2, by decide⟩)
                    (⟨3, by decide⟩))))
              (cond (Nat.blt i.val 8)
                (cond (Nat.blt i.val 6)
                  (⟨173, by decide⟩)
                  (cond (Nat.blt i.val 7)
                    (⟨4, by decide⟩)
                    (⟨5, by decide⟩)))
                (cond (Nat.blt i.val 9)
                  (⟨174, by decide⟩)
                  (cond (Nat.blt i.val 10)
                    (⟨6, by decide⟩)
                    (⟨7, by decide⟩)))))
            (cond (Nat.blt i.val 17)
              (cond (Nat.blt i.val 14)
                (cond (Nat.blt i.val 12)
                  (⟨175, by decide⟩)
                  (cond (Nat.blt i.val 13)
                    (⟨8, by decide⟩)
                    (⟨9, by decide⟩)))
                (cond (Nat.blt i.val 15)
                  (⟨176, by decide⟩)
                  (cond (Nat.blt i.val 16)
                    (⟨10, by decide⟩)
                    (⟨11, by decide⟩))))
              (cond (Nat.blt i.val 20)
                (cond (Nat.blt i.val 18)
                  (⟨177, by decide⟩)
                  (cond (Nat.blt i.val 19)
                    (⟨12, by decide⟩)
                    (⟨13, by decide⟩)))
                (cond (Nat.blt i.val 21)
                  (⟨178, by decide⟩)
                  (cond (Nat.blt i.val 22)
                    (⟨14, by decide⟩)
                    (⟨15, by decide⟩))))))
          (cond (Nat.blt i.val 35)
            (cond (Nat.blt i.val 29)
              (cond (Nat.blt i.val 26)
                (cond (Nat.blt i.val 24)
                  (⟨179, by decide⟩)
                  (cond (Nat.blt i.val 25)
                    (⟨16, by decide⟩)
                    (⟨17, by decide⟩)))
                (cond (Nat.blt i.val 27)
                  (⟨180, by decide⟩)
                  (cond (Nat.blt i.val 28)
                    (⟨18, by decide⟩)
                    (⟨19, by decide⟩))))
              (cond (Nat.blt i.val 32)
                (cond (Nat.blt i.val 30)
                  (⟨181, by decide⟩)
                  (cond (Nat.blt i.val 31)
                    (⟨20, by decide⟩)
                    (⟨21, by decide⟩)))
                (cond (Nat.blt i.val 33)
                  (⟨182, by decide⟩)
                  (cond (Nat.blt i.val 34)
                    (⟨22, by decide⟩)
                    (⟨23, by decide⟩)))))
            (cond (Nat.blt i.val 41)
              (cond (Nat.blt i.val 38)
                (cond (Nat.blt i.val 36)
                  (⟨183, by decide⟩)
                  (cond (Nat.blt i.val 37)
                    (⟨24, by decide⟩)
                    (⟨25, by decide⟩)))
                (cond (Nat.blt i.val 39)
                  (⟨184, by decide⟩)
                  (cond (Nat.blt i.val 40)
                    (⟨26, by decide⟩)
                    (⟨27, by decide⟩))))
              (cond (Nat.blt i.val 44)
                (cond (Nat.blt i.val 42)
                  (⟨185, by decide⟩)
                  (cond (Nat.blt i.val 43)
                    (⟨28, by decide⟩)
                    (⟨29, by decide⟩)))
                (cond (Nat.blt i.val 45)
                  (⟨186, by decide⟩)
                  (cond (Nat.blt i.val 46)
                    (⟨30, by decide⟩)
                    (⟨31, by decide⟩)))))))
        (cond (Nat.blt i.val 71)
          (cond (Nat.blt i.val 59)
            (cond (Nat.blt i.val 53)
              (cond (Nat.blt i.val 50)
                (cond (Nat.blt i.val 48)
                  (⟨187, by decide⟩)
                  (cond (Nat.blt i.val 49)
                    (⟨32, by decide⟩)
                    (⟨33, by decide⟩)))
                (cond (Nat.blt i.val 51)
                  (⟨188, by decide⟩)
                  (cond (Nat.blt i.val 52)
                    (⟨34, by decide⟩)
                    (⟨35, by decide⟩))))
              (cond (Nat.blt i.val 56)
                (cond (Nat.blt i.val 54)
                  (⟨189, by decide⟩)
                  (cond (Nat.blt i.val 55)
                    (⟨36, by decide⟩)
                    (⟨37, by decide⟩)))
                (cond (Nat.blt i.val 57)
                  (⟨190, by decide⟩)
                  (cond (Nat.blt i.val 58)
                    (⟨38, by decide⟩)
                    (⟨39, by decide⟩)))))
            (cond (Nat.blt i.val 65)
              (cond (Nat.blt i.val 62)
                (cond (Nat.blt i.val 60)
                  (⟨191, by decide⟩)
                  (cond (Nat.blt i.val 61)
                    (⟨40, by decide⟩)
                    (⟨41, by decide⟩)))
                (cond (Nat.blt i.val 63)
                  (⟨192, by decide⟩)
                  (cond (Nat.blt i.val 64)
                    (⟨42, by decide⟩)
                    (⟨43, by decide⟩))))
              (cond (Nat.blt i.val 68)
                (cond (Nat.blt i.val 66)
                  (⟨193, by decide⟩)
                  (cond (Nat.blt i.val 67)
                    (⟨44, by decide⟩)
                    (⟨45, by decide⟩)))
                (cond (Nat.blt i.val 69)
                  (⟨194, by decide⟩)
                  (cond (Nat.blt i.val 70)
                    (⟨46, by decide⟩)
                    (⟨47, by decide⟩))))))
          (cond (Nat.blt i.val 83)
            (cond (Nat.blt i.val 77)
              (cond (Nat.blt i.val 74)
                (cond (Nat.blt i.val 72)
                  (⟨195, by decide⟩)
                  (cond (Nat.blt i.val 73)
                    (⟨48, by decide⟩)
                    (⟨49, by decide⟩)))
                (cond (Nat.blt i.val 75)
                  (⟨196, by decide⟩)
                  (cond (Nat.blt i.val 76)
                    (⟨50, by decide⟩)
                    (⟨51, by decide⟩))))
              (cond (Nat.blt i.val 80)
                (cond (Nat.blt i.val 78)
                  (⟨197, by decide⟩)
                  (cond (Nat.blt i.val 79)
                    (⟨52, by decide⟩)
                    (⟨53, by decide⟩)))
                (cond (Nat.blt i.val 81)
                  (⟨198, by decide⟩)
                  (cond (Nat.blt i.val 82)
                    (⟨54, by decide⟩)
                    (⟨55, by decide⟩)))))
            (cond (Nat.blt i.val 89)
              (cond (Nat.blt i.val 86)
                (cond (Nat.blt i.val 84)
                  (⟨199, by decide⟩)
                  (cond (Nat.blt i.val 85)
                    (⟨200, by decide⟩)
                    (⟨201, by decide⟩)))
                (cond (Nat.blt i.val 87)
                  (⟨56, by decide⟩)
                  (cond (Nat.blt i.val 88)
                    (⟨57, by decide⟩)
                    (⟨58, by decide⟩))))
              (cond (Nat.blt i.val 92)
                (cond (Nat.blt i.val 90)
                  (⟨202, by decide⟩)
                  (cond (Nat.blt i.val 91)
                    (⟨203, by decide⟩)
                    (⟨204, by decide⟩)))
                (cond (Nat.blt i.val 93)
                  (⟨205, by decide⟩)
                  (cond (Nat.blt i.val 94)
                    (⟨206, by decide⟩)
                    (⟨207, by decide⟩))))))))
      (cond (Nat.blt i.val 142)
        (cond (Nat.blt i.val 118)
          (cond (Nat.blt i.val 106)
            (cond (Nat.blt i.val 100)
              (cond (Nat.blt i.val 97)
                (cond (Nat.blt i.val 96)
                  (⟨208, by decide⟩)
                  (⟨209, by decide⟩))
                (cond (Nat.blt i.val 98)
                  (⟨210, by decide⟩)
                  (cond (Nat.blt i.val 99)
                    (⟨211, by decide⟩)
                    (⟨212, by decide⟩))))
              (cond (Nat.blt i.val 103)
                (cond (Nat.blt i.val 101)
                  (⟨213, by decide⟩)
                  (cond (Nat.blt i.val 102)
                    (⟨214, by decide⟩)
                    (⟨215, by decide⟩)))
                (cond (Nat.blt i.val 104)
                  (⟨216, by decide⟩)
                  (cond (Nat.blt i.val 105)
                    (⟨217, by decide⟩)
                    (⟨218, by decide⟩)))))
            (cond (Nat.blt i.val 112)
              (cond (Nat.blt i.val 109)
                (cond (Nat.blt i.val 107)
                  (⟨219, by decide⟩)
                  (cond (Nat.blt i.val 108)
                    (⟨220, by decide⟩)
                    (⟨221, by decide⟩)))
                (cond (Nat.blt i.val 110)
                  (⟨222, by decide⟩)
                  (cond (Nat.blt i.val 111)
                    (⟨223, by decide⟩)
                    (⟨224, by decide⟩))))
              (cond (Nat.blt i.val 115)
                (cond (Nat.blt i.val 113)
                  (⟨225, by decide⟩)
                  (cond (Nat.blt i.val 114)
                    (⟨226, by decide⟩)
                    (⟨227, by decide⟩)))
                (cond (Nat.blt i.val 116)
                  (⟨228, by decide⟩)
                  (cond (Nat.blt i.val 117)
                    (⟨229, by decide⟩)
                    (⟨230, by decide⟩))))))
          (cond (Nat.blt i.val 130)
            (cond (Nat.blt i.val 124)
              (cond (Nat.blt i.val 121)
                (cond (Nat.blt i.val 119)
                  (⟨231, by decide⟩)
                  (cond (Nat.blt i.val 120)
                    (⟨232, by decide⟩)
                    (⟨233, by decide⟩)))
                (cond (Nat.blt i.val 122)
                  (⟨234, by decide⟩)
                  (cond (Nat.blt i.val 123)
                    (⟨235, by decide⟩)
                    (⟨236, by decide⟩))))
              (cond (Nat.blt i.val 127)
                (cond (Nat.blt i.val 125)
                  (⟨237, by decide⟩)
                  (cond (Nat.blt i.val 126)
                    (⟨238, by decide⟩)
                    (⟨239, by decide⟩)))
                (cond (Nat.blt i.val 128)
                  (⟨240, by decide⟩)
                  (cond (Nat.blt i.val 129)
                    (⟨241, by decide⟩)
                    (⟨242, by decide⟩)))))
            (cond (Nat.blt i.val 136)
              (cond (Nat.blt i.val 133)
                (cond (Nat.blt i.val 131)
                  (⟨243, by decide⟩)
                  (cond (Nat.blt i.val 132)
                    (⟨244, by decide⟩)
                    (⟨245, by decide⟩)))
                (cond (Nat.blt i.val 134)
                  (⟨246, by decide⟩)
                  (cond (Nat.blt i.val 135)
                    (⟨247, by decide⟩)
                    (⟨248, by decide⟩))))
              (cond (Nat.blt i.val 139)
                (cond (Nat.blt i.val 137)
                  (⟨249, by decide⟩)
                  (cond (Nat.blt i.val 138)
                    (⟨250, by decide⟩)
                    (⟨251, by decide⟩)))
                (cond (Nat.blt i.val 140)
                  (⟨252, by decide⟩)
                  (cond (Nat.blt i.val 141)
                    (⟨253, by decide⟩)
                    (⟨254, by decide⟩)))))))
        (cond (Nat.blt i.val 166)
          (cond (Nat.blt i.val 154)
            (cond (Nat.blt i.val 148)
              (cond (Nat.blt i.val 145)
                (cond (Nat.blt i.val 143)
                  (⟨255, by decide⟩)
                  (cond (Nat.blt i.val 144)
                    (⟨256, by decide⟩)
                    (⟨257, by decide⟩)))
                (cond (Nat.blt i.val 146)
                  (⟨258, by decide⟩)
                  (cond (Nat.blt i.val 147)
                    (⟨259, by decide⟩)
                    (⟨59, by decide⟩))))
              (cond (Nat.blt i.val 151)
                (cond (Nat.blt i.val 149)
                  (⟨60, by decide⟩)
                  (cond (Nat.blt i.val 150)
                    (⟨260, by decide⟩)
                    (⟨61, by decide⟩)))
                (cond (Nat.blt i.val 152)
                  (⟨62, by decide⟩)
                  (cond (Nat.blt i.val 153)
                    (⟨261, by decide⟩)
                    (⟨262, by decide⟩)))))
            (cond (Nat.blt i.val 160)
              (cond (Nat.blt i.val 157)
                (cond (Nat.blt i.val 155)
                  (⟨63, by decide⟩)
                  (cond (Nat.blt i.val 156)
                    (⟨64, by decide⟩)
                    (⟨263, by decide⟩)))
                (cond (Nat.blt i.val 158)
                  (⟨264, by decide⟩)
                  (cond (Nat.blt i.val 159)
                    (⟨65, by decide⟩)
                    (⟨66, by decide⟩))))
              (cond (Nat.blt i.val 163)
                (cond (Nat.blt i.val 161)
                  (⟨265, by decide⟩)
                  (cond (Nat.blt i.val 162)
                    (⟨67, by decide⟩)
                    (⟨266, by decide⟩)))
                (cond (Nat.blt i.val 164)
                  (⟨68, by decide⟩)
                  (cond (Nat.blt i.val 165)
                    (⟨267, by decide⟩)
                    (⟨69, by decide⟩))))))
          (cond (Nat.blt i.val 178)
            (cond (Nat.blt i.val 172)
              (cond (Nat.blt i.val 169)
                (cond (Nat.blt i.val 167)
                  (⟨70, by decide⟩)
                  (cond (Nat.blt i.val 168)
                    (⟨268, by decide⟩)
                    (⟨71, by decide⟩)))
                (cond (Nat.blt i.val 170)
                  (⟨72, by decide⟩)
                  (cond (Nat.blt i.val 171)
                    (⟨269, by decide⟩)
                    (⟨73, by decide⟩))))
              (cond (Nat.blt i.val 175)
                (cond (Nat.blt i.val 173)
                  (⟨74, by decide⟩)
                  (cond (Nat.blt i.val 174)
                    (⟨270, by decide⟩)
                    (⟨75, by decide⟩)))
                (cond (Nat.blt i.val 176)
                  (⟨76, by decide⟩)
                  (cond (Nat.blt i.val 177)
                    (⟨271, by decide⟩)
                    (⟨77, by decide⟩)))))
            (cond (Nat.blt i.val 184)
              (cond (Nat.blt i.val 181)
                (cond (Nat.blt i.val 179)
                  (⟨78, by decide⟩)
                  (cond (Nat.blt i.val 180)
                    (⟨272, by decide⟩)
                    (⟨79, by decide⟩)))
                (cond (Nat.blt i.val 182)
                  (⟨80, by decide⟩)
                  (cond (Nat.blt i.val 183)
                    (⟨273, by decide⟩)
                    (⟨81, by decide⟩))))
              (cond (Nat.blt i.val 187)
                (cond (Nat.blt i.val 185)
                  (⟨82, by decide⟩)
                  (cond (Nat.blt i.val 186)
                    (⟨274, by decide⟩)
                    (⟨83, by decide⟩)))
                (cond (Nat.blt i.val 188)
                  (⟨84, by decide⟩)
                  (cond (Nat.blt i.val 189)
                    (⟨275, by decide⟩)
                    (⟨85, by decide⟩)))))))))
    (cond (Nat.blt i.val 285)
      (cond (Nat.blt i.val 237)
        (cond (Nat.blt i.val 213)
          (cond (Nat.blt i.val 201)
            (cond (Nat.blt i.val 195)
              (cond (Nat.blt i.val 192)
                (cond (Nat.blt i.val 191)
                  (⟨86, by decide⟩)
                  (⟨87, by decide⟩))
                (cond (Nat.blt i.val 193)
                  (⟨276, by decide⟩)
                  (cond (Nat.blt i.val 194)
                    (⟨88, by decide⟩)
                    (⟨89, by decide⟩))))
              (cond (Nat.blt i.val 198)
                (cond (Nat.blt i.val 196)
                  (⟨277, by decide⟩)
                  (cond (Nat.blt i.val 197)
                    (⟨90, by decide⟩)
                    (⟨91, by decide⟩)))
                (cond (Nat.blt i.val 199)
                  (⟨278, by decide⟩)
                  (cond (Nat.blt i.val 200)
                    (⟨92, by decide⟩)
                    (⟨93, by decide⟩)))))
            (cond (Nat.blt i.val 207)
              (cond (Nat.blt i.val 204)
                (cond (Nat.blt i.val 202)
                  (⟨279, by decide⟩)
                  (cond (Nat.blt i.val 203)
                    (⟨94, by decide⟩)
                    (⟨95, by decide⟩)))
                (cond (Nat.blt i.val 205)
                  (⟨280, by decide⟩)
                  (cond (Nat.blt i.val 206)
                    (⟨96, by decide⟩)
                    (⟨97, by decide⟩))))
              (cond (Nat.blt i.val 210)
                (cond (Nat.blt i.val 208)
                  (⟨281, by decide⟩)
                  (cond (Nat.blt i.val 209)
                    (⟨98, by decide⟩)
                    (⟨99, by decide⟩)))
                (cond (Nat.blt i.val 211)
                  (⟨282, by decide⟩)
                  (cond (Nat.blt i.val 212)
                    (⟨100, by decide⟩)
                    (⟨101, by decide⟩))))))
          (cond (Nat.blt i.val 225)
            (cond (Nat.blt i.val 219)
              (cond (Nat.blt i.val 216)
                (cond (Nat.blt i.val 214)
                  (⟨283, by decide⟩)
                  (cond (Nat.blt i.val 215)
                    (⟨102, by decide⟩)
                    (⟨103, by decide⟩)))
                (cond (Nat.blt i.val 217)
                  (⟨284, by decide⟩)
                  (cond (Nat.blt i.val 218)
                    (⟨104, by decide⟩)
                    (⟨105, by decide⟩))))
              (cond (Nat.blt i.val 222)
                (cond (Nat.blt i.val 220)
                  (⟨285, by decide⟩)
                  (cond (Nat.blt i.val 221)
                    (⟨106, by decide⟩)
                    (⟨107, by decide⟩)))
                (cond (Nat.blt i.val 223)
                  (⟨286, by decide⟩)
                  (cond (Nat.blt i.val 224)
                    (⟨108, by decide⟩)
                    (⟨109, by decide⟩)))))
            (cond (Nat.blt i.val 231)
              (cond (Nat.blt i.val 228)
                (cond (Nat.blt i.val 226)
                  (⟨287, by decide⟩)
                  (cond (Nat.blt i.val 227)
                    (⟨110, by decide⟩)
                    (⟨111, by decide⟩)))
                (cond (Nat.blt i.val 229)
                  (⟨288, by decide⟩)
                  (cond (Nat.blt i.val 230)
                    (⟨112, by decide⟩)
                    (⟨113, by decide⟩))))
              (cond (Nat.blt i.val 234)
                (cond (Nat.blt i.val 232)
                  (⟨289, by decide⟩)
                  (cond (Nat.blt i.val 233)
                    (⟨114, by decide⟩)
                    (⟨115, by decide⟩)))
                (cond (Nat.blt i.val 235)
                  (⟨290, by decide⟩)
                  (cond (Nat.blt i.val 236)
                    (⟨116, by decide⟩)
                    (⟨117, by decide⟩)))))))
        (cond (Nat.blt i.val 261)
          (cond (Nat.blt i.val 249)
            (cond (Nat.blt i.val 243)
              (cond (Nat.blt i.val 240)
                (cond (Nat.blt i.val 238)
                  (⟨291, by decide⟩)
                  (cond (Nat.blt i.val 239)
                    (⟨118, by decide⟩)
                    (⟨119, by decide⟩)))
                (cond (Nat.blt i.val 241)
                  (⟨292, by decide⟩)
                  (cond (Nat.blt i.val 242)
                    (⟨120, by decide⟩)
                    (⟨121, by decide⟩))))
              (cond (Nat.blt i.val 246)
                (cond (Nat.blt i.val 244)
                  (⟨293, by decide⟩)
                  (cond (Nat.blt i.val 245)
                    (⟨122, by decide⟩)
                    (⟨123, by decide⟩)))
                (cond (Nat.blt i.val 247)
                  (⟨294, by decide⟩)
                  (cond (Nat.blt i.val 248)
                    (⟨124, by decide⟩)
                    (⟨125, by decide⟩)))))
            (cond (Nat.blt i.val 255)
              (cond (Nat.blt i.val 252)
                (cond (Nat.blt i.val 250)
                  (⟨295, by decide⟩)
                  (cond (Nat.blt i.val 251)
                    (⟨126, by decide⟩)
                    (⟨127, by decide⟩)))
                (cond (Nat.blt i.val 253)
                  (⟨296, by decide⟩)
                  (cond (Nat.blt i.val 254)
                    (⟨128, by decide⟩)
                    (⟨129, by decide⟩))))
              (cond (Nat.blt i.val 258)
                (cond (Nat.blt i.val 256)
                  (⟨297, by decide⟩)
                  (cond (Nat.blt i.val 257)
                    (⟨130, by decide⟩)
                    (⟨131, by decide⟩)))
                (cond (Nat.blt i.val 259)
                  (⟨298, by decide⟩)
                  (cond (Nat.blt i.val 260)
                    (⟨132, by decide⟩)
                    (⟨133, by decide⟩))))))
          (cond (Nat.blt i.val 273)
            (cond (Nat.blt i.val 267)
              (cond (Nat.blt i.val 264)
                (cond (Nat.blt i.val 262)
                  (⟨299, by decide⟩)
                  (cond (Nat.blt i.val 263)
                    (⟨134, by decide⟩)
                    (⟨135, by decide⟩)))
                (cond (Nat.blt i.val 265)
                  (⟨300, by decide⟩)
                  (cond (Nat.blt i.val 266)
                    (⟨136, by decide⟩)
                    (⟨137, by decide⟩))))
              (cond (Nat.blt i.val 270)
                (cond (Nat.blt i.val 268)
                  (⟨301, by decide⟩)
                  (cond (Nat.blt i.val 269)
                    (⟨138, by decide⟩)
                    (⟨139, by decide⟩)))
                (cond (Nat.blt i.val 271)
                  (⟨302, by decide⟩)
                  (cond (Nat.blt i.val 272)
                    (⟨140, by decide⟩)
                    (⟨141, by decide⟩)))))
            (cond (Nat.blt i.val 279)
              (cond (Nat.blt i.val 276)
                (cond (Nat.blt i.val 274)
                  (⟨303, by decide⟩)
                  (cond (Nat.blt i.val 275)
                    (⟨304, by decide⟩)
                    (⟨305, by decide⟩)))
                (cond (Nat.blt i.val 277)
                  (⟨142, by decide⟩)
                  (cond (Nat.blt i.val 278)
                    (⟨143, by decide⟩)
                    (⟨144, by decide⟩))))
              (cond (Nat.blt i.val 282)
                (cond (Nat.blt i.val 280)
                  (⟨306, by decide⟩)
                  (cond (Nat.blt i.val 281)
                    (⟨307, by decide⟩)
                    (⟨308, by decide⟩)))
                (cond (Nat.blt i.val 283)
                  (⟨309, by decide⟩)
                  (cond (Nat.blt i.val 284)
                    (⟨310, by decide⟩)
                    (⟨311, by decide⟩))))))))
      (cond (Nat.blt i.val 332)
        (cond (Nat.blt i.val 308)
          (cond (Nat.blt i.val 296)
            (cond (Nat.blt i.val 290)
              (cond (Nat.blt i.val 287)
                (cond (Nat.blt i.val 286)
                  (⟨312, by decide⟩)
                  (⟨313, by decide⟩))
                (cond (Nat.blt i.val 288)
                  (⟨314, by decide⟩)
                  (cond (Nat.blt i.val 289)
                    (⟨315, by decide⟩)
                    (⟨316, by decide⟩))))
              (cond (Nat.blt i.val 293)
                (cond (Nat.blt i.val 291)
                  (⟨317, by decide⟩)
                  (cond (Nat.blt i.val 292)
                    (⟨318, by decide⟩)
                    (⟨319, by decide⟩)))
                (cond (Nat.blt i.val 294)
                  (⟨320, by decide⟩)
                  (cond (Nat.blt i.val 295)
                    (⟨321, by decide⟩)
                    (⟨322, by decide⟩)))))
            (cond (Nat.blt i.val 302)
              (cond (Nat.blt i.val 299)
                (cond (Nat.blt i.val 297)
                  (⟨323, by decide⟩)
                  (cond (Nat.blt i.val 298)
                    (⟨324, by decide⟩)
                    (⟨325, by decide⟩)))
                (cond (Nat.blt i.val 300)
                  (⟨326, by decide⟩)
                  (cond (Nat.blt i.val 301)
                    (⟨327, by decide⟩)
                    (⟨328, by decide⟩))))
              (cond (Nat.blt i.val 305)
                (cond (Nat.blt i.val 303)
                  (⟨329, by decide⟩)
                  (cond (Nat.blt i.val 304)
                    (⟨330, by decide⟩)
                    (⟨331, by decide⟩)))
                (cond (Nat.blt i.val 306)
                  (⟨332, by decide⟩)
                  (cond (Nat.blt i.val 307)
                    (⟨333, by decide⟩)
                    (⟨334, by decide⟩))))))
          (cond (Nat.blt i.val 320)
            (cond (Nat.blt i.val 314)
              (cond (Nat.blt i.val 311)
                (cond (Nat.blt i.val 309)
                  (⟨335, by decide⟩)
                  (cond (Nat.blt i.val 310)
                    (⟨336, by decide⟩)
                    (⟨337, by decide⟩)))
                (cond (Nat.blt i.val 312)
                  (⟨338, by decide⟩)
                  (cond (Nat.blt i.val 313)
                    (⟨339, by decide⟩)
                    (⟨340, by decide⟩))))
              (cond (Nat.blt i.val 317)
                (cond (Nat.blt i.val 315)
                  (⟨341, by decide⟩)
                  (cond (Nat.blt i.val 316)
                    (⟨342, by decide⟩)
                    (⟨343, by decide⟩)))
                (cond (Nat.blt i.val 318)
                  (⟨344, by decide⟩)
                  (cond (Nat.blt i.val 319)
                    (⟨345, by decide⟩)
                    (⟨346, by decide⟩)))))
            (cond (Nat.blt i.val 326)
              (cond (Nat.blt i.val 323)
                (cond (Nat.blt i.val 321)
                  (⟨347, by decide⟩)
                  (cond (Nat.blt i.val 322)
                    (⟨348, by decide⟩)
                    (⟨349, by decide⟩)))
                (cond (Nat.blt i.val 324)
                  (⟨350, by decide⟩)
                  (cond (Nat.blt i.val 325)
                    (⟨351, by decide⟩)
                    (⟨352, by decide⟩))))
              (cond (Nat.blt i.val 329)
                (cond (Nat.blt i.val 327)
                  (⟨353, by decide⟩)
                  (cond (Nat.blt i.val 328)
                    (⟨354, by decide⟩)
                    (⟨355, by decide⟩)))
                (cond (Nat.blt i.val 330)
                  (⟨356, by decide⟩)
                  (cond (Nat.blt i.val 331)
                    (⟨357, by decide⟩)
                    (⟨358, by decide⟩)))))))
        (cond (Nat.blt i.val 356)
          (cond (Nat.blt i.val 344)
            (cond (Nat.blt i.val 338)
              (cond (Nat.blt i.val 335)
                (cond (Nat.blt i.val 333)
                  (⟨359, by decide⟩)
                  (cond (Nat.blt i.val 334)
                    (⟨360, by decide⟩)
                    (⟨361, by decide⟩)))
                (cond (Nat.blt i.val 336)
                  (⟨362, by decide⟩)
                  (cond (Nat.blt i.val 337)
                    (⟨363, by decide⟩)
                    (⟨145, by decide⟩))))
              (cond (Nat.blt i.val 341)
                (cond (Nat.blt i.val 339)
                  (⟨146, by decide⟩)
                  (cond (Nat.blt i.val 340)
                    (⟨364, by decide⟩)
                    (⟨147, by decide⟩)))
                (cond (Nat.blt i.val 342)
                  (⟨148, by decide⟩)
                  (cond (Nat.blt i.val 343)
                    (⟨365, by decide⟩)
                    (⟨366, by decide⟩)))))
            (cond (Nat.blt i.val 350)
              (cond (Nat.blt i.val 347)
                (cond (Nat.blt i.val 345)
                  (⟨149, by decide⟩)
                  (cond (Nat.blt i.val 346)
                    (⟨150, by decide⟩)
                    (⟨367, by decide⟩)))
                (cond (Nat.blt i.val 348)
                  (⟨368, by decide⟩)
                  (cond (Nat.blt i.val 349)
                    (⟨151, by decide⟩)
                    (⟨152, by decide⟩))))
              (cond (Nat.blt i.val 353)
                (cond (Nat.blt i.val 351)
                  (⟨369, by decide⟩)
                  (cond (Nat.blt i.val 352)
                    (⟨153, by decide⟩)
                    (⟨370, by decide⟩)))
                (cond (Nat.blt i.val 354)
                  (⟨154, by decide⟩)
                  (cond (Nat.blt i.val 355)
                    (⟨371, by decide⟩)
                    (⟨155, by decide⟩))))))
          (cond (Nat.blt i.val 368)
            (cond (Nat.blt i.val 362)
              (cond (Nat.blt i.val 359)
                (cond (Nat.blt i.val 357)
                  (⟨156, by decide⟩)
                  (cond (Nat.blt i.val 358)
                    (⟨372, by decide⟩)
                    (⟨157, by decide⟩)))
                (cond (Nat.blt i.val 360)
                  (⟨158, by decide⟩)
                  (cond (Nat.blt i.val 361)
                    (⟨373, by decide⟩)
                    (⟨159, by decide⟩))))
              (cond (Nat.blt i.val 365)
                (cond (Nat.blt i.val 363)
                  (⟨160, by decide⟩)
                  (cond (Nat.blt i.val 364)
                    (⟨374, by decide⟩)
                    (⟨161, by decide⟩)))
                (cond (Nat.blt i.val 366)
                  (⟨162, by decide⟩)
                  (cond (Nat.blt i.val 367)
                    (⟨375, by decide⟩)
                    (⟨163, by decide⟩)))))
            (cond (Nat.blt i.val 374)
              (cond (Nat.blt i.val 371)
                (cond (Nat.blt i.val 369)
                  (⟨164, by decide⟩)
                  (cond (Nat.blt i.val 370)
                    (⟨376, by decide⟩)
                    (⟨165, by decide⟩)))
                (cond (Nat.blt i.val 372)
                  (⟨166, by decide⟩)
                  (cond (Nat.blt i.val 373)
                    (⟨377, by decide⟩)
                    (⟨167, by decide⟩))))
              (cond (Nat.blt i.val 377)
                (cond (Nat.blt i.val 375)
                  (⟨168, by decide⟩)
                  (cond (Nat.blt i.val 376)
                    (⟨378, by decide⟩)
                    (⟨169, by decide⟩)))
                (cond (Nat.blt i.val 378)
                  (⟨170, by decide⟩)
                  (cond (Nat.blt i.val 379)
                    (⟨379, by decide⟩)
                    (⟨171, by decide⟩)))))))))

private theorem tagFn_unique :
    ∀ i : Fin 380, ∀ j : Fin 380, j.val < i.val →
      tagFn i ≠ 0 → tagFn j ≠ tagFn i := by
  have hinj : Function.Injective (fun k : Fin 380 => if tagFn k = 0 then k.val else 1000 + tagFn k) :=
    injective_of_sorted_nat _ tagOrdFn tagRankFn (by decide) (by decide)
  intro i j hlt hnz heq
  have hnz_j : tagFn j ≠ 0 := by rw [heq]; exact hnz
  have h1 : (if tagFn j = 0 then j.val else 1000 + tagFn j) =
      (if tagFn i = 0 then i.val else 1000 + tagFn i) := by
    rw [if_neg hnz_j, if_neg hnz, heq]
  have := congrArg Fin.val (hinj h1)
  omega

private theorem probe_of_sq (i : Fin 380) (pos : Fin 2535) (st : Test)
    (k : Fin (RO.v2 v2EquivF_comp st).count) (j : Fin (width st))
    (hr : route v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535) = some (pos, ⟨st, k, j⟩)) :
    probe v2EquivF_comp tr pos st k j = some (transDig i) := by
  refine probe_of_issue_unique v2EquivF_comp tr pos st k j (transFn i).1 ⟨i.val, by omega⟩ (transDig i) ?_
  refine ⟨tr_entry_trans i, ?_, ?_⟩
  · rw [tr_beforeRead_trans i]
    refine lookup_eq_none_of_forall_ne _ _ ?_
    intro p hp
    rw [mkRevTrace, List.mem_ofFn] at hp
    obtain ⟨m, rfl⟩ := hp
    intro heq
    have := congrArg Fin.val (transKeyInj heq)
    dsimp at this; omega
  · refine assignment_of_route v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535) (pos, ⟨st, k, j⟩) hr ?_
    intro m hmi heq
    have hmv : m.val < i.val := hmi
    have hmlt : m.val < 380 := by have := i.isLt; omega
    have htag_i : tagFn i = resTag (some (pos, ⟨st, k, j⟩)) := by
      rw [← route_tag_eq i, hr]
    have htag_m : tagFn ⟨m.val, hmlt⟩ = resTag (some (pos, ⟨st, k, j⟩)) := by
      have hm := route_tag_eq ⟨m.val, hmlt⟩
      dsimp only at hm
      rw [← hm, heq]
    have hnz : tagFn i ≠ 0 := by
      rw [htag_i]; dsimp only [resTag]; omega
    exact tagFn_unique i ⟨m.val, hmlt⟩ hmv hnz (htag_m.trans htag_i.symm)

theorem tr_probe_2 :
    probe v2EquivF_comp tr (⟨0, by decide⟩ : Fin 2535) .copy ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨2, by decide⟩) :=
  probe_of_sq ⟨2, by decide⟩ ⟨0, by decide⟩ .copy ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_2
theorem tr_probe_5 :
    probe v2EquivF_comp tr (⟨0, by decide⟩ : Fin 2535) .copy ⟨1, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨5, by decide⟩) :=
  probe_of_sq ⟨5, by decide⟩ ⟨0, by decide⟩ .copy ⟨1, by decide⟩ ⟨0, by decide⟩ route_sq_5
theorem tr_probe_8 :
    probe v2EquivF_comp tr (⟨0, by decide⟩ : Fin 2535) .copy ⟨2, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨8, by decide⟩) :=
  probe_of_sq ⟨8, by decide⟩ ⟨0, by decide⟩ .copy ⟨2, by decide⟩ ⟨0, by decide⟩ route_sq_8
theorem tr_probe_11 :
    probe v2EquivF_comp tr (⟨0, by decide⟩ : Fin 2535) .copy ⟨3, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨11, by decide⟩) :=
  probe_of_sq ⟨11, by decide⟩ ⟨0, by decide⟩ .copy ⟨3, by decide⟩ ⟨0, by decide⟩ route_sq_11
theorem tr_probe_14 :
    probe v2EquivF_comp tr (⟨13, by decide⟩ : Fin 2535) .theta ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨14, by decide⟩) :=
  probe_of_sq ⟨14, by decide⟩ ⟨13, by decide⟩ .theta ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_14
theorem tr_probe_17 :
    probe v2EquivF_comp tr (⟨16, by decide⟩ : Fin 2535) .equality ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨17, by decide⟩) :=
  probe_of_sq ⟨17, by decide⟩ ⟨16, by decide⟩ .equality ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_17
theorem tr_probe_20 :
    probe v2EquivF_comp tr (⟨16, by decide⟩ : Fin 2535) .equality ⟨1, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨20, by decide⟩) :=
  probe_of_sq ⟨20, by decide⟩ ⟨16, by decide⟩ .equality ⟨1, by decide⟩ ⟨0, by decide⟩ route_sq_20
theorem tr_probe_23 :
    probe v2EquivF_comp tr (⟨16, by decide⟩ : Fin 2535) .equality ⟨2, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨23, by decide⟩) :=
  probe_of_sq ⟨23, by decide⟩ ⟨16, by decide⟩ .equality ⟨2, by decide⟩ ⟨0, by decide⟩ route_sq_23
theorem tr_probe_26 :
    probe v2EquivF_comp tr (⟨16, by decide⟩ : Fin 2535) .equality ⟨3, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨26, by decide⟩) :=
  probe_of_sq ⟨26, by decide⟩ ⟨16, by decide⟩ .equality ⟨3, by decide⟩ ⟨0, by decide⟩ route_sq_26
theorem tr_probe_29 :
    probe v2EquivF_comp tr (⟨16, by decide⟩ : Fin 2535) .equality ⟨4, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨29, by decide⟩) :=
  probe_of_sq ⟨29, by decide⟩ ⟨16, by decide⟩ .equality ⟨4, by decide⟩ ⟨0, by decide⟩ route_sq_29
theorem tr_probe_32 :
    probe v2EquivF_comp tr (⟨16, by decide⟩ : Fin 2535) .equality ⟨5, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨32, by decide⟩) :=
  probe_of_sq ⟨32, by decide⟩ ⟨16, by decide⟩ .equality ⟨5, by decide⟩ ⟨0, by decide⟩ route_sq_32
theorem tr_probe_35 :
    probe v2EquivF_comp tr (⟨16, by decide⟩ : Fin 2535) .equality ⟨6, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨35, by decide⟩) :=
  probe_of_sq ⟨35, by decide⟩ ⟨16, by decide⟩ .equality ⟨6, by decide⟩ ⟨0, by decide⟩ route_sq_35
theorem tr_probe_38 :
    probe v2EquivF_comp tr (⟨16, by decide⟩ : Fin 2535) .equality ⟨7, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨38, by decide⟩) :=
  probe_of_sq ⟨38, by decide⟩ ⟨16, by decide⟩ .equality ⟨7, by decide⟩ ⟨0, by decide⟩ route_sq_38
theorem tr_probe_41 :
    probe v2EquivF_comp tr (⟨16, by decide⟩ : Fin 2535) .equality ⟨8, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨41, by decide⟩) :=
  probe_of_sq ⟨41, by decide⟩ ⟨16, by decide⟩ .equality ⟨8, by decide⟩ ⟨0, by decide⟩ route_sq_41
theorem tr_probe_44 :
    probe v2EquivF_comp tr (⟨16, by decide⟩ : Fin 2535) .equality ⟨9, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨44, by decide⟩) :=
  probe_of_sq ⟨44, by decide⟩ ⟨16, by decide⟩ .equality ⟨9, by decide⟩ ⟨0, by decide⟩ route_sq_44
theorem tr_probe_47 :
    probe v2EquivF_comp tr (⟨46, by decide⟩ : Fin 2535) .mu ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨47, by decide⟩) :=
  probe_of_sq ⟨47, by decide⟩ ⟨46, by decide⟩ .mu ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_47
theorem tr_probe_50 :
    probe v2EquivF_comp tr (⟨49, by decide⟩ : Fin 2535) .eta ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨50, by decide⟩) :=
  probe_of_sq ⟨50, by decide⟩ ⟨49, by decide⟩ .eta ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_50
theorem tr_probe_53 :
    probe v2EquivF_comp tr (⟨52, by decide⟩ : Fin 2535) .masked ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨53, by decide⟩) :=
  probe_of_sq ⟨53, by decide⟩ ⟨52, by decide⟩ .masked ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_53
theorem tr_probe_56 :
    probe v2EquivF_comp tr (⟨55, by decide⟩ : Fin 2535) .masked ⟨1, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨56, by decide⟩) :=
  probe_of_sq ⟨56, by decide⟩ ⟨55, by decide⟩ .masked ⟨1, by decide⟩ ⟨0, by decide⟩ route_sq_56
theorem tr_probe_59 :
    probe v2EquivF_comp tr (⟨58, by decide⟩ : Fin 2535) .masked ⟨2, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨59, by decide⟩) :=
  probe_of_sq ⟨59, by decide⟩ ⟨58, by decide⟩ .masked ⟨2, by decide⟩ ⟨0, by decide⟩ route_sq_59
theorem tr_probe_62 :
    probe v2EquivF_comp tr (⟨61, by decide⟩ : Fin 2535) .masked ⟨3, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨62, by decide⟩) :=
  probe_of_sq ⟨62, by decide⟩ ⟨61, by decide⟩ .masked ⟨3, by decide⟩ ⟨0, by decide⟩ route_sq_62
theorem tr_probe_65 :
    probe v2EquivF_comp tr (⟨64, by decide⟩ : Fin 2535) .masked ⟨4, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨65, by decide⟩) :=
  probe_of_sq ⟨65, by decide⟩ ⟨64, by decide⟩ .masked ⟨4, by decide⟩ ⟨0, by decide⟩ route_sq_65
theorem tr_probe_68 :
    probe v2EquivF_comp tr (⟨67, by decide⟩ : Fin 2535) .masked ⟨5, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨68, by decide⟩) :=
  probe_of_sq ⟨68, by decide⟩ ⟨67, by decide⟩ .masked ⟨5, by decide⟩ ⟨0, by decide⟩ route_sq_68
theorem tr_probe_71 :
    probe v2EquivF_comp tr (⟨70, by decide⟩ : Fin 2535) .masked ⟨6, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨71, by decide⟩) :=
  probe_of_sq ⟨71, by decide⟩ ⟨70, by decide⟩ .masked ⟨6, by decide⟩ ⟨0, by decide⟩ route_sq_71
theorem tr_probe_74 :
    probe v2EquivF_comp tr (⟨73, by decide⟩ : Fin 2535) .masked ⟨7, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨74, by decide⟩) :=
  probe_of_sq ⟨74, by decide⟩ ⟨73, by decide⟩ .masked ⟨7, by decide⟩ ⟨0, by decide⟩ route_sq_74
theorem tr_probe_77 :
    probe v2EquivF_comp tr (⟨76, by decide⟩ : Fin 2535) .masked ⟨8, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨77, by decide⟩) :=
  probe_of_sq ⟨77, by decide⟩ ⟨76, by decide⟩ .masked ⟨8, by decide⟩ ⟨0, by decide⟩ route_sq_77
theorem tr_probe_80 :
    probe v2EquivF_comp tr (⟨79, by decide⟩ : Fin 2535) .masked ⟨9, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨80, by decide⟩) :=
  probe_of_sq ⟨80, by decide⟩ ⟨79, by decide⟩ .masked ⟨9, by decide⟩ ⟨0, by decide⟩ route_sq_80
theorem tr_probe_83 :
    probe v2EquivF_comp tr (⟨82, by decide⟩ : Fin 2535) .ood ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨83, by decide⟩) :=
  probe_of_sq ⟨83, by decide⟩ ⟨82, by decide⟩ .ood ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_83
theorem tr_probe_84 :
    probe v2EquivF_comp tr (⟨82, by decide⟩ : Fin 2535) .ood ⟨1, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨84, by decide⟩) :=
  probe_of_sq ⟨84, by decide⟩ ⟨82, by decide⟩ .ood ⟨1, by decide⟩ ⟨0, by decide⟩ route_sq_84
theorem tr_probe_85 :
    probe v2EquivF_comp tr (⟨82, by decide⟩ : Fin 2535) .ood ⟨2, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨85, by decide⟩) :=
  probe_of_sq ⟨85, by decide⟩ ⟨82, by decide⟩ .ood ⟨2, by decide⟩ ⟨0, by decide⟩ route_sq_85
theorem tr_probe_89 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨89, by decide⟩) :=
  probe_of_sq ⟨89, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_89
theorem tr_probe_90 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨1, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨90, by decide⟩) :=
  probe_of_sq ⟨90, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨1, by decide⟩ ⟨0, by decide⟩ route_sq_90
theorem tr_probe_91 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨2, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨91, by decide⟩) :=
  probe_of_sq ⟨91, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨2, by decide⟩ ⟨0, by decide⟩ route_sq_91
theorem tr_probe_92 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨3, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨92, by decide⟩) :=
  probe_of_sq ⟨92, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨3, by decide⟩ ⟨0, by decide⟩ route_sq_92
theorem tr_probe_93 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨4, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨93, by decide⟩) :=
  probe_of_sq ⟨93, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨4, by decide⟩ ⟨0, by decide⟩ route_sq_93
theorem tr_probe_94 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨5, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨94, by decide⟩) :=
  probe_of_sq ⟨94, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨5, by decide⟩ ⟨0, by decide⟩ route_sq_94
theorem tr_probe_95 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨6, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨95, by decide⟩) :=
  probe_of_sq ⟨95, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨6, by decide⟩ ⟨0, by decide⟩ route_sq_95
theorem tr_probe_96 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨7, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨96, by decide⟩) :=
  probe_of_sq ⟨96, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨7, by decide⟩ ⟨0, by decide⟩ route_sq_96
theorem tr_probe_97 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨8, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨97, by decide⟩) :=
  probe_of_sq ⟨97, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨8, by decide⟩ ⟨0, by decide⟩ route_sq_97
theorem tr_probe_98 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨9, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨98, by decide⟩) :=
  probe_of_sq ⟨98, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨9, by decide⟩ ⟨0, by decide⟩ route_sq_98
theorem tr_probe_99 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨10, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨99, by decide⟩) :=
  probe_of_sq ⟨99, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨10, by decide⟩ ⟨0, by decide⟩ route_sq_99
theorem tr_probe_100 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨11, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨100, by decide⟩) :=
  probe_of_sq ⟨100, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨11, by decide⟩ ⟨0, by decide⟩ route_sq_100
theorem tr_probe_101 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨12, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨101, by decide⟩) :=
  probe_of_sq ⟨101, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨12, by decide⟩ ⟨0, by decide⟩ route_sq_101
theorem tr_probe_102 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨13, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨102, by decide⟩) :=
  probe_of_sq ⟨102, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨13, by decide⟩ ⟨0, by decide⟩ route_sq_102
theorem tr_probe_103 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨14, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨103, by decide⟩) :=
  probe_of_sq ⟨103, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨14, by decide⟩ ⟨0, by decide⟩ route_sq_103
theorem tr_probe_104 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨15, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨104, by decide⟩) :=
  probe_of_sq ⟨104, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨15, by decide⟩ ⟨0, by decide⟩ route_sq_104
theorem tr_probe_105 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨16, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨105, by decide⟩) :=
  probe_of_sq ⟨105, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨16, by decide⟩ ⟨0, by decide⟩ route_sq_105
theorem tr_probe_106 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨17, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨106, by decide⟩) :=
  probe_of_sq ⟨106, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨17, by decide⟩ ⟨0, by decide⟩ route_sq_106
theorem tr_probe_107 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨18, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨107, by decide⟩) :=
  probe_of_sq ⟨107, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨18, by decide⟩ ⟨0, by decide⟩ route_sq_107
theorem tr_probe_108 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨19, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨108, by decide⟩) :=
  probe_of_sq ⟨108, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨19, by decide⟩ ⟨0, by decide⟩ route_sq_108
theorem tr_probe_109 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨20, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨109, by decide⟩) :=
  probe_of_sq ⟨109, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨20, by decide⟩ ⟨0, by decide⟩ route_sq_109
theorem tr_probe_110 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨21, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨110, by decide⟩) :=
  probe_of_sq ⟨110, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨21, by decide⟩ ⟨0, by decide⟩ route_sq_110
theorem tr_probe_111 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨22, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨111, by decide⟩) :=
  probe_of_sq ⟨111, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨22, by decide⟩ ⟨0, by decide⟩ route_sq_111
theorem tr_probe_112 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨23, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨112, by decide⟩) :=
  probe_of_sq ⟨112, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨23, by decide⟩ ⟨0, by decide⟩ route_sq_112
theorem tr_probe_113 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨24, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨113, by decide⟩) :=
  probe_of_sq ⟨113, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨24, by decide⟩ ⟨0, by decide⟩ route_sq_113
theorem tr_probe_114 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨25, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨114, by decide⟩) :=
  probe_of_sq ⟨114, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨25, by decide⟩ ⟨0, by decide⟩ route_sq_114
theorem tr_probe_115 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨26, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨115, by decide⟩) :=
  probe_of_sq ⟨115, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨26, by decide⟩ ⟨0, by decide⟩ route_sq_115
theorem tr_probe_116 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨27, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨116, by decide⟩) :=
  probe_of_sq ⟨116, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨27, by decide⟩ ⟨0, by decide⟩ route_sq_116
theorem tr_probe_117 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨28, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨117, by decide⟩) :=
  probe_of_sq ⟨117, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨28, by decide⟩ ⟨0, by decide⟩ route_sq_117
theorem tr_probe_118 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨29, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨118, by decide⟩) :=
  probe_of_sq ⟨118, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨29, by decide⟩ ⟨0, by decide⟩ route_sq_118
theorem tr_probe_119 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨30, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨119, by decide⟩) :=
  probe_of_sq ⟨119, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨30, by decide⟩ ⟨0, by decide⟩ route_sq_119
theorem tr_probe_120 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨31, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨120, by decide⟩) :=
  probe_of_sq ⟨120, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨31, by decide⟩ ⟨0, by decide⟩ route_sq_120
theorem tr_probe_121 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨32, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨121, by decide⟩) :=
  probe_of_sq ⟨121, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨32, by decide⟩ ⟨0, by decide⟩ route_sq_121
theorem tr_probe_122 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨33, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨122, by decide⟩) :=
  probe_of_sq ⟨122, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨33, by decide⟩ ⟨0, by decide⟩ route_sq_122
theorem tr_probe_123 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨34, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨123, by decide⟩) :=
  probe_of_sq ⟨123, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨34, by decide⟩ ⟨0, by decide⟩ route_sq_123
theorem tr_probe_124 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨35, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨124, by decide⟩) :=
  probe_of_sq ⟨124, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨35, by decide⟩ ⟨0, by decide⟩ route_sq_124
theorem tr_probe_125 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨36, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨125, by decide⟩) :=
  probe_of_sq ⟨125, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨36, by decide⟩ ⟨0, by decide⟩ route_sq_125
theorem tr_probe_126 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨37, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨126, by decide⟩) :=
  probe_of_sq ⟨126, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨37, by decide⟩ ⟨0, by decide⟩ route_sq_126
theorem tr_probe_127 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨38, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨127, by decide⟩) :=
  probe_of_sq ⟨127, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨38, by decide⟩ ⟨0, by decide⟩ route_sq_127
theorem tr_probe_128 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨39, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨128, by decide⟩) :=
  probe_of_sq ⟨128, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨39, by decide⟩ ⟨0, by decide⟩ route_sq_128
theorem tr_probe_129 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨40, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨129, by decide⟩) :=
  probe_of_sq ⟨129, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨40, by decide⟩ ⟨0, by decide⟩ route_sq_129
theorem tr_probe_130 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨41, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨130, by decide⟩) :=
  probe_of_sq ⟨130, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨41, by decide⟩ ⟨0, by decide⟩ route_sq_130
theorem tr_probe_131 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨42, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨131, by decide⟩) :=
  probe_of_sq ⟨131, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨42, by decide⟩ ⟨0, by decide⟩ route_sq_131
theorem tr_probe_132 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨43, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨132, by decide⟩) :=
  probe_of_sq ⟨132, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨43, by decide⟩ ⟨0, by decide⟩ route_sq_132
theorem tr_probe_133 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨44, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨133, by decide⟩) :=
  probe_of_sq ⟨133, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨44, by decide⟩ ⟨0, by decide⟩ route_sq_133
theorem tr_probe_134 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨45, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨134, by decide⟩) :=
  probe_of_sq ⟨134, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨45, by decide⟩ ⟨0, by decide⟩ route_sq_134
theorem tr_probe_135 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨46, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨135, by decide⟩) :=
  probe_of_sq ⟨135, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨46, by decide⟩ ⟨0, by decide⟩ route_sq_135
theorem tr_probe_136 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨47, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨136, by decide⟩) :=
  probe_of_sq ⟨136, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨47, by decide⟩ ⟨0, by decide⟩ route_sq_136
theorem tr_probe_137 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨48, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨137, by decide⟩) :=
  probe_of_sq ⟨137, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨48, by decide⟩ ⟨0, by decide⟩ route_sq_137
theorem tr_probe_138 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨49, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨138, by decide⟩) :=
  probe_of_sq ⟨138, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨49, by decide⟩ ⟨0, by decide⟩ route_sq_138
theorem tr_probe_139 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨50, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨139, by decide⟩) :=
  probe_of_sq ⟨139, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨50, by decide⟩ ⟨0, by decide⟩ route_sq_139
theorem tr_probe_140 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨51, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨140, by decide⟩) :=
  probe_of_sq ⟨140, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨51, by decide⟩ ⟨0, by decide⟩ route_sq_140
theorem tr_probe_141 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨52, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨141, by decide⟩) :=
  probe_of_sq ⟨141, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨52, by decide⟩ ⟨0, by decide⟩ route_sq_141
theorem tr_probe_142 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨53, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨142, by decide⟩) :=
  probe_of_sq ⟨142, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨53, by decide⟩ ⟨0, by decide⟩ route_sq_142
theorem tr_probe_143 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨54, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨143, by decide⟩) :=
  probe_of_sq ⟨143, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨54, by decide⟩ ⟨0, by decide⟩ route_sq_143
theorem tr_probe_144 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨55, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨144, by decide⟩) :=
  probe_of_sq ⟨144, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨55, by decide⟩ ⟨0, by decide⟩ route_sq_144
theorem tr_probe_145 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨56, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨145, by decide⟩) :=
  probe_of_sq ⟨145, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨56, by decide⟩ ⟨0, by decide⟩ route_sq_145
theorem tr_probe_146 :
    probe v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) .affineBatch ⟨57, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨146, by decide⟩) :=
  probe_of_sq ⟨146, by decide⟩ ⟨88, by decide⟩ .affineBatch ⟨57, by decide⟩ ⟨0, by decide⟩ route_sq_146
theorem tr_probe_149 :
    probe v2EquivF_comp tr (⟨148, by decide⟩ : Fin 2535) .kappa ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨149, by decide⟩) :=
  probe_of_sq ⟨149, by decide⟩ ⟨148, by decide⟩ .kappa ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_149
theorem tr_probe_152 :
    probe v2EquivF_comp tr (⟨151, by decide⟩ : Fin 2535) .fold₀ ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨152, by decide⟩) :=
  probe_of_sq ⟨152, by decide⟩ ⟨151, by decide⟩ .fold₀ ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_152
theorem tr_probe_153 :
    probe v2EquivF_comp tr (⟨151, by decide⟩ : Fin 2535) .fold₀ ⟨1, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨153, by decide⟩) :=
  probe_of_sq ⟨153, by decide⟩ ⟨151, by decide⟩ .fold₀ ⟨1, by decide⟩ ⟨0, by decide⟩ route_sq_153
theorem tr_probe_156 :
    probe v2EquivF_comp tr (⟨155, by decide⟩ : Fin 2535) .fold₁ ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨156, by decide⟩) :=
  probe_of_sq ⟨156, by decide⟩ ⟨155, by decide⟩ .fold₁ ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_156
theorem tr_probe_157 :
    probe v2EquivF_comp tr (⟨155, by decide⟩ : Fin 2535) .fold₁ ⟨1, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨157, by decide⟩) :=
  probe_of_sq ⟨157, by decide⟩ ⟨155, by decide⟩ .fold₁ ⟨1, by decide⟩ ⟨0, by decide⟩ route_sq_157
theorem tr_probe_160 :
    probe v2EquivF_comp tr (⟨159, by decide⟩ : Fin 2535) .queries ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨160, by decide⟩) :=
  probe_of_sq ⟨160, by decide⟩ ⟨159, by decide⟩ .queries ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_160
theorem tr_probe_162 :
    probe v2EquivF_comp tr (⟨159, by decide⟩ : Fin 2535) .queries ⟨0, by decide⟩ ⟨1, by decide⟩ =
      some (transDig ⟨162, by decide⟩) :=
  probe_of_sq ⟨162, by decide⟩ ⟨159, by decide⟩ .queries ⟨0, by decide⟩ ⟨1, by decide⟩ route_sq_162
theorem tr_probe_164 :
    probe v2EquivF_comp tr (⟨159, by decide⟩ : Fin 2535) .queries ⟨0, by decide⟩ ⟨2, by decide⟩ =
      some (transDig ⟨164, by decide⟩) :=
  probe_of_sq ⟨164, by decide⟩ ⟨159, by decide⟩ .queries ⟨0, by decide⟩ ⟨2, by decide⟩ route_sq_164
theorem tr_probe_167 :
    probe v2EquivF_comp tr (⟨166, by decide⟩ : Fin 2535) .residual ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨167, by decide⟩) :=
  probe_of_sq ⟨167, by decide⟩ ⟨166, by decide⟩ .residual ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_167
theorem tr_probe_170 :
    probe v2EquivF_comp tr (⟨169, by decide⟩ : Fin 2535) .finalBatch ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨170, by decide⟩) :=
  probe_of_sq ⟨170, by decide⟩ ⟨169, by decide⟩ .finalBatch ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_170
theorem tr_probe_173 :
    probe v2EquivF_comp tr (⟨172, by decide⟩ : Fin 2535) .finalRounds ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨173, by decide⟩) :=
  probe_of_sq ⟨173, by decide⟩ ⟨172, by decide⟩ .finalRounds ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_173
theorem tr_probe_176 :
    probe v2EquivF_comp tr (⟨175, by decide⟩ : Fin 2535) .finalRounds ⟨1, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨176, by decide⟩) :=
  probe_of_sq ⟨176, by decide⟩ ⟨175, by decide⟩ .finalRounds ⟨1, by decide⟩ ⟨0, by decide⟩ route_sq_176
theorem tr_probe_179 :
    probe v2EquivF_comp tr (⟨178, by decide⟩ : Fin 2535) .finalRounds ⟨2, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨179, by decide⟩) :=
  probe_of_sq ⟨179, by decide⟩ ⟨178, by decide⟩ .finalRounds ⟨2, by decide⟩ ⟨0, by decide⟩ route_sq_179
theorem tr_probe_182 :
    probe v2EquivF_comp tr (⟨181, by decide⟩ : Fin 2535) .finalRounds ⟨3, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨182, by decide⟩) :=
  probe_of_sq ⟨182, by decide⟩ ⟨181, by decide⟩ .finalRounds ⟨3, by decide⟩ ⟨0, by decide⟩ route_sq_182
theorem tr_probe_185 :
    probe v2EquivF_comp tr (⟨184, by decide⟩ : Fin 2535) .finalRounds ⟨4, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨185, by decide⟩) :=
  probe_of_sq ⟨185, by decide⟩ ⟨184, by decide⟩ .finalRounds ⟨4, by decide⟩ ⟨0, by decide⟩ route_sq_185
theorem tr_probe_188 :
    probe v2EquivF_comp tr (⟨187, by decide⟩ : Fin 2535) .finalRounds ⟨5, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨188, by decide⟩) :=
  probe_of_sq ⟨188, by decide⟩ ⟨187, by decide⟩ .finalRounds ⟨5, by decide⟩ ⟨0, by decide⟩ route_sq_188
theorem tr_probe_192 :
    probe v2EquivF_comp tr (⟨190, by decide⟩ : Fin 2535) .copy ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨192, by decide⟩) :=
  probe_of_sq ⟨192, by decide⟩ ⟨190, by decide⟩ .copy ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_192
theorem tr_probe_195 :
    probe v2EquivF_comp tr (⟨190, by decide⟩ : Fin 2535) .copy ⟨1, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨195, by decide⟩) :=
  probe_of_sq ⟨195, by decide⟩ ⟨190, by decide⟩ .copy ⟨1, by decide⟩ ⟨0, by decide⟩ route_sq_195
theorem tr_probe_198 :
    probe v2EquivF_comp tr (⟨190, by decide⟩ : Fin 2535) .copy ⟨2, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨198, by decide⟩) :=
  probe_of_sq ⟨198, by decide⟩ ⟨190, by decide⟩ .copy ⟨2, by decide⟩ ⟨0, by decide⟩ route_sq_198
theorem tr_probe_201 :
    probe v2EquivF_comp tr (⟨190, by decide⟩ : Fin 2535) .copy ⟨3, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨201, by decide⟩) :=
  probe_of_sq ⟨201, by decide⟩ ⟨190, by decide⟩ .copy ⟨3, by decide⟩ ⟨0, by decide⟩ route_sq_201
theorem tr_probe_204 :
    probe v2EquivF_comp tr (⟨203, by decide⟩ : Fin 2535) .theta ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨204, by decide⟩) :=
  probe_of_sq ⟨204, by decide⟩ ⟨203, by decide⟩ .theta ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_204
theorem tr_probe_207 :
    probe v2EquivF_comp tr (⟨206, by decide⟩ : Fin 2535) .equality ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨207, by decide⟩) :=
  probe_of_sq ⟨207, by decide⟩ ⟨206, by decide⟩ .equality ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_207
theorem tr_probe_210 :
    probe v2EquivF_comp tr (⟨206, by decide⟩ : Fin 2535) .equality ⟨1, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨210, by decide⟩) :=
  probe_of_sq ⟨210, by decide⟩ ⟨206, by decide⟩ .equality ⟨1, by decide⟩ ⟨0, by decide⟩ route_sq_210
theorem tr_probe_213 :
    probe v2EquivF_comp tr (⟨206, by decide⟩ : Fin 2535) .equality ⟨2, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨213, by decide⟩) :=
  probe_of_sq ⟨213, by decide⟩ ⟨206, by decide⟩ .equality ⟨2, by decide⟩ ⟨0, by decide⟩ route_sq_213
theorem tr_probe_216 :
    probe v2EquivF_comp tr (⟨206, by decide⟩ : Fin 2535) .equality ⟨3, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨216, by decide⟩) :=
  probe_of_sq ⟨216, by decide⟩ ⟨206, by decide⟩ .equality ⟨3, by decide⟩ ⟨0, by decide⟩ route_sq_216
theorem tr_probe_219 :
    probe v2EquivF_comp tr (⟨206, by decide⟩ : Fin 2535) .equality ⟨4, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨219, by decide⟩) :=
  probe_of_sq ⟨219, by decide⟩ ⟨206, by decide⟩ .equality ⟨4, by decide⟩ ⟨0, by decide⟩ route_sq_219
theorem tr_probe_222 :
    probe v2EquivF_comp tr (⟨206, by decide⟩ : Fin 2535) .equality ⟨5, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨222, by decide⟩) :=
  probe_of_sq ⟨222, by decide⟩ ⟨206, by decide⟩ .equality ⟨5, by decide⟩ ⟨0, by decide⟩ route_sq_222
theorem tr_probe_225 :
    probe v2EquivF_comp tr (⟨206, by decide⟩ : Fin 2535) .equality ⟨6, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨225, by decide⟩) :=
  probe_of_sq ⟨225, by decide⟩ ⟨206, by decide⟩ .equality ⟨6, by decide⟩ ⟨0, by decide⟩ route_sq_225
theorem tr_probe_228 :
    probe v2EquivF_comp tr (⟨206, by decide⟩ : Fin 2535) .equality ⟨7, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨228, by decide⟩) :=
  probe_of_sq ⟨228, by decide⟩ ⟨206, by decide⟩ .equality ⟨7, by decide⟩ ⟨0, by decide⟩ route_sq_228
theorem tr_probe_231 :
    probe v2EquivF_comp tr (⟨206, by decide⟩ : Fin 2535) .equality ⟨8, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨231, by decide⟩) :=
  probe_of_sq ⟨231, by decide⟩ ⟨206, by decide⟩ .equality ⟨8, by decide⟩ ⟨0, by decide⟩ route_sq_231
theorem tr_probe_234 :
    probe v2EquivF_comp tr (⟨206, by decide⟩ : Fin 2535) .equality ⟨9, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨234, by decide⟩) :=
  probe_of_sq ⟨234, by decide⟩ ⟨206, by decide⟩ .equality ⟨9, by decide⟩ ⟨0, by decide⟩ route_sq_234
theorem tr_probe_237 :
    probe v2EquivF_comp tr (⟨236, by decide⟩ : Fin 2535) .mu ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨237, by decide⟩) :=
  probe_of_sq ⟨237, by decide⟩ ⟨236, by decide⟩ .mu ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_237
theorem tr_probe_240 :
    probe v2EquivF_comp tr (⟨239, by decide⟩ : Fin 2535) .eta ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨240, by decide⟩) :=
  probe_of_sq ⟨240, by decide⟩ ⟨239, by decide⟩ .eta ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_240
theorem tr_probe_243 :
    probe v2EquivF_comp tr (⟨242, by decide⟩ : Fin 2535) .masked ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨243, by decide⟩) :=
  probe_of_sq ⟨243, by decide⟩ ⟨242, by decide⟩ .masked ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_243
theorem tr_probe_246 :
    probe v2EquivF_comp tr (⟨245, by decide⟩ : Fin 2535) .masked ⟨1, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨246, by decide⟩) :=
  probe_of_sq ⟨246, by decide⟩ ⟨245, by decide⟩ .masked ⟨1, by decide⟩ ⟨0, by decide⟩ route_sq_246
theorem tr_probe_249 :
    probe v2EquivF_comp tr (⟨248, by decide⟩ : Fin 2535) .masked ⟨2, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨249, by decide⟩) :=
  probe_of_sq ⟨249, by decide⟩ ⟨248, by decide⟩ .masked ⟨2, by decide⟩ ⟨0, by decide⟩ route_sq_249
theorem tr_probe_252 :
    probe v2EquivF_comp tr (⟨251, by decide⟩ : Fin 2535) .masked ⟨3, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨252, by decide⟩) :=
  probe_of_sq ⟨252, by decide⟩ ⟨251, by decide⟩ .masked ⟨3, by decide⟩ ⟨0, by decide⟩ route_sq_252
theorem tr_probe_255 :
    probe v2EquivF_comp tr (⟨254, by decide⟩ : Fin 2535) .masked ⟨4, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨255, by decide⟩) :=
  probe_of_sq ⟨255, by decide⟩ ⟨254, by decide⟩ .masked ⟨4, by decide⟩ ⟨0, by decide⟩ route_sq_255
theorem tr_probe_258 :
    probe v2EquivF_comp tr (⟨257, by decide⟩ : Fin 2535) .masked ⟨5, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨258, by decide⟩) :=
  probe_of_sq ⟨258, by decide⟩ ⟨257, by decide⟩ .masked ⟨5, by decide⟩ ⟨0, by decide⟩ route_sq_258
theorem tr_probe_261 :
    probe v2EquivF_comp tr (⟨260, by decide⟩ : Fin 2535) .masked ⟨6, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨261, by decide⟩) :=
  probe_of_sq ⟨261, by decide⟩ ⟨260, by decide⟩ .masked ⟨6, by decide⟩ ⟨0, by decide⟩ route_sq_261
theorem tr_probe_264 :
    probe v2EquivF_comp tr (⟨263, by decide⟩ : Fin 2535) .masked ⟨7, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨264, by decide⟩) :=
  probe_of_sq ⟨264, by decide⟩ ⟨263, by decide⟩ .masked ⟨7, by decide⟩ ⟨0, by decide⟩ route_sq_264
theorem tr_probe_267 :
    probe v2EquivF_comp tr (⟨266, by decide⟩ : Fin 2535) .masked ⟨8, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨267, by decide⟩) :=
  probe_of_sq ⟨267, by decide⟩ ⟨266, by decide⟩ .masked ⟨8, by decide⟩ ⟨0, by decide⟩ route_sq_267
theorem tr_probe_270 :
    probe v2EquivF_comp tr (⟨269, by decide⟩ : Fin 2535) .masked ⟨9, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨270, by decide⟩) :=
  probe_of_sq ⟨270, by decide⟩ ⟨269, by decide⟩ .masked ⟨9, by decide⟩ ⟨0, by decide⟩ route_sq_270
theorem tr_probe_273 :
    probe v2EquivF_comp tr (⟨272, by decide⟩ : Fin 2535) .ood ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨273, by decide⟩) :=
  probe_of_sq ⟨273, by decide⟩ ⟨272, by decide⟩ .ood ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_273
theorem tr_probe_274 :
    probe v2EquivF_comp tr (⟨272, by decide⟩ : Fin 2535) .ood ⟨1, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨274, by decide⟩) :=
  probe_of_sq ⟨274, by decide⟩ ⟨272, by decide⟩ .ood ⟨1, by decide⟩ ⟨0, by decide⟩ route_sq_274
theorem tr_probe_275 :
    probe v2EquivF_comp tr (⟨272, by decide⟩ : Fin 2535) .ood ⟨2, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨275, by decide⟩) :=
  probe_of_sq ⟨275, by decide⟩ ⟨272, by decide⟩ .ood ⟨2, by decide⟩ ⟨0, by decide⟩ route_sq_275
theorem tr_probe_279 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨279, by decide⟩) :=
  probe_of_sq ⟨279, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_279
theorem tr_probe_280 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨1, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨280, by decide⟩) :=
  probe_of_sq ⟨280, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨1, by decide⟩ ⟨0, by decide⟩ route_sq_280
theorem tr_probe_281 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨2, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨281, by decide⟩) :=
  probe_of_sq ⟨281, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨2, by decide⟩ ⟨0, by decide⟩ route_sq_281
theorem tr_probe_282 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨3, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨282, by decide⟩) :=
  probe_of_sq ⟨282, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨3, by decide⟩ ⟨0, by decide⟩ route_sq_282
theorem tr_probe_283 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨4, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨283, by decide⟩) :=
  probe_of_sq ⟨283, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨4, by decide⟩ ⟨0, by decide⟩ route_sq_283
theorem tr_probe_284 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨5, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨284, by decide⟩) :=
  probe_of_sq ⟨284, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨5, by decide⟩ ⟨0, by decide⟩ route_sq_284
theorem tr_probe_285 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨6, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨285, by decide⟩) :=
  probe_of_sq ⟨285, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨6, by decide⟩ ⟨0, by decide⟩ route_sq_285
theorem tr_probe_286 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨7, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨286, by decide⟩) :=
  probe_of_sq ⟨286, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨7, by decide⟩ ⟨0, by decide⟩ route_sq_286
theorem tr_probe_287 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨8, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨287, by decide⟩) :=
  probe_of_sq ⟨287, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨8, by decide⟩ ⟨0, by decide⟩ route_sq_287
theorem tr_probe_288 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨9, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨288, by decide⟩) :=
  probe_of_sq ⟨288, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨9, by decide⟩ ⟨0, by decide⟩ route_sq_288
theorem tr_probe_289 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨10, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨289, by decide⟩) :=
  probe_of_sq ⟨289, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨10, by decide⟩ ⟨0, by decide⟩ route_sq_289
theorem tr_probe_290 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨11, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨290, by decide⟩) :=
  probe_of_sq ⟨290, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨11, by decide⟩ ⟨0, by decide⟩ route_sq_290
theorem tr_probe_291 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨12, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨291, by decide⟩) :=
  probe_of_sq ⟨291, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨12, by decide⟩ ⟨0, by decide⟩ route_sq_291
theorem tr_probe_292 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨13, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨292, by decide⟩) :=
  probe_of_sq ⟨292, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨13, by decide⟩ ⟨0, by decide⟩ route_sq_292
theorem tr_probe_293 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨14, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨293, by decide⟩) :=
  probe_of_sq ⟨293, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨14, by decide⟩ ⟨0, by decide⟩ route_sq_293
theorem tr_probe_294 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨15, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨294, by decide⟩) :=
  probe_of_sq ⟨294, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨15, by decide⟩ ⟨0, by decide⟩ route_sq_294
theorem tr_probe_295 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨16, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨295, by decide⟩) :=
  probe_of_sq ⟨295, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨16, by decide⟩ ⟨0, by decide⟩ route_sq_295
theorem tr_probe_296 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨17, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨296, by decide⟩) :=
  probe_of_sq ⟨296, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨17, by decide⟩ ⟨0, by decide⟩ route_sq_296
theorem tr_probe_297 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨18, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨297, by decide⟩) :=
  probe_of_sq ⟨297, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨18, by decide⟩ ⟨0, by decide⟩ route_sq_297
theorem tr_probe_298 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨19, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨298, by decide⟩) :=
  probe_of_sq ⟨298, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨19, by decide⟩ ⟨0, by decide⟩ route_sq_298
theorem tr_probe_299 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨20, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨299, by decide⟩) :=
  probe_of_sq ⟨299, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨20, by decide⟩ ⟨0, by decide⟩ route_sq_299
theorem tr_probe_300 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨21, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨300, by decide⟩) :=
  probe_of_sq ⟨300, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨21, by decide⟩ ⟨0, by decide⟩ route_sq_300
theorem tr_probe_301 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨22, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨301, by decide⟩) :=
  probe_of_sq ⟨301, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨22, by decide⟩ ⟨0, by decide⟩ route_sq_301
theorem tr_probe_302 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨23, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨302, by decide⟩) :=
  probe_of_sq ⟨302, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨23, by decide⟩ ⟨0, by decide⟩ route_sq_302
theorem tr_probe_303 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨24, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨303, by decide⟩) :=
  probe_of_sq ⟨303, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨24, by decide⟩ ⟨0, by decide⟩ route_sq_303
theorem tr_probe_304 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨25, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨304, by decide⟩) :=
  probe_of_sq ⟨304, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨25, by decide⟩ ⟨0, by decide⟩ route_sq_304
theorem tr_probe_305 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨26, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨305, by decide⟩) :=
  probe_of_sq ⟨305, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨26, by decide⟩ ⟨0, by decide⟩ route_sq_305
theorem tr_probe_306 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨27, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨306, by decide⟩) :=
  probe_of_sq ⟨306, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨27, by decide⟩ ⟨0, by decide⟩ route_sq_306
theorem tr_probe_307 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨28, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨307, by decide⟩) :=
  probe_of_sq ⟨307, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨28, by decide⟩ ⟨0, by decide⟩ route_sq_307
theorem tr_probe_308 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨29, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨308, by decide⟩) :=
  probe_of_sq ⟨308, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨29, by decide⟩ ⟨0, by decide⟩ route_sq_308
theorem tr_probe_309 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨30, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨309, by decide⟩) :=
  probe_of_sq ⟨309, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨30, by decide⟩ ⟨0, by decide⟩ route_sq_309
theorem tr_probe_310 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨31, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨310, by decide⟩) :=
  probe_of_sq ⟨310, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨31, by decide⟩ ⟨0, by decide⟩ route_sq_310
theorem tr_probe_311 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨32, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨311, by decide⟩) :=
  probe_of_sq ⟨311, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨32, by decide⟩ ⟨0, by decide⟩ route_sq_311
theorem tr_probe_312 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨33, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨312, by decide⟩) :=
  probe_of_sq ⟨312, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨33, by decide⟩ ⟨0, by decide⟩ route_sq_312
theorem tr_probe_313 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨34, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨313, by decide⟩) :=
  probe_of_sq ⟨313, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨34, by decide⟩ ⟨0, by decide⟩ route_sq_313
theorem tr_probe_314 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨35, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨314, by decide⟩) :=
  probe_of_sq ⟨314, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨35, by decide⟩ ⟨0, by decide⟩ route_sq_314
theorem tr_probe_315 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨36, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨315, by decide⟩) :=
  probe_of_sq ⟨315, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨36, by decide⟩ ⟨0, by decide⟩ route_sq_315
theorem tr_probe_316 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨37, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨316, by decide⟩) :=
  probe_of_sq ⟨316, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨37, by decide⟩ ⟨0, by decide⟩ route_sq_316
theorem tr_probe_317 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨38, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨317, by decide⟩) :=
  probe_of_sq ⟨317, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨38, by decide⟩ ⟨0, by decide⟩ route_sq_317
theorem tr_probe_318 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨39, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨318, by decide⟩) :=
  probe_of_sq ⟨318, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨39, by decide⟩ ⟨0, by decide⟩ route_sq_318
theorem tr_probe_319 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨40, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨319, by decide⟩) :=
  probe_of_sq ⟨319, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨40, by decide⟩ ⟨0, by decide⟩ route_sq_319
theorem tr_probe_320 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨41, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨320, by decide⟩) :=
  probe_of_sq ⟨320, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨41, by decide⟩ ⟨0, by decide⟩ route_sq_320
theorem tr_probe_321 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨42, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨321, by decide⟩) :=
  probe_of_sq ⟨321, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨42, by decide⟩ ⟨0, by decide⟩ route_sq_321
theorem tr_probe_322 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨43, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨322, by decide⟩) :=
  probe_of_sq ⟨322, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨43, by decide⟩ ⟨0, by decide⟩ route_sq_322
theorem tr_probe_323 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨44, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨323, by decide⟩) :=
  probe_of_sq ⟨323, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨44, by decide⟩ ⟨0, by decide⟩ route_sq_323
theorem tr_probe_324 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨45, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨324, by decide⟩) :=
  probe_of_sq ⟨324, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨45, by decide⟩ ⟨0, by decide⟩ route_sq_324
theorem tr_probe_325 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨46, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨325, by decide⟩) :=
  probe_of_sq ⟨325, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨46, by decide⟩ ⟨0, by decide⟩ route_sq_325
theorem tr_probe_326 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨47, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨326, by decide⟩) :=
  probe_of_sq ⟨326, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨47, by decide⟩ ⟨0, by decide⟩ route_sq_326
theorem tr_probe_327 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨48, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨327, by decide⟩) :=
  probe_of_sq ⟨327, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨48, by decide⟩ ⟨0, by decide⟩ route_sq_327
theorem tr_probe_328 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨49, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨328, by decide⟩) :=
  probe_of_sq ⟨328, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨49, by decide⟩ ⟨0, by decide⟩ route_sq_328
theorem tr_probe_329 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨50, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨329, by decide⟩) :=
  probe_of_sq ⟨329, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨50, by decide⟩ ⟨0, by decide⟩ route_sq_329
theorem tr_probe_330 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨51, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨330, by decide⟩) :=
  probe_of_sq ⟨330, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨51, by decide⟩ ⟨0, by decide⟩ route_sq_330
theorem tr_probe_331 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨52, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨331, by decide⟩) :=
  probe_of_sq ⟨331, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨52, by decide⟩ ⟨0, by decide⟩ route_sq_331
theorem tr_probe_332 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨53, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨332, by decide⟩) :=
  probe_of_sq ⟨332, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨53, by decide⟩ ⟨0, by decide⟩ route_sq_332
theorem tr_probe_333 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨54, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨333, by decide⟩) :=
  probe_of_sq ⟨333, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨54, by decide⟩ ⟨0, by decide⟩ route_sq_333
theorem tr_probe_334 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨55, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨334, by decide⟩) :=
  probe_of_sq ⟨334, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨55, by decide⟩ ⟨0, by decide⟩ route_sq_334
theorem tr_probe_335 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨56, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨335, by decide⟩) :=
  probe_of_sq ⟨335, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨56, by decide⟩ ⟨0, by decide⟩ route_sq_335
theorem tr_probe_336 :
    probe v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) .affineBatch ⟨57, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨336, by decide⟩) :=
  probe_of_sq ⟨336, by decide⟩ ⟨278, by decide⟩ .affineBatch ⟨57, by decide⟩ ⟨0, by decide⟩ route_sq_336
theorem tr_probe_339 :
    probe v2EquivF_comp tr (⟨338, by decide⟩ : Fin 2535) .kappa ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨339, by decide⟩) :=
  probe_of_sq ⟨339, by decide⟩ ⟨338, by decide⟩ .kappa ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_339
theorem tr_probe_342 :
    probe v2EquivF_comp tr (⟨341, by decide⟩ : Fin 2535) .fold₀ ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨342, by decide⟩) :=
  probe_of_sq ⟨342, by decide⟩ ⟨341, by decide⟩ .fold₀ ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_342
theorem tr_probe_343 :
    probe v2EquivF_comp tr (⟨341, by decide⟩ : Fin 2535) .fold₀ ⟨1, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨343, by decide⟩) :=
  probe_of_sq ⟨343, by decide⟩ ⟨341, by decide⟩ .fold₀ ⟨1, by decide⟩ ⟨0, by decide⟩ route_sq_343
theorem tr_probe_346 :
    probe v2EquivF_comp tr (⟨345, by decide⟩ : Fin 2535) .fold₁ ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨346, by decide⟩) :=
  probe_of_sq ⟨346, by decide⟩ ⟨345, by decide⟩ .fold₁ ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_346
theorem tr_probe_347 :
    probe v2EquivF_comp tr (⟨345, by decide⟩ : Fin 2535) .fold₁ ⟨1, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨347, by decide⟩) :=
  probe_of_sq ⟨347, by decide⟩ ⟨345, by decide⟩ .fold₁ ⟨1, by decide⟩ ⟨0, by decide⟩ route_sq_347
theorem tr_probe_350 :
    probe v2EquivF_comp tr (⟨349, by decide⟩ : Fin 2535) .queries ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨350, by decide⟩) :=
  probe_of_sq ⟨350, by decide⟩ ⟨349, by decide⟩ .queries ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_350
theorem tr_probe_352 :
    probe v2EquivF_comp tr (⟨349, by decide⟩ : Fin 2535) .queries ⟨0, by decide⟩ ⟨1, by decide⟩ =
      some (transDig ⟨352, by decide⟩) :=
  probe_of_sq ⟨352, by decide⟩ ⟨349, by decide⟩ .queries ⟨0, by decide⟩ ⟨1, by decide⟩ route_sq_352
theorem tr_probe_354 :
    probe v2EquivF_comp tr (⟨349, by decide⟩ : Fin 2535) .queries ⟨0, by decide⟩ ⟨2, by decide⟩ =
      some (transDig ⟨354, by decide⟩) :=
  probe_of_sq ⟨354, by decide⟩ ⟨349, by decide⟩ .queries ⟨0, by decide⟩ ⟨2, by decide⟩ route_sq_354
theorem tr_probe_357 :
    probe v2EquivF_comp tr (⟨356, by decide⟩ : Fin 2535) .residual ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨357, by decide⟩) :=
  probe_of_sq ⟨357, by decide⟩ ⟨356, by decide⟩ .residual ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_357
theorem tr_probe_360 :
    probe v2EquivF_comp tr (⟨359, by decide⟩ : Fin 2535) .finalBatch ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨360, by decide⟩) :=
  probe_of_sq ⟨360, by decide⟩ ⟨359, by decide⟩ .finalBatch ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_360
theorem tr_probe_363 :
    probe v2EquivF_comp tr (⟨362, by decide⟩ : Fin 2535) .finalRounds ⟨0, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨363, by decide⟩) :=
  probe_of_sq ⟨363, by decide⟩ ⟨362, by decide⟩ .finalRounds ⟨0, by decide⟩ ⟨0, by decide⟩ route_sq_363
theorem tr_probe_366 :
    probe v2EquivF_comp tr (⟨365, by decide⟩ : Fin 2535) .finalRounds ⟨1, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨366, by decide⟩) :=
  probe_of_sq ⟨366, by decide⟩ ⟨365, by decide⟩ .finalRounds ⟨1, by decide⟩ ⟨0, by decide⟩ route_sq_366
theorem tr_probe_369 :
    probe v2EquivF_comp tr (⟨368, by decide⟩ : Fin 2535) .finalRounds ⟨2, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨369, by decide⟩) :=
  probe_of_sq ⟨369, by decide⟩ ⟨368, by decide⟩ .finalRounds ⟨2, by decide⟩ ⟨0, by decide⟩ route_sq_369
theorem tr_probe_372 :
    probe v2EquivF_comp tr (⟨371, by decide⟩ : Fin 2535) .finalRounds ⟨3, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨372, by decide⟩) :=
  probe_of_sq ⟨372, by decide⟩ ⟨371, by decide⟩ .finalRounds ⟨3, by decide⟩ ⟨0, by decide⟩ route_sq_372
theorem tr_probe_375 :
    probe v2EquivF_comp tr (⟨374, by decide⟩ : Fin 2535) .finalRounds ⟨4, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨375, by decide⟩) :=
  probe_of_sq ⟨375, by decide⟩ ⟨374, by decide⟩ .finalRounds ⟨4, by decide⟩ ⟨0, by decide⟩ route_sq_375
theorem tr_probe_378 :
    probe v2EquivF_comp tr (⟨377, by decide⟩ : Fin 2535) .finalRounds ⟨5, by decide⟩ ⟨0, by decide⟩ =
      some (transDig ⟨378, by decide⟩) :=
  probe_of_sq ⟨378, by decide⟩ ⟨377, by decide⟩ .finalRounds ⟨5, by decide⟩ ⟨0, by decide⟩ route_sq_378

#print axioms tr_probe_2
#print axioms tr_probe_378
end V2Model.D1Replay
