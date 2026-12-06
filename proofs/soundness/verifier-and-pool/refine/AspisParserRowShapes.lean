import AspisParserSemanticStep

namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft
set_option linter.unusedSimpArgs false

theorem wire_shape_0 : r1_wire.row_shape 0#u8 = .ok (some (0#u8,0#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_1 : r1_wire.row_shape 1#u8 = .ok (some (0#u8,0#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_2 : r1_wire.row_shape 2#u8 = .ok (some (1#u8,32#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_3 : r1_wire.row_shape 3#u8 = .ok (some (0#u8,0#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_4 : r1_wire.row_shape 4#u8 = .ok (some (0#u8,0#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_5 : r1_wire.row_shape 5#u8 = .ok (some (0#u8,0#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_6 : r1_wire.row_shape 6#u8 = .ok (some (0#u8,0#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_7 : r1_wire.row_shape 7#u8 = .ok (some (0#u8,0#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_8 : r1_wire.row_shape 8#u8 = .ok (some (0#u8,0#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_9 : r1_wire.row_shape 9#u8 = .ok (some (0#u8,0#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_10 : r1_wire.row_shape 10#u8 = .ok (some (0#u8,0#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_11 : r1_wire.row_shape 11#u8 = .ok (some (0#u8,0#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_12 : r1_wire.row_shape 12#u8 = .ok (some (0#u8,0#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_13 : r1_wire.row_shape 13#u8 = .ok (some (0#u8,0#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_14 : r1_wire.row_shape 14#u8 = .ok (some (3#u8,32#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_15 : r1_wire.row_shape 15#u8 = .ok (some (2#u8,896#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_16 : r1_wire.row_shape 16#u8 = .ok (some (2#u8,896#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_17 : r1_wire.row_shape 17#u8 = .ok (some (2#u8,896#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_18 : r1_wire.row_shape 18#u8 = .ok (some (2#u8,896#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_19 : r1_wire.row_shape 19#u8 = .ok (some (2#u8,896#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_20 : r1_wire.row_shape 20#u8 = .ok (some (2#u8,896#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_21 : r1_wire.row_shape 21#u8 = .ok (some (2#u8,896#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_22 : r1_wire.row_shape 22#u8 = .ok (some (2#u8,896#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_23 : r1_wire.row_shape 23#u8 = .ok (some (2#u8,896#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_24 : r1_wire.row_shape 24#u8 = .ok (some (2#u8,896#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_25 : r1_wire.row_shape 25#u8 = .ok (some (4#u8,3712#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

theorem wire_shape_26 : r1_wire.row_shape 26#u8 = .ok (some (5#u8,928#usize)) := by
  have hm := usize_wrapping_mul_eq 28#usize 32#usize 896#usize (by decide)
  have hn := usize_wrapping_mul_eq 29#usize 32#usize 928#usize (by decide)
  have hp := usize_mul_result 3#usize 29#usize 87#usize (by decide)
  have hq := usize_wrapping_add_eq 87#usize 29#usize 116#usize (by decide)
  have hr := usize_wrapping_mul_eq 116#usize 32#usize 3712#usize (by decide)
  simp only [UScalar.ofNat,UScalar.ofNatCore] at hm hn hp hq hr
  simp [r1_wire.row_shape,r1_wire.CLAIMS,r1_wire.POINTS,r1_wire.LANES,
    hp,hq,hr,hm,hn,lift,UScalar.ofNat,UScalar.ofNatCore,UScalar.val]

/-- Every source row shape agrees with the unchanged model's tag and logical
payload size. Only the bounded row index is a precondition. -/
theorem row_shape_model (row : U8) (hrow : row.val < 27) :
    ∃ tag size, r1_wire.row_shape row = .ok (some (tag,size)) ∧
      tag.val = (rowShape row.val).1 ∧ size.val = (rowShape row.val).2 := by
  by_cases h0 : row = 0#u8
  · subst row
    exact ⟨0#u8,0#usize,wire_shape_0,by decide,by decide⟩
  by_cases h1 : row = 1#u8
  · subst row
    exact ⟨0#u8,0#usize,wire_shape_1,by decide,by decide⟩
  by_cases h2 : row = 2#u8
  · subst row
    exact ⟨1#u8,32#usize,wire_shape_2,by decide,by decide⟩
  by_cases h3 : row = 3#u8
  · subst row
    exact ⟨0#u8,0#usize,wire_shape_3,by decide,by decide⟩
  by_cases h4 : row = 4#u8
  · subst row
    exact ⟨0#u8,0#usize,wire_shape_4,by decide,by decide⟩
  by_cases h5 : row = 5#u8
  · subst row
    exact ⟨0#u8,0#usize,wire_shape_5,by decide,by decide⟩
  by_cases h6 : row = 6#u8
  · subst row
    exact ⟨0#u8,0#usize,wire_shape_6,by decide,by decide⟩
  by_cases h7 : row = 7#u8
  · subst row
    exact ⟨0#u8,0#usize,wire_shape_7,by decide,by decide⟩
  by_cases h8 : row = 8#u8
  · subst row
    exact ⟨0#u8,0#usize,wire_shape_8,by decide,by decide⟩
  by_cases h9 : row = 9#u8
  · subst row
    exact ⟨0#u8,0#usize,wire_shape_9,by decide,by decide⟩
  by_cases h10 : row = 10#u8
  · subst row
    exact ⟨0#u8,0#usize,wire_shape_10,by decide,by decide⟩
  by_cases h11 : row = 11#u8
  · subst row
    exact ⟨0#u8,0#usize,wire_shape_11,by decide,by decide⟩
  by_cases h12 : row = 12#u8
  · subst row
    exact ⟨0#u8,0#usize,wire_shape_12,by decide,by decide⟩
  by_cases h13 : row = 13#u8
  · subst row
    exact ⟨0#u8,0#usize,wire_shape_13,by decide,by decide⟩
  by_cases h14 : row = 14#u8
  · subst row
    exact ⟨3#u8,32#usize,wire_shape_14,by decide,by decide⟩
  by_cases h15 : row = 15#u8
  · subst row
    exact ⟨2#u8,896#usize,wire_shape_15,by decide,by decide⟩
  by_cases h16 : row = 16#u8
  · subst row
    exact ⟨2#u8,896#usize,wire_shape_16,by decide,by decide⟩
  by_cases h17 : row = 17#u8
  · subst row
    exact ⟨2#u8,896#usize,wire_shape_17,by decide,by decide⟩
  by_cases h18 : row = 18#u8
  · subst row
    exact ⟨2#u8,896#usize,wire_shape_18,by decide,by decide⟩
  by_cases h19 : row = 19#u8
  · subst row
    exact ⟨2#u8,896#usize,wire_shape_19,by decide,by decide⟩
  by_cases h20 : row = 20#u8
  · subst row
    exact ⟨2#u8,896#usize,wire_shape_20,by decide,by decide⟩
  by_cases h21 : row = 21#u8
  · subst row
    exact ⟨2#u8,896#usize,wire_shape_21,by decide,by decide⟩
  by_cases h22 : row = 22#u8
  · subst row
    exact ⟨2#u8,896#usize,wire_shape_22,by decide,by decide⟩
  by_cases h23 : row = 23#u8
  · subst row
    exact ⟨2#u8,896#usize,wire_shape_23,by decide,by decide⟩
  by_cases h24 : row = 24#u8
  · subst row
    exact ⟨2#u8,896#usize,wire_shape_24,by decide,by decide⟩
  by_cases h25 : row = 25#u8
  · subst row
    exact ⟨4#u8,3712#usize,wire_shape_25,by decide,by decide⟩
  by_cases h26 : row = 26#u8
  · subst row
    exact ⟨5#u8,928#usize,wire_shape_26,by decide,by decide⟩
  have heq (n : U8) (h : row.val = n.val) : row = n := UScalar.val_eq_imp _ _ h
  have hn : row.val ≠ 0 ∧ row.val ≠ 1 ∧ row.val ≠ 2 ∧ row.val ≠ 3 ∧ row.val ≠ 4 ∧ row.val ≠ 5 ∧ row.val ≠ 6 ∧ row.val ≠ 7 ∧ row.val ≠ 8 ∧ row.val ≠ 9 ∧ row.val ≠ 10 ∧ row.val ≠ 11 ∧ row.val ≠ 12 ∧ row.val ≠ 13 ∧ row.val ≠ 14 ∧ row.val ≠ 15 ∧ row.val ≠ 16 ∧ row.val ≠ 17 ∧ row.val ≠ 18 ∧ row.val ≠ 19 ∧ row.val ≠ 20 ∧ row.val ≠ 21 ∧ row.val ≠ 22 ∧ row.val ≠ 23 ∧ row.val ≠ 24 ∧ row.val ≠ 25 ∧ row.val ≠ 26 := by
    refine ⟨(fun h => h0 (heq 0#u8 h)),(fun h => h1 (heq 1#u8 h)),(fun h => h2 (heq 2#u8 h)),(fun h => h3 (heq 3#u8 h)),(fun h => h4 (heq 4#u8 h)),(fun h => h5 (heq 5#u8 h)),(fun h => h6 (heq 6#u8 h)),(fun h => h7 (heq 7#u8 h)),(fun h => h8 (heq 8#u8 h)),(fun h => h9 (heq 9#u8 h)),(fun h => h10 (heq 10#u8 h)),(fun h => h11 (heq 11#u8 h)),(fun h => h12 (heq 12#u8 h)),(fun h => h13 (heq 13#u8 h)),(fun h => h14 (heq 14#u8 h)),(fun h => h15 (heq 15#u8 h)),(fun h => h16 (heq 16#u8 h)),(fun h => h17 (heq 17#u8 h)),(fun h => h18 (heq 18#u8 h)),(fun h => h19 (heq 19#u8 h)),(fun h => h20 (heq 20#u8 h)),(fun h => h21 (heq 21#u8 h)),(fun h => h22 (heq 22#u8 h)),(fun h => h23 (heq 23#u8 h)),(fun h => h24 (heq 24#u8 h)),(fun h => h25 (heq 25#u8 h)),(fun h => h26 (heq 26#u8 h))⟩
  omega

#print axioms row_shape_model
end AspisRefine.Parser
