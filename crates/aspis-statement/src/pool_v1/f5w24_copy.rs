#![allow(dead_code, unused_imports)]
//! Width-24 139-link LogUp copy terminal & host helper builder in native F (V2-PIN-8 split owner).
//!
//! Uses parallel two-block domain-separated Poseidon2-24 output-salt squeezes (Blocks 29 and 32)
//! and domain-separated pair-leaf compression with explicit occupancy bit (`st[22]`, tweak
//! `0x4153_1006`), removing rows 1018 and 1019, `w2`, `lz12`, and `lz9`
//! (`COPY_PATTERNS_24_COUNT = 12`, `COPY_ACTIVE_ROWS_24_COUNT = 213`, `N_GL = 29`, `N_GPL = 45`).

use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;
use super::f5_field::*;
use crate::poseidon24::POSEIDON24_WIDTH;

pub const COPY_LINKS_24_COUNT: usize = 139;
pub const COPY_PATTERNS_24_COUNT: usize = 12;
pub const COPY_ACTIVE_ROWS_24_COUNT: usize = 215;

pub const ACTIVE_ROW_MASKS_24: [u16; 64] = [6145, 6144, 6145, 2048, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6144, 6145, 6144, 6145, 2049, 6144, 6145, 2049, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 4097, 6145, 6145, 4097, 26214, 26214, 26214, 26214, 26214, 26214, 725];
pub const INACTIVE_ROW_GROUPS_24: [u8; 64] = [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 3, 1, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 5, 5, 5, 5, 5, 5, 6];
pub const INACTIVE_GROUP_MASKS_24: [u16; 7] = [59390, 59391, 63487, 63486, 61438, 39321, 64810];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Variant24 {
    PrivateTransfer,
    Withdrawal,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CopyTerminal24 {
    pub residual: QM31,
    pub active: QM31,
}

#[derive(Clone, Copy)]
pub struct CopyLink24 {
    pub tag: u32,
    pub wk: u8,
    pub wl: u8,
    pub p_row: u16,
    pub p_slot: u8,
    pub p_pat: u8,
    pub p_gl: u8,
    pub p_gpl: u8,
    pub c_row: u16,
    pub c_slot: u8,
    pub c_pat: u8,
    pub c_gl: u8,
    pub c_gpl: u8,
}

pub const COPY_LINKS_24: [CopyLink24; COPY_LINKS_24_COUNT] = [
    CopyLink24 { tag: 1140850688, wk: 0, wl: 0, p_row: 27, p_slot: 0, p_pat: 0, p_gl: 6, p_gpl: 0, c_row: 32, c_slot: 0, c_pat: 0, c_gl: 15, c_gpl: 25 },
    CopyLink24 { tag: 1140850689, wk: 0, wl: 0, p_row: 411, p_slot: 0, p_pat: 0, p_gl: 6, p_gpl: 0, c_row: 416, c_slot: 0, c_pat: 0, c_gl: 15, c_gpl: 25 },
    CopyLink24 { tag: 1140850690, wk: 1, wl: 0, p_row: 443, p_slot: 0, p_pat: 0, p_gl: 6, p_gpl: 0, c_row: 448, c_slot: 0, c_pat: 0, c_gl: 15, c_gpl: 25 },
    CopyLink24 { tag: 1140850691, wk: 0, wl: 0, p_row: 491, p_slot: 0, p_pat: 0, p_gl: 6, p_gpl: 0, c_row: 496, c_slot: 0, c_pat: 0, c_gl: 15, c_gpl: 25 },
    CopyLink24 { tag: 1140850692, wk: 0, wl: 0, p_row: 11, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 28, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850693, wk: 0, wl: 0, p_row: 12, p_slot: 0, p_pat: 1, p_gl: 7, p_gpl: 5, c_row: 412, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850694, wk: 0, wl: 0, p_row: 28, p_slot: 0, p_pat: 4, p_gl: 7, p_gpl: 8, c_row: 412, c_slot: 1, c_pat: 4, c_gl: 28, c_gpl: 41 },
    CopyLink24 { tag: 1140850695, wk: 0, wl: 0, p_row: 44, p_slot: 0, p_pat: 5, p_gl: 7, p_gpl: 9, c_row: 428, c_slot: 0, c_pat: 5, c_gl: 23, c_gpl: 33 },
    CopyLink24 { tag: 1140850696, wk: 0, wl: 0, p_row: 44, p_slot: 1, p_pat: 9, p_gl: 13, p_gpl: 24, c_row: 1008, c_slot: 0, c_pat: 10, c_gl: 15, c_gpl: 37 },
    CopyLink24 { tag: 1140850697, wk: 1, wl: 0, p_row: 460, p_slot: 0, p_pat: 9, p_gl: 7, p_gpl: 12, c_row: 1010, c_slot: 0, c_pat: 10, c_gl: 17, c_gpl: 38 },
    CopyLink24 { tag: 1140850698, wk: 0, wl: 0, p_row: 508, p_slot: 0, p_pat: 9, p_gl: 7, p_gpl: 12, c_row: 1012, c_slot: 0, c_pat: 10, c_gl: 18, c_gpl: 39 },
    CopyLink24 { tag: 1140850699, wk: 0, wl: 0, p_row: 1008, p_slot: 0, p_pat: 10, p_gl: 0, p_gpl: 13, c_row: 1014, c_slot: 0, c_pat: 6, c_gl: 20, c_gpl: 34 },
    CopyLink24 { tag: 1140850700, wk: 0, wl: 0, p_row: 1010, p_slot: 0, p_pat: 10, p_gl: 2, p_gpl: 14, c_row: 1014, c_slot: 1, c_pat: 7, c_gl: 25, c_gpl: 43 },
    CopyLink24 { tag: 1140850701, wk: 0, wl: 0, p_row: 1012, p_slot: 0, p_pat: 10, p_gl: 3, p_gpl: 15, c_row: 1015, c_slot: 0, c_pat: 7, c_gl: 21, c_gpl: 36 },
    CopyLink24 { tag: 1140850702, wk: 0, wl: 0, p_row: 1014, p_slot: 0, p_pat: 8, p_gl: 4, p_gpl: 11, c_row: 1015, c_slot: 1, c_pat: 6, c_gl: 26, c_gpl: 42 },
    CopyLink24 { tag: 1140850703, wk: 0, wl: 0, p_row: 64, p_slot: 0, p_pat: 11, p_gl: 0, p_gpl: 16, c_row: 1017, c_slot: 0, c_pat: 6, c_gl: 22, c_gpl: 35 },
    CopyLink24 { tag: 1140850704, wk: 0, wl: 0, p_row: 913, p_slot: 0, p_pat: 6, p_gl: 1, p_gpl: 10, c_row: 1017, c_slot: 1, c_pat: 7, c_gl: 27, c_gpl: 44 },
    CopyLink24 { tag: 1140850705, wk: 1, wl: 0, p_row: 459, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 540, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850706, wk: 2, wl: 0, p_row: 507, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 540, c_slot: 1, c_pat: 1, c_gl: 28, c_gpl: 40 },
    CopyLink24 { tag: 1140850707, wk: 1, wl: 0, p_row: 507, p_slot: 1, p_pat: 1, p_gl: 12, p_gpl: 18, c_row: 528, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850708, wk: 3, wl: 0, p_row: 539, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 556, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850709, wk: 4, wl: 0, p_row: 539, p_slot: 1, p_pat: 1, p_gl: 12, p_gpl: 18, c_row: 544, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850710, wk: 3, wl: 1, p_row: 555, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 572, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850711, wk: 4, wl: 1, p_row: 555, p_slot: 1, p_pat: 1, p_gl: 12, p_gpl: 18, c_row: 560, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850712, wk: 3, wl: 2, p_row: 571, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 588, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850713, wk: 4, wl: 2, p_row: 571, p_slot: 1, p_pat: 1, p_gl: 12, p_gpl: 18, c_row: 576, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850714, wk: 3, wl: 3, p_row: 587, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 604, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850715, wk: 4, wl: 3, p_row: 587, p_slot: 1, p_pat: 1, p_gl: 12, p_gpl: 18, c_row: 592, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850716, wk: 3, wl: 4, p_row: 603, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 620, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850717, wk: 4, wl: 4, p_row: 603, p_slot: 1, p_pat: 1, p_gl: 12, p_gpl: 18, c_row: 608, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850718, wk: 3, wl: 5, p_row: 619, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 636, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850719, wk: 4, wl: 5, p_row: 619, p_slot: 1, p_pat: 1, p_gl: 12, p_gpl: 18, c_row: 624, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850720, wk: 3, wl: 6, p_row: 635, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 652, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850721, wk: 4, wl: 6, p_row: 635, p_slot: 1, p_pat: 1, p_gl: 12, p_gpl: 18, c_row: 640, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850722, wk: 3, wl: 7, p_row: 651, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 668, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850723, wk: 4, wl: 7, p_row: 651, p_slot: 1, p_pat: 1, p_gl: 12, p_gpl: 18, c_row: 656, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850724, wk: 3, wl: 8, p_row: 667, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 684, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850725, wk: 4, wl: 8, p_row: 667, p_slot: 1, p_pat: 1, p_gl: 12, p_gpl: 18, c_row: 672, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850726, wk: 3, wl: 9, p_row: 683, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 700, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850727, wk: 4, wl: 9, p_row: 683, p_slot: 1, p_pat: 1, p_gl: 12, p_gpl: 18, c_row: 688, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850728, wk: 3, wl: 10, p_row: 699, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 716, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850729, wk: 4, wl: 10, p_row: 699, p_slot: 1, p_pat: 1, p_gl: 12, p_gpl: 18, c_row: 704, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850730, wk: 3, wl: 11, p_row: 715, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 732, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850731, wk: 4, wl: 11, p_row: 715, p_slot: 1, p_pat: 1, p_gl: 12, p_gpl: 18, c_row: 720, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850732, wk: 3, wl: 12, p_row: 731, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 748, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850733, wk: 4, wl: 12, p_row: 731, p_slot: 1, p_pat: 1, p_gl: 12, p_gpl: 18, c_row: 736, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850734, wk: 3, wl: 13, p_row: 747, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 764, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850735, wk: 4, wl: 13, p_row: 747, p_slot: 1, p_pat: 1, p_gl: 12, p_gpl: 18, c_row: 752, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850736, wk: 3, wl: 14, p_row: 763, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 780, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850737, wk: 4, wl: 14, p_row: 763, p_slot: 1, p_pat: 1, p_gl: 12, p_gpl: 18, c_row: 768, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850738, wk: 3, wl: 15, p_row: 779, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 796, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850739, wk: 4, wl: 15, p_row: 779, p_slot: 1, p_pat: 1, p_gl: 12, p_gpl: 18, c_row: 784, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850740, wk: 3, wl: 16, p_row: 795, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 812, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850741, wk: 4, wl: 16, p_row: 795, p_slot: 1, p_pat: 1, p_gl: 12, p_gpl: 18, c_row: 800, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850742, wk: 3, wl: 17, p_row: 811, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 828, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850743, wk: 4, wl: 17, p_row: 811, p_slot: 1, p_pat: 1, p_gl: 12, p_gpl: 18, c_row: 816, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850744, wk: 3, wl: 18, p_row: 827, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 844, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850745, wk: 4, wl: 18, p_row: 827, p_slot: 1, p_pat: 1, p_gl: 12, p_gpl: 18, c_row: 832, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850746, wk: 3, wl: 19, p_row: 843, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 860, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850747, wk: 4, wl: 19, p_row: 843, p_slot: 1, p_pat: 1, p_gl: 12, p_gpl: 18, c_row: 848, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850748, wk: 0, wl: 0, p_row: 43, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 913, c_slot: 0, c_pat: 2, c_gl: 16, c_gpl: 27 },
    CopyLink24 { tag: 1140850749, wk: 0, wl: 0, p_row: 914, p_slot: 0, p_pat: 1, p_gl: 2, p_gpl: 1, c_row: 76, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850750, wk: 0, wl: 0, p_row: 914, p_slot: 1, p_pat: 3, p_gl: 9, p_gpl: 19, c_row: 64, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850751, wk: 0, wl: 0, p_row: 75, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 917, c_slot: 0, c_pat: 2, c_gl: 19, c_gpl: 28 },
    CopyLink24 { tag: 1140850752, wk: 0, wl: 0, p_row: 918, p_slot: 0, p_pat: 1, p_gl: 4, p_gpl: 2, c_row: 92, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850753, wk: 0, wl: 0, p_row: 918, p_slot: 1, p_pat: 3, p_gl: 10, p_gpl: 20, c_row: 80, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850754, wk: 0, wl: 0, p_row: 91, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 921, c_slot: 0, c_pat: 2, c_gl: 22, c_gpl: 29 },
    CopyLink24 { tag: 1140850755, wk: 0, wl: 0, p_row: 922, p_slot: 0, p_pat: 1, p_gl: 5, p_gpl: 3, c_row: 108, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850756, wk: 0, wl: 0, p_row: 922, p_slot: 1, p_pat: 3, p_gl: 11, p_gpl: 21, c_row: 96, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850757, wk: 0, wl: 0, p_row: 107, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 925, c_slot: 0, c_pat: 2, c_gl: 24, c_gpl: 30 },
    CopyLink24 { tag: 1140850758, wk: 0, wl: 0, p_row: 926, p_slot: 0, p_pat: 1, p_gl: 8, p_gpl: 6, c_row: 124, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850759, wk: 0, wl: 0, p_row: 926, p_slot: 1, p_pat: 3, p_gl: 14, p_gpl: 22, c_row: 112, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850760, wk: 0, wl: 0, p_row: 123, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 929, c_slot: 0, c_pat: 2, c_gl: 16, c_gpl: 27 },
    CopyLink24 { tag: 1140850761, wk: 0, wl: 0, p_row: 930, p_slot: 0, p_pat: 1, p_gl: 2, p_gpl: 1, c_row: 140, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850762, wk: 0, wl: 0, p_row: 930, p_slot: 1, p_pat: 3, p_gl: 9, p_gpl: 19, c_row: 128, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850763, wk: 0, wl: 0, p_row: 139, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 933, c_slot: 0, c_pat: 2, c_gl: 19, c_gpl: 28 },
    CopyLink24 { tag: 1140850764, wk: 0, wl: 0, p_row: 934, p_slot: 0, p_pat: 1, p_gl: 4, p_gpl: 2, c_row: 156, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850765, wk: 0, wl: 0, p_row: 934, p_slot: 1, p_pat: 3, p_gl: 10, p_gpl: 20, c_row: 144, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850766, wk: 0, wl: 0, p_row: 155, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 937, c_slot: 0, c_pat: 2, c_gl: 22, c_gpl: 29 },
    CopyLink24 { tag: 1140850767, wk: 0, wl: 0, p_row: 938, p_slot: 0, p_pat: 1, p_gl: 5, p_gpl: 3, c_row: 172, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850768, wk: 0, wl: 0, p_row: 938, p_slot: 1, p_pat: 3, p_gl: 11, p_gpl: 21, c_row: 160, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850769, wk: 0, wl: 0, p_row: 171, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 941, c_slot: 0, c_pat: 2, c_gl: 24, c_gpl: 30 },
    CopyLink24 { tag: 1140850770, wk: 0, wl: 0, p_row: 942, p_slot: 0, p_pat: 1, p_gl: 8, p_gpl: 6, c_row: 188, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850771, wk: 0, wl: 0, p_row: 942, p_slot: 1, p_pat: 3, p_gl: 14, p_gpl: 22, c_row: 176, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850772, wk: 0, wl: 0, p_row: 187, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 945, c_slot: 0, c_pat: 2, c_gl: 16, c_gpl: 27 },
    CopyLink24 { tag: 1140850773, wk: 0, wl: 0, p_row: 946, p_slot: 0, p_pat: 1, p_gl: 2, p_gpl: 1, c_row: 204, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850774, wk: 0, wl: 0, p_row: 946, p_slot: 1, p_pat: 3, p_gl: 9, p_gpl: 19, c_row: 192, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850775, wk: 0, wl: 0, p_row: 203, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 949, c_slot: 0, c_pat: 2, c_gl: 19, c_gpl: 28 },
    CopyLink24 { tag: 1140850776, wk: 0, wl: 0, p_row: 950, p_slot: 0, p_pat: 1, p_gl: 4, p_gpl: 2, c_row: 220, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850777, wk: 0, wl: 0, p_row: 950, p_slot: 1, p_pat: 3, p_gl: 10, p_gpl: 20, c_row: 208, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850778, wk: 0, wl: 0, p_row: 219, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 953, c_slot: 0, c_pat: 2, c_gl: 22, c_gpl: 29 },
    CopyLink24 { tag: 1140850779, wk: 0, wl: 0, p_row: 954, p_slot: 0, p_pat: 1, p_gl: 5, p_gpl: 3, c_row: 236, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850780, wk: 0, wl: 0, p_row: 954, p_slot: 1, p_pat: 3, p_gl: 11, p_gpl: 21, c_row: 224, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850781, wk: 0, wl: 0, p_row: 235, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 957, c_slot: 0, c_pat: 2, c_gl: 24, c_gpl: 30 },
    CopyLink24 { tag: 1140850782, wk: 0, wl: 0, p_row: 958, p_slot: 0, p_pat: 1, p_gl: 8, p_gpl: 6, c_row: 252, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850783, wk: 0, wl: 0, p_row: 958, p_slot: 1, p_pat: 3, p_gl: 14, p_gpl: 22, c_row: 240, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850784, wk: 0, wl: 0, p_row: 251, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 961, c_slot: 0, c_pat: 2, c_gl: 16, c_gpl: 27 },
    CopyLink24 { tag: 1140850785, wk: 0, wl: 0, p_row: 962, p_slot: 0, p_pat: 1, p_gl: 2, p_gpl: 1, c_row: 268, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850786, wk: 0, wl: 0, p_row: 962, p_slot: 1, p_pat: 3, p_gl: 9, p_gpl: 19, c_row: 256, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850787, wk: 0, wl: 0, p_row: 267, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 965, c_slot: 0, c_pat: 2, c_gl: 19, c_gpl: 28 },
    CopyLink24 { tag: 1140850788, wk: 0, wl: 0, p_row: 966, p_slot: 0, p_pat: 1, p_gl: 4, p_gpl: 2, c_row: 284, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850789, wk: 0, wl: 0, p_row: 966, p_slot: 1, p_pat: 3, p_gl: 10, p_gpl: 20, c_row: 272, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850790, wk: 0, wl: 0, p_row: 283, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 969, c_slot: 0, c_pat: 2, c_gl: 22, c_gpl: 29 },
    CopyLink24 { tag: 1140850791, wk: 0, wl: 0, p_row: 970, p_slot: 0, p_pat: 1, p_gl: 5, p_gpl: 3, c_row: 300, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850792, wk: 0, wl: 0, p_row: 970, p_slot: 1, p_pat: 3, p_gl: 11, p_gpl: 21, c_row: 288, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850793, wk: 0, wl: 0, p_row: 299, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 973, c_slot: 0, c_pat: 2, c_gl: 24, c_gpl: 30 },
    CopyLink24 { tag: 1140850794, wk: 0, wl: 0, p_row: 974, p_slot: 0, p_pat: 1, p_gl: 8, p_gpl: 6, c_row: 316, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850795, wk: 0, wl: 0, p_row: 974, p_slot: 1, p_pat: 3, p_gl: 14, p_gpl: 22, c_row: 304, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850796, wk: 0, wl: 0, p_row: 315, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 977, c_slot: 0, c_pat: 2, c_gl: 16, c_gpl: 27 },
    CopyLink24 { tag: 1140850797, wk: 0, wl: 0, p_row: 978, p_slot: 0, p_pat: 1, p_gl: 2, p_gpl: 1, c_row: 332, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850798, wk: 0, wl: 0, p_row: 978, p_slot: 1, p_pat: 3, p_gl: 9, p_gpl: 19, c_row: 320, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850799, wk: 0, wl: 0, p_row: 331, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 981, c_slot: 0, c_pat: 2, c_gl: 19, c_gpl: 28 },
    CopyLink24 { tag: 1140850800, wk: 0, wl: 0, p_row: 982, p_slot: 0, p_pat: 1, p_gl: 4, p_gpl: 2, c_row: 348, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850801, wk: 0, wl: 0, p_row: 982, p_slot: 1, p_pat: 3, p_gl: 10, p_gpl: 20, c_row: 336, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850802, wk: 0, wl: 0, p_row: 347, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 985, c_slot: 0, c_pat: 2, c_gl: 22, c_gpl: 29 },
    CopyLink24 { tag: 1140850803, wk: 0, wl: 0, p_row: 986, p_slot: 0, p_pat: 1, p_gl: 5, p_gpl: 3, c_row: 364, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850804, wk: 0, wl: 0, p_row: 986, p_slot: 1, p_pat: 3, p_gl: 11, p_gpl: 21, c_row: 352, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850805, wk: 0, wl: 0, p_row: 363, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 989, c_slot: 0, c_pat: 2, c_gl: 24, c_gpl: 30 },
    CopyLink24 { tag: 1140850806, wk: 0, wl: 0, p_row: 990, p_slot: 0, p_pat: 1, p_gl: 8, p_gpl: 6, c_row: 380, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850807, wk: 0, wl: 0, p_row: 990, p_slot: 1, p_pat: 3, p_gl: 14, p_gpl: 22, c_row: 368, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850808, wk: 0, wl: 0, p_row: 379, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 993, c_slot: 0, c_pat: 2, c_gl: 16, c_gpl: 27 },
    CopyLink24 { tag: 1140850809, wk: 0, wl: 0, p_row: 994, p_slot: 0, p_pat: 1, p_gl: 2, p_gpl: 1, c_row: 396, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850810, wk: 0, wl: 0, p_row: 994, p_slot: 1, p_pat: 3, p_gl: 9, p_gpl: 19, c_row: 384, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850811, wk: 0, wl: 0, p_row: 395, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 997, c_slot: 0, c_pat: 2, c_gl: 19, c_gpl: 28 },
    CopyLink24 { tag: 1140850812, wk: 0, wl: 0, p_row: 998, p_slot: 0, p_pat: 1, p_gl: 4, p_gpl: 2, c_row: 876, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850813, wk: 0, wl: 0, p_row: 998, p_slot: 1, p_pat: 3, p_gl: 10, p_gpl: 20, c_row: 864, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850814, wk: 0, wl: 0, p_row: 875, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 1001, c_slot: 0, c_pat: 2, c_gl: 22, c_gpl: 29 },
    CopyLink24 { tag: 1140850815, wk: 0, wl: 0, p_row: 1002, p_slot: 0, p_pat: 1, p_gl: 5, p_gpl: 3, c_row: 892, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850816, wk: 0, wl: 0, p_row: 1002, p_slot: 1, p_pat: 3, p_gl: 11, p_gpl: 21, c_row: 880, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850817, wk: 0, wl: 0, p_row: 891, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 1005, c_slot: 0, c_pat: 2, c_gl: 24, c_gpl: 30 },
    CopyLink24 { tag: 1140850818, wk: 0, wl: 0, p_row: 1006, p_slot: 0, p_pat: 1, p_gl: 8, p_gpl: 6, c_row: 908, c_slot: 0, c_pat: 1, c_gl: 23, c_gpl: 26 },
    CopyLink24 { tag: 1140850819, wk: 0, wl: 0, p_row: 1006, p_slot: 1, p_pat: 3, p_gl: 14, p_gpl: 22, c_row: 896, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
    CopyLink24 { tag: 1140850820, wk: 0, wl: 0, p_row: 427, p_slot: 0, p_pat: 0, p_gl: 6, p_gpl: 0, c_row: 464, c_slot: 0, c_pat: 0, c_gl: 15, c_gpl: 25 },
    CopyLink24 { tag: 1140850821, wk: 1, wl: 0, p_row: 427, p_slot: 1, p_pat: 0, p_gl: 12, p_gpl: 17, c_row: 512, c_slot: 0, c_pat: 0, c_gl: 15, c_gpl: 25 },
    CopyLink24 { tag: 1140850822, wk: 0, wl: 0, p_row: 475, p_slot: 0, p_pat: 4, p_gl: 6, p_gpl: 7, c_row: 492, c_slot: 0, c_pat: 4, c_gl: 23, c_gpl: 32 },
    CopyLink24 { tag: 1140850823, wk: 0, wl: 0, p_row: 475, p_slot: 1, p_pat: 5, p_gl: 12, p_gpl: 23, c_row: 508, c_slot: 0, c_pat: 5, c_gl: 23, c_gpl: 33 },
    CopyLink24 { tag: 1140850824, wk: 1, wl: 0, p_row: 523, p_slot: 0, p_pat: 4, p_gl: 6, p_gpl: 7, c_row: 444, c_slot: 0, c_pat: 4, c_gl: 23, c_gpl: 32 },
    CopyLink24 { tag: 1140850825, wk: 1, wl: 0, p_row: 523, p_slot: 1, p_pat: 5, p_gl: 12, p_gpl: 23, c_row: 460, c_slot: 0, c_pat: 5, c_gl: 23, c_gpl: 33 },
    CopyLink24 { tag: 1140850826, wk: 0, wl: 0, p_row: 59, p_slot: 0, p_pat: 1, p_gl: 6, p_gpl: 4, c_row: 0, c_slot: 0, c_pat: 3, c_gl: 15, c_gpl: 31 },
];

const N_GL: usize = 29;
const N_GPL: usize = 45;
const N_SCRATCH: usize = 74;

const GL_LOCALS: [u8; N_GL] = [0, 1, 2, 4, 6, 10, 11, 12, 14, 2, 6, 10, 11, 12, 14, 0, 1, 2, 4, 5, 6, 7, 9, 12, 13, 6, 7, 9, 12];
const GL_OFFSETS: [usize; 5] = [0, 9, 15, 25, 29];
const GPL_PATS: [u8; N_GPL] = [0, 1, 1, 1, 1, 1, 1, 4, 4, 5, 6, 8, 9, 10, 10, 10, 11, 0, 1, 3, 3, 3, 3, 5, 9, 0, 1, 2, 2, 2, 2, 3, 4, 5, 6, 6, 7, 10, 10, 10, 1, 4, 6, 7, 7];
const GPL_LOCALS: [u8; N_GPL] = [11, 2, 6, 10, 11, 12, 14, 11, 12, 12, 1, 6, 12, 0, 2, 4, 0, 11, 11, 2, 6, 10, 14, 11, 12, 0, 12, 1, 5, 9, 13, 0, 12, 12, 6, 9, 7, 0, 2, 4, 12, 12, 7, 6, 9];
const GPL_OFFSETS: [usize; 5] = [0, 17, 25, 40, 45];
const TAG_OFFSETS: [u16; N_GL + 1] = [0, 2, 3, 10, 11, 18, 24, 79, 84, 90, 96, 102, 108, 132, 133, 139, 192, 198, 199, 200, 206, 207, 208, 215, 267, 273, 274, 275, 276, 278];
const TAG_BLOCKS: [u8; 278] = [63, 4, 57, 63, 57, 58, 59, 60, 61, 62, 63, 63, 57, 58, 59, 60, 61, 62, 57, 58, 59, 60, 61, 62, 1, 25, 27, 30, 0, 28, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 54, 55, 26, 29, 32, 3, 0, 1, 2, 28, 31, 57, 58, 59, 60, 61, 62, 57, 58, 59, 60, 61, 62, 57, 58, 59, 60, 61, 62, 57, 58, 59, 60, 61, 62, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 26, 29, 32, 2, 57, 58, 59, 60, 61, 62, 2, 26, 28, 31, 63, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 54, 55, 56, 29, 32, 0, 57, 58, 59, 60, 61, 62, 63, 63, 57, 58, 59, 60, 61, 62, 63, 63, 63, 57, 58, 59, 60, 61, 62, 1, 25, 26, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 54, 55, 56, 30, 31, 27, 28, 57, 58, 59, 60, 61, 62, 63, 63, 63, 25, 33];
const TAG_VALS: [u32; 278] = [1140850699, 1140850703, 1140850704, 1140850700, 1140850749, 1140850761, 1140850773, 1140850785, 1140850797, 1140850809, 1140850701, 1140850702, 1140850752, 1140850764, 1140850776, 1140850788, 1140850800, 1140850812, 1140850755, 1140850767, 1140850779, 1140850791, 1140850803, 1140850815, 1140850688, 1140850689, 1140850690, 1140850691, 1140850692, 1140850705, 1140850706, 1140850708, 1140850710, 1140850712, 1140850714, 1140850716, 1140850718, 1140850720, 1140850722, 1140850724, 1140850726, 1140850728, 1140850730, 1140850732, 1140850734, 1140850736, 1140850738, 1140850740, 1140850742, 1140850744, 1140850746, 1140850748, 1140850751, 1140850754, 1140850757, 1140850760, 1140850763, 1140850766, 1140850769, 1140850772, 1140850775, 1140850778, 1140850781, 1140850784, 1140850787, 1140850790, 1140850793, 1140850796, 1140850799, 1140850802, 1140850805, 1140850808, 1140850811, 1140850814, 1140850817, 1140850820, 1140850822, 1140850824, 1140850826, 1140850693, 1140850694, 1140850695, 1140850697, 1140850698, 1140850758, 1140850770, 1140850782, 1140850794, 1140850806, 1140850818, 1140850750, 1140850762, 1140850774, 1140850786, 1140850798, 1140850810, 1140850753, 1140850765, 1140850777, 1140850789, 1140850801, 1140850813, 1140850756, 1140850768, 1140850780, 1140850792, 1140850804, 1140850816, 1140850707, 1140850709, 1140850711, 1140850713, 1140850715, 1140850717, 1140850719, 1140850721, 1140850723, 1140850725, 1140850727, 1140850729, 1140850731, 1140850733, 1140850735, 1140850737, 1140850739, 1140850741, 1140850743, 1140850745, 1140850747, 1140850821, 1140850823, 1140850825, 1140850696, 1140850759, 1140850771, 1140850783, 1140850795, 1140850807, 1140850819, 1140850688, 1140850689, 1140850690, 1140850691, 1140850696, 1140850707, 1140850709, 1140850711, 1140850713, 1140850715, 1140850717, 1140850719, 1140850721, 1140850723, 1140850725, 1140850727, 1140850729, 1140850731, 1140850733, 1140850735, 1140850737, 1140850739, 1140850741, 1140850743, 1140850745, 1140850747, 1140850750, 1140850753, 1140850756, 1140850759, 1140850762, 1140850765, 1140850768, 1140850771, 1140850774, 1140850777, 1140850780, 1140850783, 1140850786, 1140850789, 1140850792, 1140850795, 1140850798, 1140850801, 1140850804, 1140850807, 1140850810, 1140850813, 1140850816, 1140850819, 1140850820, 1140850821, 1140850826, 1140850748, 1140850760, 1140850772, 1140850784, 1140850796, 1140850808, 1140850697, 1140850698, 1140850751, 1140850763, 1140850775, 1140850787, 1140850799, 1140850811, 1140850699, 1140850701, 1140850703, 1140850754, 1140850766, 1140850778, 1140850790, 1140850802, 1140850814, 1140850692, 1140850693, 1140850695, 1140850705, 1140850708, 1140850710, 1140850712, 1140850714, 1140850716, 1140850718, 1140850720, 1140850722, 1140850724, 1140850726, 1140850728, 1140850730, 1140850732, 1140850734, 1140850736, 1140850738, 1140850740, 1140850742, 1140850744, 1140850746, 1140850749, 1140850752, 1140850755, 1140850758, 1140850761, 1140850764, 1140850767, 1140850770, 1140850773, 1140850776, 1140850779, 1140850782, 1140850785, 1140850788, 1140850791, 1140850794, 1140850797, 1140850800, 1140850803, 1140850806, 1140850809, 1140850812, 1140850815, 1140850818, 1140850822, 1140850823, 1140850824, 1140850825, 1140850757, 1140850769, 1140850781, 1140850793, 1140850805, 1140850817, 1140850700, 1140850702, 1140850704, 1140850694, 1140850706];

#[inline(always)]
fn lift_m31(v: M31) -> QM31 {
    QM31::from_m31(v)
}

pub struct Selectors24 {
    pub high: [QM31; 64],
    pub low: [QM31; 16],
}

impl Selectors24 {
    fn expand<const N: usize>(coords: &[QM31]) -> [QM31; N] {
        let mut out = [QM31::ZERO; N];
        out[0] = QM31::ONE;
        let mut len = 1usize;
        let mut bit = 0usize;
        while bit < coords.len() {
            let x = Prepared::new(coords[bit]);
            let mut idx = len;
            while idx > 0 {
                idx -= 1;
                let parent = out[idx];
                let right = x.mul(parent);
                out[2 * idx] = parent.sub(right);
                out[2 * idx + 1] = right;
            }
            len <<= 1u32;
            bit += 1;
        }
        out
    }

    pub fn boxed_at_point(point: &[QM31; 10]) -> Box<Self> {
        let high = Self::expand::<64>(&point[..6]);
        let low = Self::expand::<16>(&point[6..]);
        Box::new(Self { high, low })
    }

    #[inline(always)]
    pub fn row(&self, row: usize) -> QM31 {
        self.high[row >> 4u32].mul(self.low[row & 15])
    }

    #[inline(never)]
    pub fn active(&self) -> QM31 {
        let mut dot = DenseDot::new();
        dot.push(self.high[63], self.low[0].add(self.low[2]).add(self.low[4]).add(self.low[6]).add(self.low[7]).add(self.low[9]));
        dot.push(self.high[3], self.low[11]);
        dot.push(self.high[29].add(self.high[32]), self.low[0].add(self.low[11]));
        dot.push(self.high[53].add(self.high[56]), self.low[0].add(self.low[12]));
        dot.push(self.high[1].add(self.high[25]).add(self.high[27]).add(self.high[30]), self.low[11].add(self.low[12]));
        let mut s_grp5 = self.high[0];
        s_grp5 = s_grp5.add(self.high[2]);
        s_grp5 = s_grp5.add(self.high[4]);
        s_grp5 = s_grp5.add(self.high[5]);
        s_grp5 = s_grp5.add(self.high[6]);
        s_grp5 = s_grp5.add(self.high[7]);
        s_grp5 = s_grp5.add(self.high[8]);
        s_grp5 = s_grp5.add(self.high[9]);
        s_grp5 = s_grp5.add(self.high[10]);
        s_grp5 = s_grp5.add(self.high[11]);
        s_grp5 = s_grp5.add(self.high[12]);
        s_grp5 = s_grp5.add(self.high[13]);
        s_grp5 = s_grp5.add(self.high[14]);
        s_grp5 = s_grp5.add(self.high[15]);
        s_grp5 = s_grp5.add(self.high[16]);
        s_grp5 = s_grp5.add(self.high[17]);
        s_grp5 = s_grp5.add(self.high[18]);
        s_grp5 = s_grp5.add(self.high[19]);
        s_grp5 = s_grp5.add(self.high[20]);
        s_grp5 = s_grp5.add(self.high[21]);
        s_grp5 = s_grp5.add(self.high[22]);
        s_grp5 = s_grp5.add(self.high[23]);
        s_grp5 = s_grp5.add(self.high[24]);
        s_grp5 = s_grp5.add(self.high[26]);
        s_grp5 = s_grp5.add(self.high[28]);
        s_grp5 = s_grp5.add(self.high[31]);
        s_grp5 = s_grp5.add(self.high[33]);
        s_grp5 = s_grp5.add(self.high[34]);
        s_grp5 = s_grp5.add(self.high[35]);
        s_grp5 = s_grp5.add(self.high[36]);
        s_grp5 = s_grp5.add(self.high[37]);
        s_grp5 = s_grp5.add(self.high[38]);
        s_grp5 = s_grp5.add(self.high[39]);
        s_grp5 = s_grp5.add(self.high[40]);
        s_grp5 = s_grp5.add(self.high[41]);
        s_grp5 = s_grp5.add(self.high[42]);
        s_grp5 = s_grp5.add(self.high[43]);
        s_grp5 = s_grp5.add(self.high[44]);
        s_grp5 = s_grp5.add(self.high[45]);
        s_grp5 = s_grp5.add(self.high[46]);
        s_grp5 = s_grp5.add(self.high[47]);
        s_grp5 = s_grp5.add(self.high[48]);
        s_grp5 = s_grp5.add(self.high[49]);
        s_grp5 = s_grp5.add(self.high[50]);
        s_grp5 = s_grp5.add(self.high[51]);
        s_grp5 = s_grp5.add(self.high[52]);
        s_grp5 = s_grp5.add(self.high[54]);
        s_grp5 = s_grp5.add(self.high[55]);
        dot.push(s_grp5, self.low[0].add(self.low[11]).add(self.low[12]));
        dot.push(self.high[57].add(self.high[58]).add(self.high[59]).add(self.high[60]).add(self.high[61]).add(self.high[62]), self.low[1].add(self.low[2]).add(self.low[5]).add(self.low[6]).add(self.low[9]).add(self.low[10]).add(self.low[13]).add(self.low[14]));
        dot.finish()
    }
}

/// Compute all 12 windowed patterns reusing the shared `powers[0..10]` table.
#[inline(never)]
fn pattern_values_windowed_24(
    z: &[QM31; POSEIDON24_WIDTH],
    lambda: QM31,
) -> [QM31; COPY_PATTERNS_24_COUNT] {
    let p_lam = Prepared::new(lambda);
    let mut powers = [QM31::ZERO; 10];
    powers[0] = lambda;
    let mut i = 1;
    while i < 10 {
        powers[i] = p_lam.mul(powers[i - 1]);
        i += 1;
    }

    let lz0 = p_lam.mul(z[0]);
    let lz1 = p_lam.mul(z[1]);
    let lz2 = p_lam.mul(z[2]);
    let lz6 = p_lam.mul(z[6]);
    let lz10 = p_lam.mul(z[10]);
    let lz22 = p_lam.mul(z[22]);

    // w2_4 = sum_{k=0..4} lam^(k+1) z[2+k]
    let mut d = DenseDot::new();
    d.push(powers[1], z[3]);
    d.push(powers[2], z[4]);
    d.push(powers[3], z[5]);
    let w2_4 = lz2.add(d.finish());

    // w2_tail = lam^5 z[6] + lam^6 z[7] + lam^7 z[8] + lam^8 z[9]
    let mut d = DenseDot::new();
    d.push(powers[4], z[6]);
    d.push(powers[5], z[7]);
    d.push(powers[6], z[8]);
    d.push(powers[7], z[9]);
    let w2_tail = d.finish();

    let t9 = powers[8].mul(z[10]);
    let w2_prefix = w2_4.add(w2_tail).add(t9);
    let w1 = p_lam.mul(z[1].add(w2_prefix));
    let w0_6 = p_lam.mul(z[0].add(p_lam.mul(z[1].add(w2_4))));
    let w0 = w0_6.add(powers[1].mul(w2_tail));

    // w10_4 = sum_{k=0..4} lam^(k+1) z[10+k]
    let mut d = DenseDot::new();
    d.push(powers[1], z[11]);
    d.push(powers[2], z[12]);
    d.push(powers[3], z[13]);
    let w10_4 = lz10.add(d.finish());

    // w10 = w10_4 + sum_{k=4..10} lam^(k+1) z[10+k]
    let mut d = DenseDot::new();
    d.push(powers[4], z[14]);
    d.push(powers[5], z[15]);
    d.push(powers[6], z[16]);
    d.push(powers[7], z[17]);
    d.push(powers[8], z[18]);
    d.push(powers[9], z[19]);
    let w10 = w10_4.add(d.finish());

    // tail4 = sum_{k=0..4} lam^(k+1) z[20+k]
    let mut d = DenseDot::new();
    d.push(powers[0], z[20]);
    d.push(powers[1], z[21]);
    d.push(powers[2], z[22]);
    d.push(powers[3], z[23]);
    let tail4 = d.finish();

    let lam20 = powers[9].square();
    let mut d = DenseDot::new();
    d.push(powers[9], w10);
    d.push(lam20, tail4);
    let full24 = w0.add(d.finish());

    [
        full24, // 0: 0..24
        w0,     // 1: 0..10
        w1,     // 2: 1..11
        w10,    // 3: 10..20
        w10_4,  // 4: 10..14
        w0_6,   // 5: 0..6
        lz0,    // 6: [0]
        lz1,    // 7: [1]
        lz2,    // 8: [2]
        lz6,    // 9: [6]
        lz10,   // 10: [10]
        lz22,   // 11: [22]
    ]
}

#[inline(always)]
fn link_weight_24(wk: u8, wl: u8, append_index: u64, variant: Variant24) -> bool {
    match wk {
        0 => true,
        1 => matches!(variant, Variant24::PrivateTransfer),
        2 => matches!(variant, Variant24::Withdrawal),
        3 => ((append_index >> u32::from(wl)) & 1) == 0,
        4 => ((append_index >> u32::from(wl)) & 1) == 1,
        _ => false,
    }
}

#[inline(never)]
fn copy_residual_24(
    p_val: [QM31; 2],
    p_wt: [QM31; 2],
    c_val: [QM31; 2],
    c_wt: [QM31; 2],
    helper: QM31,
    chi: QM31,
) -> QM31 {
    let d0 = chi.sub(p_val[0]);
    let d1 = chi.sub(p_val[1]);
    let d2 = chi.sub(c_val[0]);
    let d3 = chi.sub(c_val[1]);
    let pd = d0.mul(d1);
    let cd = d2.mul(d3);
    let pn = p_wt[0].mul(d1).add(p_wt[1].mul(d0));
    let cn = c_wt[0].mul(d3).add(c_wt[1].mul(d2));
    let unmuted = pd.mul(helper.mul(cd).add(cn)).sub(cd.mul(pn));
    pd.mul(cd).mul(unmuted)
}

#[inline(never)]
pub fn evaluate_with_selectors_24(
    openings: &[QM31; POSEIDON24_WIDTH],
    h_z: QM31,
    selectors: &Selectors24,
    lambda: QM31,
    chi: QM31,
    append_index: u64,
    variant: Variant24,
) -> CopyTerminal24 {
    let patterns = pattern_values_windowed_24(openings, lambda);
    let mut scratch = vec![QM31::ZERO; N_SCRATCH];

    let mut idx = 0usize;
    while idx < COPY_LINKS_24_COUNT {
        let link = COPY_LINKS_24[idx];
        let active = link_weight_24(link.wk, link.wl, append_index, variant);
        let ph = selectors.high[usize::from(link.p_row >> 4u32)];
        let ch = selectors.high[usize::from(link.c_row >> 4u32)];
        if active {
            let pg = usize::from(link.p_gl);
            let cg = usize::from(link.c_gl);
            scratch[pg] = scratch[pg].add(ph);
            scratch[cg] = scratch[cg].add(ch);
        }
        let ppg = N_GL + usize::from(link.p_gpl);
        let cpg = N_GL + usize::from(link.c_gpl);
        scratch[ppg] = scratch[ppg].add(ph);
        scratch[cpg] = scratch[cpg].add(ch);
        idx += 1;
    }

    let mut values = [QM31::ZERO; 4];
    let mut weights = [QM31::ZERO; 4];

    let mut g = 0usize;
    while g < 4 {
        let mut wt_acc = QM31::ZERO;
        let mut tag_acc = QM31::ZERO;
        let mut c = GL_OFFSETS[g];
        let c_end = GL_OFFSETS[g + 1];
        while c < c_end {
            let low = selectors.low[usize::from(GL_LOCALS[c])];
            wt_acc = wt_acc.add(low.mul(scratch[c]));
            let t0 = usize::from(TAG_OFFSETS[c]);
            let t1 = usize::from(TAG_OFFSETS[c + 1]);
            let mut dot = ScalarDot::new();
            let mut t = t0;
            while t < t1 {
                dot.push(selectors.high[usize::from(TAG_BLOCKS[t])], M31(TAG_VALS[t]));
                t += 1;
            }
            tag_acc = tag_acc.add(low.mul(dot.finish()));
            c += 1;
        }
        weights[g] = wt_acc;

        let mut pat_acc = tag_acc;
        let mut pc = GPL_OFFSETS[g];
        let pc_end = GPL_OFFSETS[g + 1];
        while pc < pc_end {
            let hs = scratch[N_GL + pc];
            let low = selectors.low[usize::from(GPL_LOCALS[pc])];
            let pv = patterns[usize::from(GPL_PATS[pc])];
            pat_acc = pat_acc.add(hs.mul(low).mul(pv));
            pc += 1;
        }
        values[g] = pat_acc;
        g += 1;
    }

    let active = selectors.active();
    let residual = active.mul(copy_residual_24(
        [values[0], values[1]],
        [weights[0], weights[1]],
        [values[2], values[3]],
        [weights[2], weights[3]],
        h_z,
        chi,
    ));
    CopyTerminal24 { residual, active }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CopyPairTerminal24 {
    pub residual1: QM31,
    pub residual2: QM31,
    pub active: QM31,
}

/// Evaluate two independent copy checks `(lambda1, chi1, h1_z)` and `(lambda2, chi2, h2_z)`
/// while computing selectors, link weights, tags, and pattern-selector products ONCE.
#[inline(never)]
pub fn evaluate_pair_with_selectors_24(
    openings: &[QM31; POSEIDON24_WIDTH],
    h1_z: QM31,
    h2_z: QM31,
    selectors: &Selectors24,
    lambda1: QM31,
    chi1: QM31,
    lambda2: QM31,
    chi2: QM31,
    append_index: u64,
    variant: Variant24,
) -> CopyPairTerminal24 {
    let mut scratch_raw = vec![[0u64; 5]; N_SCRATCH];
    let mut idx = 0usize;
    while idx < COPY_LINKS_24_COUNT {
        let link = COPY_LINKS_24[idx];
        let active = link_weight_24(link.wk, link.wl, append_index, variant);
        let ph = selectors.high[usize::from(link.p_row >> 4u32)].0;
        let ch = selectors.high[usize::from(link.c_row >> 4u32)].0;
        if active {
            let dst = &mut scratch_raw[usize::from(link.p_gl)];
            dst[0] += ph[0] as u64; dst[1] += ph[1] as u64; dst[2] += ph[2] as u64; dst[3] += ph[3] as u64; dst[4] += ph[4] as u64;
            let dst = &mut scratch_raw[usize::from(link.c_gl)];
            dst[0] += ch[0] as u64; dst[1] += ch[1] as u64; dst[2] += ch[2] as u64; dst[3] += ch[3] as u64; dst[4] += ch[4] as u64;
        }
        let dst = &mut scratch_raw[N_GL + usize::from(link.p_gpl)];
        dst[0] += ph[0] as u64; dst[1] += ph[1] as u64; dst[2] += ph[2] as u64; dst[3] += ph[3] as u64; dst[4] += ph[4] as u64;
        let dst = &mut scratch_raw[N_GL + usize::from(link.c_gpl)];
        dst[0] += ch[0] as u64; dst[1] += ch[1] as u64; dst[2] += ch[2] as u64; dst[3] += ch[3] as u64; dst[4] += ch[4] as u64;
        idx += 1;
    }
    let mut scratch = vec![QM31::ZERO; N_SCRATCH];
    let mut k = 0usize;
    while k < N_SCRATCH {
        let r = scratch_raw[k];
        scratch[k] = QM31([
            aspis_core::field::quintic::red1(r[0]),
            aspis_core::field::quintic::red1(r[1]),
            aspis_core::field::quintic::red1(r[2]),
            aspis_core::field::quintic::red1(r[3]),
            aspis_core::field::quintic::red1(r[4]),
        ]);
        k += 1;
    }
    drop(scratch_raw);

    let pat1 = pattern_values_windowed_24(openings, lambda1);
    let pat2 = pattern_values_windowed_24(openings, lambda2);
    let mut weights = [QM31::ZERO; 4];
    let mut values1 = [QM31::ZERO; 4];
    let mut values2 = [QM31::ZERO; 4];

    const TAG_BASE: u64 = 0x4400_0000;
    let mut g = 0usize;
    while g < 4 {
        let mut wt_dot = DenseDot::new();
        let mut tag_dot = DenseDot::new();
        let mut c = GL_OFFSETS[g];
        let c_end = GL_OFFSETS[g + 1];
        while c < c_end {
            let low = selectors.low[usize::from(GL_LOCALS[c])];
            wt_dot.push(low, scratch[c]);
            let t0 = usize::from(TAG_OFFSETS[c]);
            let t1 = usize::from(TAG_OFFSETS[c + 1]);
            let (mut sh0, mut sh1, mut sh2, mut sh3, mut sh4) = (0u64, 0u64, 0u64, 0u64, 0u64);
            let (mut sd0, mut sd1, mut sd2, mut sd3, mut sd4) = (0u64, 0u64, 0u64, 0u64, 0u64);
            let mut t = t0;
            while t < t1 {
                let h = selectors.high[usize::from(TAG_BLOCKS[t])].0;
                let d = (TAG_VALS[t] - 0x4400_0000) as u64;
                let h0 = h[0] as u64; sh0 += h0; sd0 += h0 * d;
                let h1 = h[1] as u64; sh1 += h1; sd1 += h1 * d;
                let h2 = h[2] as u64; sh2 += h2; sd2 += h2 * d;
                let h3 = h[3] as u64; sh3 += h3; sd3 += h3 * d;
                let h4 = h[4] as u64; sh4 += h4; sd4 += h4 * d;
                t += 1;
            }
            let tag_sum = QM31([
                red_u64(fold_m31(sh0) * TAG_BASE + sd0),
                red_u64(fold_m31(sh1) * TAG_BASE + sd1),
                red_u64(fold_m31(sh2) * TAG_BASE + sd2),
                red_u64(fold_m31(sh3) * TAG_BASE + sd3),
                red_u64(fold_m31(sh4) * TAG_BASE + sd4),
            ]);
            tag_dot.push(low, tag_sum);
            c += 1;
        }
        weights[g] = wt_dot.finish();
        let tag_acc = tag_dot.finish();

        let mut pat_sel = [[0u64; 5]; COPY_PATTERNS_24_COUNT];
        let mut pat_mask = 0u16;
        let mut pc = GPL_OFFSETS[g];
        let pc_end = GPL_OFFSETS[g + 1];
        while pc < pc_end {
            let hs = scratch[N_GL + pc];
            let low = selectors.low[usize::from(GPL_LOCALS[pc])];
            let p_idx = usize::from(GPL_PATS[pc]);
            let r = hs.mul_raw(low);
            pat_sel[p_idx][0] += r[0];
            pat_sel[p_idx][1] += r[1];
            pat_sel[p_idx][2] += r[2];
            pat_sel[p_idx][3] += r[3];
            pat_sel[p_idx][4] += r[4];
            pat_mask |= 1u16 << (p_idx as u32);
            pc += 1;
        }
        let mut d1 = DenseDot::new();
        let mut d2 = DenseDot::new();
        let mut p_idx = 0usize;
        while p_idx < COPY_PATTERNS_24_COUNT {
            if (pat_mask >> (p_idx as u32)) & 1 != 0 {
                let r = pat_sel[p_idx];
                let s = QM31([
                    aspis_core::field::quintic::red1(r[0]),
                    aspis_core::field::quintic::red1(r[1]),
                    aspis_core::field::quintic::red1(r[2]),
                    aspis_core::field::quintic::red1(r[3]),
                    aspis_core::field::quintic::red1(r[4]),
                ]);
                d1.push(s, pat1[p_idx]);
                d2.push(s, pat2[p_idx]);
            }
            p_idx += 1;
        }
        values1[g] = tag_acc.add(d1.finish());
        values2[g] = tag_acc.add(d2.finish());
        g += 1;
    }

    let active = selectors.active();
    let residual1 = active.mul(copy_residual_24(
        [values1[0], values1[1]],
        [weights[0], weights[1]],
        [values1[2], values1[3]],
        [weights[2], weights[3]],
        h1_z,
        chi1,
    ));
    let residual2 = active.mul(copy_residual_24(
        [values2[0], values2[1]],
        [weights[0], weights[1]],
        [values2[2], values2[3]],
        [weights[2], weights[3]],
        h2_z,
        chi2,
    ));
    CopyPairTerminal24 {
        residual1,
        residual2,
        active,
    }
}

#[cfg(not(target_os = "solana"))]
pub fn evaluate_literal_24(
    openings: &[QM31; POSEIDON24_WIDTH],
    h_z: QM31,
    selectors: &Selectors24,
    lambda: QM31,
    chi: QM31,
    append_index: u64,
    variant: Variant24,
) -> CopyTerminal24 {
    let patterns = pattern_values_windowed_24(openings, lambda);
    let mut p_val = [QM31::ZERO; 2];
    let mut p_wt = [QM31::ZERO; 2];
    let mut c_val = [QM31::ZERO; 2];
    let mut c_wt = [QM31::ZERO; 2];
    for link in COPY_LINKS_24 {
        let act = link_weight_24(link.wk, link.wl, append_index, variant);
        let ps = selectors.row(usize::from(link.p_row));
        let cs = selectors.row(usize::from(link.c_row));
        let pslot = usize::from(link.p_slot);
        let cslot = usize::from(link.c_slot);
        p_val[pslot] = p_val[pslot].add(
            ps.mul(lift_m31(M31(link.tag)).add(patterns[usize::from(link.p_pat)])),
        );
        c_val[cslot] = c_val[cslot].add(
            cs.mul(lift_m31(M31(link.tag)).add(patterns[usize::from(link.c_pat)])),
        );
        if act {
            p_wt[pslot] = p_wt[pslot].add(ps);
            c_wt[cslot] = c_wt[cslot].add(cs);
        }
    }
    let active = selectors.active();
    CopyTerminal24 {
        residual: active.mul(copy_residual_24(p_val, p_wt, c_val, c_wt, h_z, chi)),
        active,
    }
}

/// Host-side F-valued copy helper column `H` (1,024 entries; nonzero on active copy rows).
#[cfg(not(target_os = "solana"))]
pub fn build_copy_helper_f5w24(
    trace_state: &[Vec<M31>; POSEIDON24_WIDTH],
    append_index: u64,
    variant: Variant24,
    lambda: QM31,
    chi: QM31,
) -> [QM31; 1024] {
    fn slice_sum(
        trace_state: &[Vec<M31>; 24],
        powers: &[QM31; 24],
        row: usize,
        start: usize,
        len: usize,
    ) -> QM31 {
        let mut acc = QM31::ZERO;
        let mut k = 0usize;
        while k < len {
            acc = acc.add(powers[k].mul_m31(trace_state[start + k][row]));
            k += 1;
        }
        acc
    }

    let mut powers = [QM31::ZERO; 24];
    let mut p = lambda;
    let mut i = 0usize;
    while i < 24 {
        powers[i] = p;
        p = p.mul(lambda);
        i += 1;
    }

    let mut helper = [QM31::ZERO; 1024];
    let mut idx = 0usize;
    while idx < COPY_LINKS_24_COUNT {
        let link = COPY_LINKS_24[idx];
        if link_weight_24(link.wk, link.wl, append_index, variant) {
            let tag = QM31::from_m31(M31(link.tag));
            let prow = usize::from(link.p_row);
            let crow = usize::from(link.c_row);
            let p_pat_val = match link.p_pat {
                0 => slice_sum(trace_state, &powers, prow, 0, 24),
                1 => slice_sum(trace_state, &powers, prow, 0, 10),
                2 => slice_sum(trace_state, &powers, prow, 1, 10),
                3 => slice_sum(trace_state, &powers, prow, 10, 10),
                4 => slice_sum(trace_state, &powers, prow, 10, 4),
                5 => slice_sum(trace_state, &powers, prow, 0, 6),
                6 => powers[0].mul_m31(trace_state[0][prow]),
                7 => powers[0].mul_m31(trace_state[1][prow]),
                8 => powers[0].mul_m31(trace_state[2][prow]),
                9 => powers[0].mul_m31(trace_state[6][prow]),
                10 => powers[0].mul_m31(trace_state[10][prow]),
                11 => powers[0].mul_m31(trace_state[22][prow]),
                _ => QM31::ZERO,
            };
            let c_pat_val = match link.c_pat {
                0 => slice_sum(trace_state, &powers, crow, 0, 24),
                1 => slice_sum(trace_state, &powers, crow, 0, 10),
                2 => slice_sum(trace_state, &powers, crow, 1, 10),
                3 => slice_sum(trace_state, &powers, crow, 10, 10),
                4 => slice_sum(trace_state, &powers, crow, 10, 4),
                5 => slice_sum(trace_state, &powers, crow, 0, 6),
                6 => powers[0].mul_m31(trace_state[0][crow]),
                7 => powers[0].mul_m31(trace_state[1][crow]),
                8 => powers[0].mul_m31(trace_state[2][crow]),
                9 => powers[0].mul_m31(trace_state[6][crow]),
                10 => powers[0].mul_m31(trace_state[10][crow]),
                11 => powers[0].mul_m31(trace_state[22][crow]),
                _ => QM31::ZERO,
            };
            let p_ep = tag.add(p_pat_val);
            let c_ep = tag.add(c_pat_val);
            debug_assert_eq!(
                p_ep, c_ep,
                "copy link {} mismatch: p=({},{}) c=({},{})",
                link.tag - 0x4400_0000, prow, link.p_pat, crow, link.c_pat
            );
            let pd = chi.sub(p_ep);
            let cd = chi.sub(c_ep);
            if pd != QM31::ZERO {
                helper[prow] = helper[prow].add(pd.try_inv().unwrap());
            }
            if cd != QM31::ZERO {
                helper[crow] = helper[crow].sub(cd.try_inv().unwrap());
            }
        }
        idx += 1;
    }
    helper
}
