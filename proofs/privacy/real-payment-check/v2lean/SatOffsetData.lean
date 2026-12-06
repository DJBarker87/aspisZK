import SatReadbackCore

namespace PTOP.Satisfier.OffsetCertificate
open PTOP.Satisfier.Readback
set_option maxHeartbeats 800000

theorem offset0 : 112032490+1051521018 = 1163553508+0 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 0 0 1 0 (-1) :=
    balance_step 0 0 0 0 0 0 1 0 (0) (-1) h1 (by decide)
  have h3 : Balance 0 1 2 0 (-1) :=
    balance_step 0 0 1 0 0 1 0 0 (-1) (-1) h2 (by decide)
  have h4 : Balance 0 3 4 0 (-1) :=
    balance_step 0 1 2 0 0 1 0 0 (-1) (-1) h3 (by decide)
  have h5 : Balance 0 7 8 0 (-1) :=
    balance_step 0 3 4 0 0 1 0 0 (-1) (-1) h4 (by decide)
  have h6 : Balance 1 15 17 0 (-1) :=
    balance_step 0 7 8 0 1 1 1 0 (-1) (-1) h5 (by decide)
  have h7 : Balance 3 31 34 0 (0) :=
    balance_step 1 15 17 0 1 1 0 0 (-1) (0) h6 (by decide)
  have h8 : Balance 6 62 69 0 (-1) :=
    balance_step 3 31 34 0 0 0 1 0 (0) (-1) h7 (by decide)
  have h9 : Balance 13 125 138 0 (0) :=
    balance_step 6 62 69 0 1 1 0 0 (-1) (0) h8 (by decide)
  have h10 : Balance 26 250 277 0 (-1) :=
    balance_step 13 125 138 0 0 0 1 0 (0) (-1) h9 (by decide)
  have h11 : Balance 53 501 554 0 (0) :=
    balance_step 26 250 277 0 1 1 0 0 (-1) (0) h10 (by decide)
  have h12 : Balance 106 1002 1109 0 (-1) :=
    balance_step 53 501 554 0 0 0 1 0 (0) (-1) h11 (by decide)
  have h13 : Balance 213 2005 2219 0 (-1) :=
    balance_step 106 1002 1109 0 1 1 1 0 (-1) (-1) h12 (by decide)
  have h14 : Balance 427 4011 4438 0 (0) :=
    balance_step 213 2005 2219 0 1 1 0 0 (-1) (0) h13 (by decide)
  have h15 : Balance 854 8022 8877 0 (-1) :=
    balance_step 427 4011 4438 0 0 0 1 0 (0) (-1) h14 (by decide)
  have h16 : Balance 1709 16044 17754 0 (-1) :=
    balance_step 854 8022 8877 0 1 0 0 0 (-1) (-1) h15 (by decide)
  have h17 : Balance 3418 32089 35508 0 (-1) :=
    balance_step 1709 16044 17754 0 0 1 0 0 (-1) (-1) h16 (by decide)
  have h18 : Balance 6837 64179 71017 0 (-1) :=
    balance_step 3418 32089 35508 0 1 1 1 0 (-1) (-1) h17 (by decide)
  have h19 : Balance 13675 128359 142035 0 (-1) :=
    balance_step 6837 64179 71017 0 1 1 1 0 (-1) (-1) h18 (by decide)
  have h20 : Balance 27351 256718 284070 0 (-1) :=
    balance_step 13675 128359 142035 0 1 0 0 0 (-1) (-1) h19 (by decide)
  have h21 : Balance 54703 513437 568141 0 (-1) :=
    balance_step 27351 256718 284070 0 1 1 1 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 109406 1026875 1136282 0 (-1) :=
    balance_step 54703 513437 568141 0 0 1 0 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 218813 2053751 2272565 0 (-1) :=
    balance_step 109406 1026875 1136282 0 1 1 1 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 437626 4107503 4545130 0 (-1) :=
    balance_step 218813 2053751 2272565 0 0 1 0 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 875253 8215007 9090261 0 (-1) :=
    balance_step 437626 4107503 4545130 0 1 1 1 0 (-1) (-1) h24 (by decide)
  have h26 : Balance 1750507 16430015 18180523 0 (-1) :=
    balance_step 875253 8215007 9090261 0 1 1 1 0 (-1) (-1) h25 (by decide)
  have h27 : Balance 3501015 32860031 36361047 0 (-1) :=
    balance_step 1750507 16430015 18180523 0 1 1 1 0 (-1) (-1) h26 (by decide)
  have h28 : Balance 7002030 65720063 72722094 0 (-1) :=
    balance_step 3501015 32860031 36361047 0 0 1 0 0 (-1) (-1) h27 (by decide)
  have h29 : Balance 14004061 131440127 145444188 0 (0) :=
    balance_step 7002030 65720063 72722094 0 1 1 0 0 (-1) (0) h28 (by decide)
  have h30 : Balance 28008122 262880254 290888377 0 (-1) :=
    balance_step 14004061 131440127 145444188 0 0 0 1 0 (0) (-1) h29 (by decide)
  have h31 : Balance 56016245 525760509 581776754 0 (0) :=
    balance_step 28008122 262880254 290888377 0 1 1 0 0 (-1) (0) h30 (by decide)
  have h32 : Balance 112032490 1051521018 1163553508 0 (0) :=
    balance_step 56016245 525760509 581776754 0 0 0 0 0 (0) (0) h31 (by decide)
  exact h32
theorem offset1 : 163202459+1051521018 = 1214723477+0 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 0 0 1 0 (-1) :=
    balance_step 0 0 0 0 0 0 1 0 (0) (-1) h1 (by decide)
  have h3 : Balance 0 1 2 0 (-1) :=
    balance_step 0 0 1 0 0 1 0 0 (-1) (-1) h2 (by decide)
  have h4 : Balance 0 3 4 0 (-1) :=
    balance_step 0 1 2 0 0 1 0 0 (-1) (-1) h3 (by decide)
  have h5 : Balance 1 7 9 0 (-1) :=
    balance_step 0 3 4 0 1 1 1 0 (-1) (-1) h4 (by decide)
  have h6 : Balance 2 15 18 0 (-1) :=
    balance_step 1 7 9 0 0 1 0 0 (-1) (-1) h5 (by decide)
  have h7 : Balance 4 31 36 0 (-1) :=
    balance_step 2 15 18 0 0 1 0 0 (-1) (-1) h6 (by decide)
  have h8 : Balance 9 62 72 0 (-1) :=
    balance_step 4 31 36 0 1 0 0 0 (-1) (-1) h7 (by decide)
  have h9 : Balance 19 125 144 0 (0) :=
    balance_step 9 62 72 0 1 1 0 0 (-1) (0) h8 (by decide)
  have h10 : Balance 38 250 289 0 (-1) :=
    balance_step 19 125 144 0 0 0 1 0 (0) (-1) h9 (by decide)
  have h11 : Balance 77 501 579 0 (-1) :=
    balance_step 38 250 289 0 1 1 1 0 (-1) (-1) h10 (by decide)
  have h12 : Balance 155 1002 1158 0 (-1) :=
    balance_step 77 501 579 0 1 0 0 0 (-1) (-1) h11 (by decide)
  have h13 : Balance 311 2005 2316 0 (0) :=
    balance_step 155 1002 1158 0 1 1 0 0 (-1) (0) h12 (by decide)
  have h14 : Balance 622 4011 4633 0 (0) :=
    balance_step 311 2005 2316 0 0 1 1 0 (0) (0) h13 (by decide)
  have h15 : Balance 1245 8022 9267 0 (0) :=
    balance_step 622 4011 4633 0 1 0 1 0 (0) (0) h14 (by decide)
  have h16 : Balance 2490 16044 18535 0 (-1) :=
    balance_step 1245 8022 9267 0 0 0 1 0 (0) (-1) h15 (by decide)
  have h17 : Balance 4980 32089 37070 0 (-1) :=
    balance_step 2490 16044 18535 0 0 1 0 0 (-1) (-1) h16 (by decide)
  have h18 : Balance 9961 64179 74140 0 (0) :=
    balance_step 4980 32089 37070 0 1 1 0 0 (-1) (0) h17 (by decide)
  have h19 : Balance 19922 128359 148281 0 (0) :=
    balance_step 9961 64179 74140 0 0 1 1 0 (0) (0) h18 (by decide)
  have h20 : Balance 39844 256718 296563 0 (-1) :=
    balance_step 19922 128359 148281 0 0 0 1 0 (0) (-1) h19 (by decide)
  have h21 : Balance 79688 513437 593126 0 (-1) :=
    balance_step 39844 256718 296563 0 0 1 0 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 159377 1026875 1186253 0 (-1) :=
    balance_step 79688 513437 593126 0 1 1 1 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 318754 2053751 2372506 0 (-1) :=
    balance_step 159377 1026875 1186253 0 0 1 0 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 637509 4107503 4745013 0 (-1) :=
    balance_step 318754 2053751 2372506 0 1 1 1 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 1275019 8215007 9490027 0 (-1) :=
    balance_step 637509 4107503 4745013 0 1 1 1 0 (-1) (-1) h24 (by decide)
  have h26 : Balance 2550038 16430015 18980054 0 (-1) :=
    balance_step 1275019 8215007 9490027 0 0 1 0 0 (-1) (-1) h25 (by decide)
  have h27 : Balance 5100076 32860031 37960108 0 (-1) :=
    balance_step 2550038 16430015 18980054 0 0 1 0 0 (-1) (-1) h26 (by decide)
  have h28 : Balance 10200153 65720063 75920217 0 (-1) :=
    balance_step 5100076 32860031 37960108 0 1 1 1 0 (-1) (-1) h27 (by decide)
  have h29 : Balance 20400307 131440127 151840434 0 (0) :=
    balance_step 10200153 65720063 75920217 0 1 1 0 0 (-1) (0) h28 (by decide)
  have h30 : Balance 40800614 262880254 303680869 0 (-1) :=
    balance_step 20400307 131440127 151840434 0 0 0 1 0 (0) (-1) h29 (by decide)
  have h31 : Balance 81601229 525760509 607361738 0 (0) :=
    balance_step 40800614 262880254 303680869 0 1 1 0 0 (-1) (0) h30 (by decide)
  have h32 : Balance 163202459 1051521018 1214723477 0 (0) :=
    balance_step 81601229 525760509 607361738 0 1 0 1 0 (0) (0) h31 (by decide)
  exact h32
theorem offset2 : 228521044+1051521018 = 1280042062+0 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 0 0 1 0 (-1) :=
    balance_step 0 0 0 0 0 0 1 0 (0) (-1) h1 (by decide)
  have h3 : Balance 0 1 2 0 (-1) :=
    balance_step 0 0 1 0 0 1 0 0 (-1) (-1) h2 (by decide)
  have h4 : Balance 0 3 4 0 (-1) :=
    balance_step 0 1 2 0 0 1 0 0 (-1) (-1) h3 (by decide)
  have h5 : Balance 1 7 9 0 (-1) :=
    balance_step 0 3 4 0 1 1 1 0 (-1) (-1) h4 (by decide)
  have h6 : Balance 3 15 19 0 (-1) :=
    balance_step 1 7 9 0 1 1 1 0 (-1) (-1) h5 (by decide)
  have h7 : Balance 6 31 38 0 (-1) :=
    balance_step 3 15 19 0 0 1 0 0 (-1) (-1) h6 (by decide)
  have h8 : Balance 13 62 76 0 (-1) :=
    balance_step 6 31 38 0 1 0 0 0 (-1) (-1) h7 (by decide)
  have h9 : Balance 27 125 152 0 (0) :=
    balance_step 13 62 76 0 1 1 0 0 (-1) (0) h8 (by decide)
  have h10 : Balance 54 250 305 0 (-1) :=
    balance_step 27 125 152 0 0 0 1 0 (0) (-1) h9 (by decide)
  have h11 : Balance 108 501 610 0 (-1) :=
    balance_step 54 250 305 0 0 1 0 0 (-1) (-1) h10 (by decide)
  have h12 : Balance 217 1002 1220 0 (-1) :=
    balance_step 108 501 610 0 1 0 0 0 (-1) (-1) h11 (by decide)
  have h13 : Balance 435 2005 2441 0 (-1) :=
    balance_step 217 1002 1220 0 1 1 1 0 (-1) (-1) h12 (by decide)
  have h14 : Balance 871 4011 4882 0 (0) :=
    balance_step 435 2005 2441 0 1 1 0 0 (-1) (0) h13 (by decide)
  have h15 : Balance 1743 8022 9765 0 (0) :=
    balance_step 871 4011 4882 0 1 0 1 0 (0) (0) h14 (by decide)
  have h16 : Balance 3486 16044 19531 0 (-1) :=
    balance_step 1743 8022 9765 0 0 0 1 0 (0) (-1) h15 (by decide)
  have h17 : Balance 6973 32089 39063 0 (-1) :=
    balance_step 3486 16044 19531 0 1 1 1 0 (-1) (-1) h16 (by decide)
  have h18 : Balance 13947 64179 78127 0 (-1) :=
    balance_step 6973 32089 39063 0 1 1 1 0 (-1) (-1) h17 (by decide)
  have h19 : Balance 27895 128359 156255 0 (-1) :=
    balance_step 13947 64179 78127 0 1 1 1 0 (-1) (-1) h18 (by decide)
  have h20 : Balance 55791 256718 312510 0 (-1) :=
    balance_step 27895 128359 156255 0 1 0 0 0 (-1) (-1) h19 (by decide)
  have h21 : Balance 111582 513437 625020 0 (-1) :=
    balance_step 55791 256718 312510 0 0 1 0 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 223165 1026875 1250041 0 (-1) :=
    balance_step 111582 513437 625020 0 1 1 1 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 446330 2053751 2500082 0 (-1) :=
    balance_step 223165 1026875 1250041 0 0 1 0 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 892660 4107503 5000164 0 (-1) :=
    balance_step 446330 2053751 2500082 0 0 1 0 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 1785320 8215007 10000328 0 (-1) :=
    balance_step 892660 4107503 5000164 0 0 1 0 0 (-1) (-1) h24 (by decide)
  have h26 : Balance 3570641 16430015 20000657 0 (-1) :=
    balance_step 1785320 8215007 10000328 0 1 1 1 0 (-1) (-1) h25 (by decide)
  have h27 : Balance 7141282 32860031 40001314 0 (-1) :=
    balance_step 3570641 16430015 20000657 0 0 1 0 0 (-1) (-1) h26 (by decide)
  have h28 : Balance 14282565 65720063 80002628 0 (0) :=
    balance_step 7141282 32860031 40001314 0 1 1 0 0 (-1) (0) h27 (by decide)
  have h29 : Balance 28565130 131440127 160005257 0 (0) :=
    balance_step 14282565 65720063 80002628 0 0 1 1 0 (0) (0) h28 (by decide)
  have h30 : Balance 57130261 262880254 320010515 0 (0) :=
    balance_step 28565130 131440127 160005257 0 1 0 1 0 (0) (0) h29 (by decide)
  have h31 : Balance 114260522 525760509 640021031 0 (0) :=
    balance_step 57130261 262880254 320010515 0 0 1 1 0 (0) (0) h30 (by decide)
  have h32 : Balance 228521044 1051521018 1280042062 0 (0) :=
    balance_step 114260522 525760509 640021031 0 0 0 0 0 (0) (0) h31 (by decide)
  exact h32
theorem offset3 : 248459395+1051521018 = 1299980413+0 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 0 0 1 0 (-1) :=
    balance_step 0 0 0 0 0 0 1 0 (0) (-1) h1 (by decide)
  have h3 : Balance 0 1 2 0 (-1) :=
    balance_step 0 0 1 0 0 1 0 0 (-1) (-1) h2 (by decide)
  have h4 : Balance 0 3 4 0 (-1) :=
    balance_step 0 1 2 0 0 1 0 0 (-1) (-1) h3 (by decide)
  have h5 : Balance 1 7 9 0 (-1) :=
    balance_step 0 3 4 0 1 1 1 0 (-1) (-1) h4 (by decide)
  have h6 : Balance 3 15 19 0 (-1) :=
    balance_step 1 7 9 0 1 1 1 0 (-1) (-1) h5 (by decide)
  have h7 : Balance 7 31 38 0 (0) :=
    balance_step 3 15 19 0 1 1 0 0 (-1) (0) h6 (by decide)
  have h8 : Balance 14 62 77 0 (-1) :=
    balance_step 7 31 38 0 0 0 1 0 (0) (-1) h7 (by decide)
  have h9 : Balance 29 125 154 0 (0) :=
    balance_step 14 62 77 0 1 1 0 0 (-1) (0) h8 (by decide)
  have h10 : Balance 59 250 309 0 (0) :=
    balance_step 29 125 154 0 1 0 1 0 (0) (0) h9 (by decide)
  have h11 : Balance 118 501 619 0 (0) :=
    balance_step 59 250 309 0 0 1 1 0 (0) (0) h10 (by decide)
  have h12 : Balance 236 1002 1239 0 (-1) :=
    balance_step 118 501 619 0 0 0 1 0 (0) (-1) h11 (by decide)
  have h13 : Balance 473 2005 2479 0 (-1) :=
    balance_step 236 1002 1239 0 1 1 1 0 (-1) (-1) h12 (by decide)
  have h14 : Balance 947 4011 4959 0 (-1) :=
    balance_step 473 2005 2479 0 1 1 1 0 (-1) (-1) h13 (by decide)
  have h15 : Balance 1895 8022 9918 0 (-1) :=
    balance_step 947 4011 4959 0 1 0 0 0 (-1) (-1) h14 (by decide)
  have h16 : Balance 3791 16044 19836 0 (-1) :=
    balance_step 1895 8022 9918 0 1 0 0 0 (-1) (-1) h15 (by decide)
  have h17 : Balance 7582 32089 39672 0 (-1) :=
    balance_step 3791 16044 19836 0 0 1 0 0 (-1) (-1) h16 (by decide)
  have h18 : Balance 15164 64179 79344 0 (-1) :=
    balance_step 7582 32089 39672 0 0 1 0 0 (-1) (-1) h17 (by decide)
  have h19 : Balance 30329 128359 158689 0 (-1) :=
    balance_step 15164 64179 79344 0 1 1 1 0 (-1) (-1) h18 (by decide)
  have h20 : Balance 60659 256718 317378 0 (-1) :=
    balance_step 30329 128359 158689 0 1 0 0 0 (-1) (-1) h19 (by decide)
  have h21 : Balance 121318 513437 634756 0 (-1) :=
    balance_step 60659 256718 317378 0 0 1 0 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 242636 1026875 1269512 0 (-1) :=
    balance_step 121318 513437 634756 0 0 1 0 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 485272 2053751 2539024 0 (-1) :=
    balance_step 242636 1026875 1269512 0 0 1 0 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 970544 4107503 5078048 0 (-1) :=
    balance_step 485272 2053751 2539024 0 0 1 0 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 1941089 8215007 10156096 0 (0) :=
    balance_step 970544 4107503 5078048 0 1 1 0 0 (-1) (0) h24 (by decide)
  have h26 : Balance 3882178 16430015 20312193 0 (0) :=
    balance_step 1941089 8215007 10156096 0 0 1 1 0 (0) (0) h25 (by decide)
  have h27 : Balance 7764356 32860031 40624387 0 (0) :=
    balance_step 3882178 16430015 20312193 0 0 1 1 0 (0) (0) h26 (by decide)
  have h28 : Balance 15528712 65720063 81248775 0 (0) :=
    balance_step 7764356 32860031 40624387 0 0 1 1 0 (0) (0) h27 (by decide)
  have h29 : Balance 31057424 131440127 162497551 0 (0) :=
    balance_step 15528712 65720063 81248775 0 0 1 1 0 (0) (0) h28 (by decide)
  have h30 : Balance 62114848 262880254 324995103 0 (-1) :=
    balance_step 31057424 131440127 162497551 0 0 0 1 0 (0) (-1) h29 (by decide)
  have h31 : Balance 124229697 525760509 649990206 0 (0) :=
    balance_step 62114848 262880254 324995103 0 1 1 0 0 (-1) (0) h30 (by decide)
  have h32 : Balance 248459395 1051521018 1299980413 0 (0) :=
    balance_step 124229697 525760509 649990206 0 1 0 1 0 (0) (0) h31 (by decide)
  exact h32
theorem offset4 : 346725128+1051521018 = 1398246146+0 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 0 0 1 0 (-1) :=
    balance_step 0 0 0 0 0 0 1 0 (0) (-1) h1 (by decide)
  have h3 : Balance 0 1 2 0 (-1) :=
    balance_step 0 0 1 0 0 1 0 0 (-1) (-1) h2 (by decide)
  have h4 : Balance 1 3 5 0 (-1) :=
    balance_step 0 1 2 0 1 1 1 0 (-1) (-1) h3 (by decide)
  have h5 : Balance 2 7 10 0 (-1) :=
    balance_step 1 3 5 0 0 1 0 0 (-1) (-1) h4 (by decide)
  have h6 : Balance 5 15 20 0 (0) :=
    balance_step 2 7 10 0 1 1 0 0 (-1) (0) h5 (by decide)
  have h7 : Balance 10 31 41 0 (0) :=
    balance_step 5 15 20 0 0 1 1 0 (0) (0) h6 (by decide)
  have h8 : Balance 20 62 83 0 (-1) :=
    balance_step 10 31 41 0 0 0 1 0 (0) (-1) h7 (by decide)
  have h9 : Balance 41 125 166 0 (0) :=
    balance_step 20 62 83 0 1 1 0 0 (-1) (0) h8 (by decide)
  have h10 : Balance 82 250 333 0 (-1) :=
    balance_step 41 125 166 0 0 0 1 0 (0) (-1) h9 (by decide)
  have h11 : Balance 165 501 666 0 (0) :=
    balance_step 82 250 333 0 1 1 0 0 (-1) (0) h10 (by decide)
  have h12 : Balance 330 1002 1333 0 (-1) :=
    balance_step 165 501 666 0 0 0 1 0 (0) (-1) h11 (by decide)
  have h13 : Balance 661 2005 2666 0 (0) :=
    balance_step 330 1002 1333 0 1 1 0 0 (-1) (0) h12 (by decide)
  have h14 : Balance 1322 4011 5333 0 (0) :=
    balance_step 661 2005 2666 0 0 1 1 0 (0) (0) h13 (by decide)
  have h15 : Balance 2645 8022 10667 0 (0) :=
    balance_step 1322 4011 5333 0 1 0 1 0 (0) (0) h14 (by decide)
  have h16 : Balance 5290 16044 21335 0 (-1) :=
    balance_step 2645 8022 10667 0 0 0 1 0 (0) (-1) h15 (by decide)
  have h17 : Balance 10581 32089 42671 0 (-1) :=
    balance_step 5290 16044 21335 0 1 1 1 0 (-1) (-1) h16 (by decide)
  have h18 : Balance 21162 64179 85342 0 (-1) :=
    balance_step 10581 32089 42671 0 0 1 0 0 (-1) (-1) h17 (by decide)
  have h19 : Balance 42324 128359 170684 0 (-1) :=
    balance_step 21162 64179 85342 0 0 1 0 0 (-1) (-1) h18 (by decide)
  have h20 : Balance 84649 256718 341368 0 (-1) :=
    balance_step 42324 128359 170684 0 1 0 0 0 (-1) (-1) h19 (by decide)
  have h21 : Balance 169299 513437 682737 0 (-1) :=
    balance_step 84649 256718 341368 0 1 1 1 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 338598 1026875 1365474 0 (-1) :=
    balance_step 169299 513437 682737 0 0 1 0 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 677197 2053751 2730949 0 (-1) :=
    balance_step 338598 1026875 1365474 0 1 1 1 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 1354395 4107503 5461899 0 (-1) :=
    balance_step 677197 2053751 2730949 0 1 1 1 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 2708790 8215007 10923798 0 (-1) :=
    balance_step 1354395 4107503 5461899 0 0 1 0 0 (-1) (-1) h24 (by decide)
  have h26 : Balance 5417580 16430015 21847596 0 (-1) :=
    balance_step 2708790 8215007 10923798 0 0 1 0 0 (-1) (-1) h25 (by decide)
  have h27 : Balance 10835160 32860031 43695192 0 (-1) :=
    balance_step 5417580 16430015 21847596 0 0 1 0 0 (-1) (-1) h26 (by decide)
  have h28 : Balance 21670320 65720063 87390384 0 (-1) :=
    balance_step 10835160 32860031 43695192 0 0 1 0 0 (-1) (-1) h27 (by decide)
  have h29 : Balance 43340641 131440127 174780768 0 (0) :=
    balance_step 21670320 65720063 87390384 0 1 1 0 0 (-1) (0) h28 (by decide)
  have h30 : Balance 86681282 262880254 349561536 0 (0) :=
    balance_step 43340641 131440127 174780768 0 0 0 0 0 (0) (0) h29 (by decide)
  have h31 : Balance 173362564 525760509 699123073 0 (0) :=
    balance_step 86681282 262880254 349561536 0 0 1 1 0 (0) (0) h30 (by decide)
  have h32 : Balance 346725128 1051521018 1398246146 0 (0) :=
    balance_step 173362564 525760509 699123073 0 0 0 0 0 (0) (0) h31 (by decide)
  exact h32
theorem offset5 : 592157201+1051521018 = 1643678219+0 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 0 0 1 0 (-1) :=
    balance_step 0 0 0 0 0 0 1 0 (0) (-1) h1 (by decide)
  have h3 : Balance 1 1 3 0 (-1) :=
    balance_step 0 0 1 0 1 1 1 0 (-1) (-1) h2 (by decide)
  have h4 : Balance 2 3 6 0 (-1) :=
    balance_step 1 1 3 0 0 1 0 0 (-1) (-1) h3 (by decide)
  have h5 : Balance 4 7 12 0 (-1) :=
    balance_step 2 3 6 0 0 1 0 0 (-1) (-1) h4 (by decide)
  have h6 : Balance 8 15 24 0 (-1) :=
    balance_step 4 7 12 0 0 1 0 0 (-1) (-1) h5 (by decide)
  have h7 : Balance 17 31 48 0 (0) :=
    balance_step 8 15 24 0 1 1 0 0 (-1) (0) h6 (by decide)
  have h8 : Balance 35 62 97 0 (0) :=
    balance_step 17 31 48 0 1 0 1 0 (0) (0) h7 (by decide)
  have h9 : Balance 70 125 195 0 (0) :=
    balance_step 35 62 97 0 0 1 1 0 (0) (0) h8 (by decide)
  have h10 : Balance 141 250 391 0 (0) :=
    balance_step 70 125 195 0 1 0 1 0 (0) (0) h9 (by decide)
  have h11 : Balance 282 501 783 0 (0) :=
    balance_step 141 250 391 0 0 1 1 0 (0) (0) h10 (by decide)
  have h12 : Balance 564 1002 1567 0 (-1) :=
    balance_step 282 501 783 0 0 0 1 0 (0) (-1) h11 (by decide)
  have h13 : Balance 1129 2005 3135 0 (-1) :=
    balance_step 564 1002 1567 0 1 1 1 0 (-1) (-1) h12 (by decide)
  have h14 : Balance 2258 4011 6270 0 (-1) :=
    balance_step 1129 2005 3135 0 0 1 0 0 (-1) (-1) h13 (by decide)
  have h15 : Balance 4517 8022 12540 0 (-1) :=
    balance_step 2258 4011 6270 0 1 0 0 0 (-1) (-1) h14 (by decide)
  have h16 : Balance 9035 16044 25080 0 (-1) :=
    balance_step 4517 8022 12540 0 1 0 0 0 (-1) (-1) h15 (by decide)
  have h17 : Balance 18071 32089 50161 0 (-1) :=
    balance_step 9035 16044 25080 0 1 1 1 0 (-1) (-1) h16 (by decide)
  have h18 : Balance 36142 64179 100322 0 (-1) :=
    balance_step 18071 32089 50161 0 0 1 0 0 (-1) (-1) h17 (by decide)
  have h19 : Balance 72284 128359 200644 0 (-1) :=
    balance_step 36142 64179 100322 0 0 1 0 0 (-1) (-1) h18 (by decide)
  have h20 : Balance 144569 256718 401288 0 (-1) :=
    balance_step 72284 128359 200644 0 1 0 0 0 (-1) (-1) h19 (by decide)
  have h21 : Balance 289139 513437 802577 0 (-1) :=
    balance_step 144569 256718 401288 0 1 1 1 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 578278 1026875 1605154 0 (-1) :=
    balance_step 289139 513437 802577 0 0 1 0 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 1156557 2053751 3210309 0 (-1) :=
    balance_step 578278 1026875 1605154 0 1 1 1 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 2313114 4107503 6420618 0 (-1) :=
    balance_step 1156557 2053751 3210309 0 0 1 0 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 4626228 8215007 12841236 0 (-1) :=
    balance_step 2313114 4107503 6420618 0 0 1 0 0 (-1) (-1) h24 (by decide)
  have h26 : Balance 9252456 16430015 25682472 0 (-1) :=
    balance_step 4626228 8215007 12841236 0 0 1 0 0 (-1) (-1) h25 (by decide)
  have h27 : Balance 18504912 32860031 51364944 0 (-1) :=
    balance_step 9252456 16430015 25682472 0 0 1 0 0 (-1) (-1) h26 (by decide)
  have h28 : Balance 37009825 65720063 102729888 0 (0) :=
    balance_step 18504912 32860031 51364944 0 1 1 0 0 (-1) (0) h27 (by decide)
  have h29 : Balance 74019650 131440127 205459777 0 (0) :=
    balance_step 37009825 65720063 102729888 0 0 1 1 0 (0) (0) h28 (by decide)
  have h30 : Balance 148039300 262880254 410919554 0 (0) :=
    balance_step 74019650 131440127 205459777 0 0 0 0 0 (0) (0) h29 (by decide)
  have h31 : Balance 296078600 525760509 821839109 0 (0) :=
    balance_step 148039300 262880254 410919554 0 0 1 1 0 (0) (0) h30 (by decide)
  have h32 : Balance 592157201 1051521018 1643678219 0 (0) :=
    balance_step 296078600 525760509 821839109 0 1 0 1 0 (0) (0) h31 (by decide)
  exact h32
theorem offset6 : 602005867+1051521018 = 1653526885+0 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 0 0 1 0 (-1) :=
    balance_step 0 0 0 0 0 0 1 0 (0) (-1) h1 (by decide)
  have h3 : Balance 1 1 3 0 (-1) :=
    balance_step 0 0 1 0 1 1 1 0 (-1) (-1) h2 (by decide)
  have h4 : Balance 2 3 6 0 (-1) :=
    balance_step 1 1 3 0 0 1 0 0 (-1) (-1) h3 (by decide)
  have h5 : Balance 4 7 12 0 (-1) :=
    balance_step 2 3 6 0 0 1 0 0 (-1) (-1) h4 (by decide)
  have h6 : Balance 8 15 24 0 (-1) :=
    balance_step 4 7 12 0 0 1 0 0 (-1) (-1) h5 (by decide)
  have h7 : Balance 17 31 49 0 (-1) :=
    balance_step 8 15 24 0 1 1 1 0 (-1) (-1) h6 (by decide)
  have h8 : Balance 35 62 98 0 (-1) :=
    balance_step 17 31 49 0 1 0 0 0 (-1) (-1) h7 (by decide)
  have h9 : Balance 71 125 197 0 (-1) :=
    balance_step 35 62 98 0 1 1 1 0 (-1) (-1) h8 (by decide)
  have h10 : Balance 143 250 394 0 (-1) :=
    balance_step 71 125 197 0 1 0 0 0 (-1) (-1) h9 (by decide)
  have h11 : Balance 287 501 788 0 (0) :=
    balance_step 143 250 394 0 1 1 0 0 (-1) (0) h10 (by decide)
  have h12 : Balance 574 1002 1576 0 (0) :=
    balance_step 287 501 788 0 0 0 0 0 (0) (0) h11 (by decide)
  have h13 : Balance 1148 2005 3153 0 (0) :=
    balance_step 574 1002 1576 0 0 1 1 0 (0) (0) h12 (by decide)
  have h14 : Balance 2296 4011 6307 0 (0) :=
    balance_step 1148 2005 3153 0 0 1 1 0 (0) (0) h13 (by decide)
  have h15 : Balance 4592 8022 12615 0 (-1) :=
    balance_step 2296 4011 6307 0 0 0 1 0 (0) (-1) h14 (by decide)
  have h16 : Balance 9185 16044 25230 0 (-1) :=
    balance_step 4592 8022 12615 0 1 0 0 0 (-1) (-1) h15 (by decide)
  have h17 : Balance 18371 32089 50461 0 (-1) :=
    balance_step 9185 16044 25230 0 1 1 1 0 (-1) (-1) h16 (by decide)
  have h18 : Balance 36743 64179 100923 0 (-1) :=
    balance_step 18371 32089 50461 0 1 1 1 0 (-1) (-1) h17 (by decide)
  have h19 : Balance 73487 128359 201846 0 (0) :=
    balance_step 36743 64179 100923 0 1 1 0 0 (-1) (0) h18 (by decide)
  have h20 : Balance 146974 256718 403693 0 (-1) :=
    balance_step 73487 128359 201846 0 0 0 1 0 (0) (-1) h19 (by decide)
  have h21 : Balance 293948 513437 807386 0 (-1) :=
    balance_step 146974 256718 403693 0 0 1 0 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 587896 1026875 1614772 0 (-1) :=
    balance_step 293948 513437 807386 0 0 1 0 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 1175792 2053751 3229544 0 (-1) :=
    balance_step 587896 1026875 1614772 0 0 1 0 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 2351585 4107503 6459089 0 (-1) :=
    balance_step 1175792 2053751 3229544 0 1 1 1 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 4703170 8215007 12918178 0 (-1) :=
    balance_step 2351585 4107503 6459089 0 0 1 0 0 (-1) (-1) h24 (by decide)
  have h26 : Balance 9406341 16430015 25836357 0 (-1) :=
    balance_step 4703170 8215007 12918178 0 1 1 1 0 (-1) (-1) h25 (by decide)
  have h27 : Balance 18812683 32860031 51672715 0 (-1) :=
    balance_step 9406341 16430015 25836357 0 1 1 1 0 (-1) (-1) h26 (by decide)
  have h28 : Balance 37625366 65720063 103345430 0 (-1) :=
    balance_step 18812683 32860031 51672715 0 0 1 0 0 (-1) (-1) h27 (by decide)
  have h29 : Balance 75250733 131440127 206690860 0 (0) :=
    balance_step 37625366 65720063 103345430 0 1 1 0 0 (-1) (0) h28 (by decide)
  have h30 : Balance 150501466 262880254 413381721 0 (-1) :=
    balance_step 75250733 131440127 206690860 0 0 0 1 0 (0) (-1) h29 (by decide)
  have h31 : Balance 301002933 525760509 826763442 0 (0) :=
    balance_step 150501466 262880254 413381721 0 1 1 0 0 (-1) (0) h30 (by decide)
  have h32 : Balance 602005867 1051521018 1653526885 0 (0) :=
    balance_step 301002933 525760509 826763442 0 1 0 1 0 (0) (0) h31 (by decide)
  exact h32
theorem offset7 : 628703965+1051521018 = 1680224983+0 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 0 0 1 0 (-1) :=
    balance_step 0 0 0 0 0 0 1 0 (0) (-1) h1 (by decide)
  have h3 : Balance 1 1 3 0 (-1) :=
    balance_step 0 0 1 0 1 1 1 0 (-1) (-1) h2 (by decide)
  have h4 : Balance 2 3 6 0 (-1) :=
    balance_step 1 1 3 0 0 1 0 0 (-1) (-1) h3 (by decide)
  have h5 : Balance 4 7 12 0 (-1) :=
    balance_step 2 3 6 0 0 1 0 0 (-1) (-1) h4 (by decide)
  have h6 : Balance 9 15 25 0 (-1) :=
    balance_step 4 7 12 0 1 1 1 0 (-1) (-1) h5 (by decide)
  have h7 : Balance 18 31 50 0 (-1) :=
    balance_step 9 15 25 0 0 1 0 0 (-1) (-1) h6 (by decide)
  have h8 : Balance 37 62 100 0 (-1) :=
    balance_step 18 31 50 0 1 0 0 0 (-1) (-1) h7 (by decide)
  have h9 : Balance 74 125 200 0 (-1) :=
    balance_step 37 62 100 0 0 1 0 0 (-1) (-1) h8 (by decide)
  have h10 : Balance 149 250 400 0 (-1) :=
    balance_step 74 125 200 0 1 0 0 0 (-1) (-1) h9 (by decide)
  have h11 : Balance 299 501 801 0 (-1) :=
    balance_step 149 250 400 0 1 1 1 0 (-1) (-1) h10 (by decide)
  have h12 : Balance 599 1002 1602 0 (-1) :=
    balance_step 299 501 801 0 1 0 0 0 (-1) (-1) h11 (by decide)
  have h13 : Balance 1199 2005 3204 0 (0) :=
    balance_step 599 1002 1602 0 1 1 0 0 (-1) (0) h12 (by decide)
  have h14 : Balance 2398 4011 6409 0 (0) :=
    balance_step 1199 2005 3204 0 0 1 1 0 (0) (0) h13 (by decide)
  have h15 : Balance 4796 8022 12819 0 (-1) :=
    balance_step 2398 4011 6409 0 0 0 1 0 (0) (-1) h14 (by decide)
  have h16 : Balance 9593 16044 25638 0 (-1) :=
    balance_step 4796 8022 12819 0 1 0 0 0 (-1) (-1) h15 (by decide)
  have h17 : Balance 19186 32089 51276 0 (-1) :=
    balance_step 9593 16044 25638 0 0 1 0 0 (-1) (-1) h16 (by decide)
  have h18 : Balance 38373 64179 102552 0 (0) :=
    balance_step 19186 32089 51276 0 1 1 0 0 (-1) (0) h17 (by decide)
  have h19 : Balance 76746 128359 205105 0 (0) :=
    balance_step 38373 64179 102552 0 0 1 1 0 (0) (0) h18 (by decide)
  have h20 : Balance 153492 256718 410211 0 (-1) :=
    balance_step 76746 128359 205105 0 0 0 1 0 (0) (-1) h19 (by decide)
  have h21 : Balance 306984 513437 820422 0 (-1) :=
    balance_step 153492 256718 410211 0 0 1 0 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 613968 1026875 1640844 0 (-1) :=
    balance_step 306984 513437 820422 0 0 1 0 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 1227937 2053751 3281689 0 (-1) :=
    balance_step 613968 1026875 1640844 0 1 1 1 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 2455874 4107503 6563378 0 (-1) :=
    balance_step 1227937 2053751 3281689 0 0 1 0 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 4911749 8215007 13126757 0 (-1) :=
    balance_step 2455874 4107503 6563378 0 1 1 1 0 (-1) (-1) h24 (by decide)
  have h26 : Balance 9823499 16430015 26253515 0 (-1) :=
    balance_step 4911749 8215007 13126757 0 1 1 1 0 (-1) (-1) h25 (by decide)
  have h27 : Balance 19646998 32860031 52507030 0 (-1) :=
    balance_step 9823499 16430015 26253515 0 0 1 0 0 (-1) (-1) h26 (by decide)
  have h28 : Balance 39293997 65720063 105014061 0 (-1) :=
    balance_step 19646998 32860031 52507030 0 1 1 1 0 (-1) (-1) h27 (by decide)
  have h29 : Balance 78587995 131440127 210028122 0 (0) :=
    balance_step 39293997 65720063 105014061 0 1 1 0 0 (-1) (0) h28 (by decide)
  have h30 : Balance 157175991 262880254 420056245 0 (0) :=
    balance_step 78587995 131440127 210028122 0 1 0 1 0 (0) (0) h29 (by decide)
  have h31 : Balance 314351982 525760509 840112491 0 (0) :=
    balance_step 157175991 262880254 420056245 0 0 1 1 0 (0) (0) h30 (by decide)
  have h32 : Balance 628703965 1051521018 1680224983 0 (0) :=
    balance_step 314351982 525760509 840112491 0 1 0 1 0 (0) (0) h31 (by decide)
  exact h32
theorem offset8 : 749307875+1051521018 = 1800828893+0 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 0 0 1 0 (-1) :=
    balance_step 0 0 0 0 0 0 1 0 (0) (-1) h1 (by decide)
  have h3 : Balance 1 1 3 0 (-1) :=
    balance_step 0 0 1 0 1 1 1 0 (-1) (-1) h2 (by decide)
  have h4 : Balance 2 3 6 0 (-1) :=
    balance_step 1 1 3 0 0 1 0 0 (-1) (-1) h3 (by decide)
  have h5 : Balance 5 7 13 0 (-1) :=
    balance_step 2 3 6 0 1 1 1 0 (-1) (-1) h4 (by decide)
  have h6 : Balance 11 15 26 0 (0) :=
    balance_step 5 7 13 0 1 1 0 0 (-1) (0) h5 (by decide)
  have h7 : Balance 22 31 53 0 (0) :=
    balance_step 11 15 26 0 0 1 1 0 (0) (0) h6 (by decide)
  have h8 : Balance 44 62 107 0 (-1) :=
    balance_step 22 31 53 0 0 0 1 0 (0) (-1) h7 (by decide)
  have h9 : Balance 89 125 214 0 (0) :=
    balance_step 44 62 107 0 1 1 0 0 (-1) (0) h8 (by decide)
  have h10 : Balance 178 250 429 0 (-1) :=
    balance_step 89 125 214 0 0 0 1 0 (0) (-1) h9 (by decide)
  have h11 : Balance 357 501 858 0 (0) :=
    balance_step 178 250 429 0 1 1 0 0 (-1) (0) h10 (by decide)
  have h12 : Balance 714 1002 1717 0 (-1) :=
    balance_step 357 501 858 0 0 0 1 0 (0) (-1) h11 (by decide)
  have h13 : Balance 1429 2005 3434 0 (0) :=
    balance_step 714 1002 1717 0 1 1 0 0 (-1) (0) h12 (by decide)
  have h14 : Balance 2858 4011 6869 0 (0) :=
    balance_step 1429 2005 3434 0 0 1 1 0 (0) (0) h13 (by decide)
  have h15 : Balance 5716 8022 13739 0 (-1) :=
    balance_step 2858 4011 6869 0 0 0 1 0 (0) (-1) h14 (by decide)
  have h16 : Balance 11433 16044 27478 0 (-1) :=
    balance_step 5716 8022 13739 0 1 0 0 0 (-1) (-1) h15 (by decide)
  have h17 : Balance 22867 32089 54956 0 (0) :=
    balance_step 11433 16044 27478 0 1 1 0 0 (-1) (0) h16 (by decide)
  have h18 : Balance 45734 64179 109913 0 (0) :=
    balance_step 22867 32089 54956 0 0 1 1 0 (0) (0) h17 (by decide)
  have h19 : Balance 91468 128359 219827 0 (0) :=
    balance_step 45734 64179 109913 0 0 1 1 0 (0) (0) h18 (by decide)
  have h20 : Balance 182936 256718 439655 0 (-1) :=
    balance_step 91468 128359 219827 0 0 0 1 0 (0) (-1) h19 (by decide)
  have h21 : Balance 365872 513437 879310 0 (-1) :=
    balance_step 182936 256718 439655 0 0 1 0 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 731745 1026875 1758621 0 (-1) :=
    balance_step 365872 513437 879310 0 1 1 1 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 1463491 2053751 3517243 0 (-1) :=
    balance_step 731745 1026875 1758621 0 1 1 1 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 2926983 4107503 7034487 0 (-1) :=
    balance_step 1463491 2053751 3517243 0 1 1 1 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 5853967 8215007 14068975 0 (-1) :=
    balance_step 2926983 4107503 7034487 0 1 1 1 0 (-1) (-1) h24 (by decide)
  have h26 : Balance 11707935 16430015 28137951 0 (-1) :=
    balance_step 5853967 8215007 14068975 0 1 1 1 0 (-1) (-1) h25 (by decide)
  have h27 : Balance 23415871 32860031 56275902 0 (0) :=
    balance_step 11707935 16430015 28137951 0 1 1 0 0 (-1) (0) h26 (by decide)
  have h28 : Balance 46831742 65720063 112551805 0 (0) :=
    balance_step 23415871 32860031 56275902 0 0 1 1 0 (0) (0) h27 (by decide)
  have h29 : Balance 93663484 131440127 225103611 0 (0) :=
    balance_step 46831742 65720063 112551805 0 0 1 1 0 (0) (0) h28 (by decide)
  have h30 : Balance 187326968 262880254 450207223 0 (-1) :=
    balance_step 93663484 131440127 225103611 0 0 0 1 0 (0) (-1) h29 (by decide)
  have h31 : Balance 374653937 525760509 900414446 0 (0) :=
    balance_step 187326968 262880254 450207223 0 1 1 0 0 (-1) (0) h30 (by decide)
  have h32 : Balance 749307875 1051521018 1800828893 0 (0) :=
    balance_step 374653937 525760509 900414446 0 1 0 1 0 (0) (0) h31 (by decide)
  exact h32
theorem offset9 : 780411767+1051521018 = 1831932785+0 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 0 0 1 0 (-1) :=
    balance_step 0 0 0 0 0 0 1 0 (0) (-1) h1 (by decide)
  have h3 : Balance 1 1 3 0 (-1) :=
    balance_step 0 0 1 0 1 1 1 0 (-1) (-1) h2 (by decide)
  have h4 : Balance 2 3 6 0 (-1) :=
    balance_step 1 1 3 0 0 1 0 0 (-1) (-1) h3 (by decide)
  have h5 : Balance 5 7 13 0 (-1) :=
    balance_step 2 3 6 0 1 1 1 0 (-1) (-1) h4 (by decide)
  have h6 : Balance 11 15 27 0 (-1) :=
    balance_step 5 7 13 0 1 1 1 0 (-1) (-1) h5 (by decide)
  have h7 : Balance 23 31 54 0 (0) :=
    balance_step 11 15 27 0 1 1 0 0 (-1) (0) h6 (by decide)
  have h8 : Balance 46 62 109 0 (-1) :=
    balance_step 23 31 54 0 0 0 1 0 (0) (-1) h7 (by decide)
  have h9 : Balance 93 125 218 0 (0) :=
    balance_step 46 62 109 0 1 1 0 0 (-1) (0) h8 (by decide)
  have h10 : Balance 186 250 436 0 (0) :=
    balance_step 93 125 218 0 0 0 0 0 (0) (0) h9 (by decide)
  have h11 : Balance 372 501 873 0 (0) :=
    balance_step 186 250 436 0 0 1 1 0 (0) (0) h10 (by decide)
  have h12 : Balance 744 1002 1747 0 (-1) :=
    balance_step 372 501 873 0 0 0 1 0 (0) (-1) h11 (by decide)
  have h13 : Balance 1488 2005 3494 0 (-1) :=
    balance_step 744 1002 1747 0 0 1 0 0 (-1) (-1) h12 (by decide)
  have h14 : Balance 2977 4011 6988 0 (0) :=
    balance_step 1488 2005 3494 0 1 1 0 0 (-1) (0) h13 (by decide)
  have h15 : Balance 5954 8022 13976 0 (0) :=
    balance_step 2977 4011 6988 0 0 0 0 0 (0) (0) h14 (by decide)
  have h16 : Balance 11908 16044 27953 0 (-1) :=
    balance_step 5954 8022 13976 0 0 0 1 0 (0) (-1) h15 (by decide)
  have h17 : Balance 23816 32089 55906 0 (-1) :=
    balance_step 11908 16044 27953 0 0 1 0 0 (-1) (-1) h16 (by decide)
  have h18 : Balance 47632 64179 111812 0 (-1) :=
    balance_step 23816 32089 55906 0 0 1 0 0 (-1) (-1) h17 (by decide)
  have h19 : Balance 95265 128359 223624 0 (0) :=
    balance_step 47632 64179 111812 0 1 1 0 0 (-1) (0) h18 (by decide)
  have h20 : Balance 190530 256718 447249 0 (-1) :=
    balance_step 95265 128359 223624 0 0 0 1 0 (0) (-1) h19 (by decide)
  have h21 : Balance 381060 513437 894498 0 (-1) :=
    balance_step 190530 256718 447249 0 0 1 0 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 762120 1026875 1788996 0 (-1) :=
    balance_step 381060 513437 894498 0 0 1 0 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 1524241 2053751 3577993 0 (-1) :=
    balance_step 762120 1026875 1788996 0 1 1 1 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 3048483 4107503 7155987 0 (-1) :=
    balance_step 1524241 2053751 3577993 0 1 1 1 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 6096966 8215007 14311974 0 (-1) :=
    balance_step 3048483 4107503 7155987 0 0 1 0 0 (-1) (-1) h24 (by decide)
  have h26 : Balance 12193933 16430015 28623949 0 (-1) :=
    balance_step 6096966 8215007 14311974 0 1 1 1 0 (-1) (-1) h25 (by decide)
  have h27 : Balance 24387867 32860031 57247899 0 (-1) :=
    balance_step 12193933 16430015 28623949 0 1 1 1 0 (-1) (-1) h26 (by decide)
  have h28 : Balance 48775735 65720063 114495799 0 (-1) :=
    balance_step 24387867 32860031 57247899 0 1 1 1 0 (-1) (-1) h27 (by decide)
  have h29 : Balance 97551470 131440127 228991598 0 (-1) :=
    balance_step 48775735 65720063 114495799 0 0 1 0 0 (-1) (-1) h28 (by decide)
  have h30 : Balance 195102941 262880254 457983196 0 (-1) :=
    balance_step 97551470 131440127 228991598 0 1 0 0 0 (-1) (-1) h29 (by decide)
  have h31 : Balance 390205883 525760509 915966392 0 (0) :=
    balance_step 195102941 262880254 457983196 0 1 1 0 0 (-1) (0) h30 (by decide)
  have h32 : Balance 780411767 1051521018 1831932785 0 (0) :=
    balance_step 390205883 525760509 915966392 0 1 0 1 0 (0) (0) h31 (by decide)
  exact h32
theorem offset10 : 803983598+1051521018 = 1855504616+0 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 0 0 1 0 (-1) :=
    balance_step 0 0 0 0 0 0 1 0 (0) (-1) h1 (by decide)
  have h3 : Balance 1 1 3 0 (-1) :=
    balance_step 0 0 1 0 1 1 1 0 (-1) (-1) h2 (by decide)
  have h4 : Balance 2 3 6 0 (-1) :=
    balance_step 1 1 3 0 0 1 0 0 (-1) (-1) h3 (by decide)
  have h5 : Balance 5 7 13 0 (-1) :=
    balance_step 2 3 6 0 1 1 1 0 (-1) (-1) h4 (by decide)
  have h6 : Balance 11 15 27 0 (-1) :=
    balance_step 5 7 13 0 1 1 1 0 (-1) (-1) h5 (by decide)
  have h7 : Balance 23 31 55 0 (-1) :=
    balance_step 11 15 27 0 1 1 1 0 (-1) (-1) h6 (by decide)
  have h8 : Balance 47 62 110 0 (-1) :=
    balance_step 23 31 55 0 1 0 0 0 (-1) (-1) h7 (by decide)
  have h9 : Balance 95 125 221 0 (-1) :=
    balance_step 47 62 110 0 1 1 1 0 (-1) (-1) h8 (by decide)
  have h10 : Balance 191 250 442 0 (-1) :=
    balance_step 95 125 221 0 1 0 0 0 (-1) (-1) h9 (by decide)
  have h11 : Balance 383 501 884 0 (0) :=
    balance_step 191 250 442 0 1 1 0 0 (-1) (0) h10 (by decide)
  have h12 : Balance 766 1002 1769 0 (-1) :=
    balance_step 383 501 884 0 0 0 1 0 (0) (-1) h11 (by decide)
  have h13 : Balance 1533 2005 3539 0 (-1) :=
    balance_step 766 1002 1769 0 1 1 1 0 (-1) (-1) h12 (by decide)
  have h14 : Balance 3066 4011 7078 0 (-1) :=
    balance_step 1533 2005 3539 0 0 1 0 0 (-1) (-1) h13 (by decide)
  have h15 : Balance 6133 8022 14156 0 (-1) :=
    balance_step 3066 4011 7078 0 1 0 0 0 (-1) (-1) h14 (by decide)
  have h16 : Balance 12267 16044 28312 0 (-1) :=
    balance_step 6133 8022 14156 0 1 0 0 0 (-1) (-1) h15 (by decide)
  have h17 : Balance 24535 32089 56625 0 (-1) :=
    balance_step 12267 16044 28312 0 1 1 1 0 (-1) (-1) h16 (by decide)
  have h18 : Balance 49071 64179 113251 0 (-1) :=
    balance_step 24535 32089 56625 0 1 1 1 0 (-1) (-1) h17 (by decide)
  have h19 : Balance 98142 128359 226502 0 (-1) :=
    balance_step 49071 64179 113251 0 0 1 0 0 (-1) (-1) h18 (by decide)
  have h20 : Balance 196285 256718 453004 0 (-1) :=
    balance_step 98142 128359 226502 0 1 0 0 0 (-1) (-1) h19 (by decide)
  have h21 : Balance 392570 513437 906008 0 (-1) :=
    balance_step 196285 256718 453004 0 0 1 0 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 785140 1026875 1812016 0 (-1) :=
    balance_step 392570 513437 906008 0 0 1 0 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 1570280 2053751 3624032 0 (-1) :=
    balance_step 785140 1026875 1812016 0 0 1 0 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 3140560 4107503 7248064 0 (-1) :=
    balance_step 1570280 2053751 3624032 0 0 1 0 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 6281121 8215007 14496129 0 (-1) :=
    balance_step 3140560 4107503 7248064 0 1 1 1 0 (-1) (-1) h24 (by decide)
  have h26 : Balance 12562243 16430015 28992259 0 (-1) :=
    balance_step 6281121 8215007 14496129 0 1 1 1 0 (-1) (-1) h25 (by decide)
  have h27 : Balance 25124487 32860031 57984519 0 (-1) :=
    balance_step 12562243 16430015 28992259 0 1 1 1 0 (-1) (-1) h26 (by decide)
  have h28 : Balance 50248974 65720063 115969038 0 (-1) :=
    balance_step 25124487 32860031 57984519 0 0 1 0 0 (-1) (-1) h27 (by decide)
  have h29 : Balance 100497949 131440127 231938077 0 (-1) :=
    balance_step 50248974 65720063 115969038 0 1 1 1 0 (-1) (-1) h28 (by decide)
  have h30 : Balance 200995899 262880254 463876154 0 (-1) :=
    balance_step 100497949 131440127 231938077 0 1 0 0 0 (-1) (-1) h29 (by decide)
  have h31 : Balance 401991799 525760509 927752308 0 (0) :=
    balance_step 200995899 262880254 463876154 0 1 1 0 0 (-1) (0) h30 (by decide)
  have h32 : Balance 803983598 1051521018 1855504616 0 (0) :=
    balance_step 401991799 525760509 927752308 0 0 0 0 0 (0) (0) h31 (by decide)
  exact h32
theorem offset11 : 973366555+1051521018 = 2024887573+0 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 0 0 1 0 (-1) :=
    balance_step 0 0 0 0 0 0 1 0 (0) (-1) h1 (by decide)
  have h3 : Balance 1 1 3 0 (-1) :=
    balance_step 0 0 1 0 1 1 1 0 (-1) (-1) h2 (by decide)
  have h4 : Balance 3 3 7 0 (-1) :=
    balance_step 1 1 3 0 1 1 1 0 (-1) (-1) h3 (by decide)
  have h5 : Balance 7 7 15 0 (-1) :=
    balance_step 3 3 7 0 1 1 1 0 (-1) (-1) h4 (by decide)
  have h6 : Balance 14 15 30 0 (-1) :=
    balance_step 7 7 15 0 0 1 0 0 (-1) (-1) h5 (by decide)
  have h7 : Balance 29 31 60 0 (0) :=
    balance_step 14 15 30 0 1 1 0 0 (-1) (0) h6 (by decide)
  have h8 : Balance 58 62 120 0 (0) :=
    balance_step 29 31 60 0 0 0 0 0 (0) (0) h7 (by decide)
  have h9 : Balance 116 125 241 0 (0) :=
    balance_step 58 62 120 0 0 1 1 0 (0) (0) h8 (by decide)
  have h10 : Balance 232 250 482 0 (0) :=
    balance_step 116 125 241 0 0 0 0 0 (0) (0) h9 (by decide)
  have h11 : Balance 464 501 965 0 (0) :=
    balance_step 232 250 482 0 0 1 1 0 (0) (0) h10 (by decide)
  have h12 : Balance 928 1002 1931 0 (-1) :=
    balance_step 464 501 965 0 0 0 1 0 (0) (-1) h11 (by decide)
  have h13 : Balance 1856 2005 3862 0 (-1) :=
    balance_step 928 1002 1931 0 0 1 0 0 (-1) (-1) h12 (by decide)
  have h14 : Balance 3713 4011 7724 0 (0) :=
    balance_step 1856 2005 3862 0 1 1 0 0 (-1) (0) h13 (by decide)
  have h15 : Balance 7426 8022 15448 0 (0) :=
    balance_step 3713 4011 7724 0 0 0 0 0 (0) (0) h14 (by decide)
  have h16 : Balance 14852 16044 30897 0 (-1) :=
    balance_step 7426 8022 15448 0 0 0 1 0 (0) (-1) h15 (by decide)
  have h17 : Balance 29704 32089 61794 0 (-1) :=
    balance_step 14852 16044 30897 0 0 1 0 0 (-1) (-1) h16 (by decide)
  have h18 : Balance 59409 64179 123589 0 (-1) :=
    balance_step 29704 32089 61794 0 1 1 1 0 (-1) (-1) h17 (by decide)
  have h19 : Balance 118819 128359 247178 0 (0) :=
    balance_step 59409 64179 123589 0 1 1 0 0 (-1) (0) h18 (by decide)
  have h20 : Balance 237638 256718 494357 0 (-1) :=
    balance_step 118819 128359 247178 0 0 0 1 0 (0) (-1) h19 (by decide)
  have h21 : Balance 475276 513437 988714 0 (-1) :=
    balance_step 237638 256718 494357 0 0 1 0 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 950553 1026875 1977429 0 (-1) :=
    balance_step 475276 513437 988714 0 1 1 1 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 1901106 2053751 3954858 0 (-1) :=
    balance_step 950553 1026875 1977429 0 0 1 0 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 3802213 4107503 7909717 0 (-1) :=
    balance_step 1901106 2053751 3954858 0 1 1 1 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 7604426 8215007 15819434 0 (-1) :=
    balance_step 3802213 4107503 7909717 0 0 1 0 0 (-1) (-1) h24 (by decide)
  have h26 : Balance 15208852 16430015 31638868 0 (-1) :=
    balance_step 7604426 8215007 15819434 0 0 1 0 0 (-1) (-1) h25 (by decide)
  have h27 : Balance 30417704 32860031 63277736 0 (-1) :=
    balance_step 15208852 16430015 31638868 0 0 1 0 0 (-1) (-1) h26 (by decide)
  have h28 : Balance 60835409 65720063 126555473 0 (-1) :=
    balance_step 30417704 32860031 63277736 0 1 1 1 0 (-1) (-1) h27 (by decide)
  have h29 : Balance 121670819 131440127 253110946 0 (0) :=
    balance_step 60835409 65720063 126555473 0 1 1 0 0 (-1) (0) h28 (by decide)
  have h30 : Balance 243341638 262880254 506221893 0 (-1) :=
    balance_step 121670819 131440127 253110946 0 0 0 1 0 (0) (-1) h29 (by decide)
  have h31 : Balance 486683277 525760509 1012443786 0 (0) :=
    balance_step 243341638 262880254 506221893 0 1 1 0 0 (-1) (0) h30 (by decide)
  have h32 : Balance 973366555 1051521018 2024887573 0 (0) :=
    balance_step 486683277 525760509 1012443786 0 1 0 1 0 (0) (0) h31 (by decide)
  exact h32
theorem offset12 : 1001875166+1051521018 = 2053396184+0 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 0 0 1 0 (-1) :=
    balance_step 0 0 0 0 0 0 1 0 (0) (-1) h1 (by decide)
  have h3 : Balance 1 1 3 0 (-1) :=
    balance_step 0 0 1 0 1 1 1 0 (-1) (-1) h2 (by decide)
  have h4 : Balance 3 3 7 0 (-1) :=
    balance_step 1 1 3 0 1 1 1 0 (-1) (-1) h3 (by decide)
  have h5 : Balance 7 7 15 0 (-1) :=
    balance_step 3 3 7 0 1 1 1 0 (-1) (-1) h4 (by decide)
  have h6 : Balance 14 15 30 0 (-1) :=
    balance_step 7 7 15 0 0 1 0 0 (-1) (-1) h5 (by decide)
  have h7 : Balance 29 31 61 0 (-1) :=
    balance_step 14 15 30 0 1 1 1 0 (-1) (-1) h6 (by decide)
  have h8 : Balance 59 62 122 0 (-1) :=
    balance_step 29 31 61 0 1 0 0 0 (-1) (-1) h7 (by decide)
  have h9 : Balance 119 125 244 0 (0) :=
    balance_step 59 62 122 0 1 1 0 0 (-1) (0) h8 (by decide)
  have h10 : Balance 238 250 489 0 (-1) :=
    balance_step 119 125 244 0 0 0 1 0 (0) (-1) h9 (by decide)
  have h11 : Balance 477 501 979 0 (-1) :=
    balance_step 238 250 489 0 1 1 1 0 (-1) (-1) h10 (by decide)
  have h12 : Balance 955 1002 1958 0 (-1) :=
    balance_step 477 501 979 0 1 0 0 0 (-1) (-1) h11 (by decide)
  have h13 : Balance 1910 2005 3916 0 (-1) :=
    balance_step 955 1002 1958 0 0 1 0 0 (-1) (-1) h12 (by decide)
  have h14 : Balance 3821 4011 7833 0 (-1) :=
    balance_step 1910 2005 3916 0 1 1 1 0 (-1) (-1) h13 (by decide)
  have h15 : Balance 7643 8022 15666 0 (-1) :=
    balance_step 3821 4011 7833 0 1 0 0 0 (-1) (-1) h14 (by decide)
  have h16 : Balance 15287 16044 31332 0 (-1) :=
    balance_step 7643 8022 15666 0 1 0 0 0 (-1) (-1) h15 (by decide)
  have h17 : Balance 30574 32089 62664 0 (-1) :=
    balance_step 15287 16044 31332 0 0 1 0 0 (-1) (-1) h16 (by decide)
  have h18 : Balance 61149 64179 125329 0 (-1) :=
    balance_step 30574 32089 62664 0 1 1 1 0 (-1) (-1) h17 (by decide)
  have h19 : Balance 122299 128359 250658 0 (0) :=
    balance_step 61149 64179 125329 0 1 1 0 0 (-1) (0) h18 (by decide)
  have h20 : Balance 244598 256718 501317 0 (-1) :=
    balance_step 122299 128359 250658 0 0 0 1 0 (0) (-1) h19 (by decide)
  have h21 : Balance 489196 513437 1002634 0 (-1) :=
    balance_step 244598 256718 501317 0 0 1 0 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 978393 1026875 2005269 0 (-1) :=
    balance_step 489196 513437 1002634 0 1 1 1 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 1956787 2053751 4010539 0 (-1) :=
    balance_step 978393 1026875 2005269 0 1 1 1 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 3913574 4107503 8021078 0 (-1) :=
    balance_step 1956787 2053751 4010539 0 0 1 0 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 7827149 8215007 16042157 0 (-1) :=
    balance_step 3913574 4107503 8021078 0 1 1 1 0 (-1) (-1) h24 (by decide)
  have h26 : Balance 15654299 16430015 32084315 0 (-1) :=
    balance_step 7827149 8215007 16042157 0 1 1 1 0 (-1) (-1) h25 (by decide)
  have h27 : Balance 31308598 32860031 64168630 0 (-1) :=
    balance_step 15654299 16430015 32084315 0 0 1 0 0 (-1) (-1) h26 (by decide)
  have h28 : Balance 62617197 65720063 128337261 0 (-1) :=
    balance_step 31308598 32860031 64168630 0 1 1 1 0 (-1) (-1) h27 (by decide)
  have h29 : Balance 125234395 131440127 256674523 0 (-1) :=
    balance_step 62617197 65720063 128337261 0 1 1 1 0 (-1) (-1) h28 (by decide)
  have h30 : Balance 250468791 262880254 513349046 0 (-1) :=
    balance_step 125234395 131440127 256674523 0 1 0 0 0 (-1) (-1) h29 (by decide)
  have h31 : Balance 500937583 525760509 1026698092 0 (0) :=
    balance_step 250468791 262880254 513349046 0 1 1 0 0 (-1) (0) h30 (by decide)
  have h32 : Balance 1001875166 1051521018 2053396184 0 (0) :=
    balance_step 500937583 525760509 1026698092 0 0 0 0 0 (0) (0) h31 (by decide)
  exact h32
theorem offset13 : 1031854335+1051521018 = 2083375353+0 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 0 0 1 0 (-1) :=
    balance_step 0 0 0 0 0 0 1 0 (0) (-1) h1 (by decide)
  have h3 : Balance 1 1 3 0 (-1) :=
    balance_step 0 0 1 0 1 1 1 0 (-1) (-1) h2 (by decide)
  have h4 : Balance 3 3 7 0 (-1) :=
    balance_step 1 1 3 0 1 1 1 0 (-1) (-1) h3 (by decide)
  have h5 : Balance 7 7 15 0 (-1) :=
    balance_step 3 3 7 0 1 1 1 0 (-1) (-1) h4 (by decide)
  have h6 : Balance 15 15 31 0 (-1) :=
    balance_step 7 7 15 0 1 1 1 0 (-1) (-1) h5 (by decide)
  have h7 : Balance 30 31 62 0 (-1) :=
    balance_step 15 15 31 0 0 1 0 0 (-1) (-1) h6 (by decide)
  have h8 : Balance 61 62 124 0 (-1) :=
    balance_step 30 31 62 0 1 0 0 0 (-1) (-1) h7 (by decide)
  have h9 : Balance 123 125 248 0 (0) :=
    balance_step 61 62 124 0 1 1 0 0 (-1) (0) h8 (by decide)
  have h10 : Balance 246 250 496 0 (0) :=
    balance_step 123 125 248 0 0 0 0 0 (0) (0) h9 (by decide)
  have h11 : Balance 492 501 993 0 (0) :=
    balance_step 246 250 496 0 0 1 1 0 (0) (0) h10 (by decide)
  have h12 : Balance 984 1002 1986 0 (0) :=
    balance_step 492 501 993 0 0 0 0 0 (0) (0) h11 (by decide)
  have h13 : Balance 1968 2005 3973 0 (0) :=
    balance_step 984 1002 1986 0 0 1 1 0 (0) (0) h12 (by decide)
  have h14 : Balance 3936 4011 7947 0 (0) :=
    balance_step 1968 2005 3973 0 0 1 1 0 (0) (0) h13 (by decide)
  have h15 : Balance 7872 8022 15894 0 (0) :=
    balance_step 3936 4011 7947 0 0 0 0 0 (0) (0) h14 (by decide)
  have h16 : Balance 15744 16044 31789 0 (-1) :=
    balance_step 7872 8022 15894 0 0 0 1 0 (0) (-1) h15 (by decide)
  have h17 : Balance 31489 32089 63579 0 (-1) :=
    balance_step 15744 16044 31789 0 1 1 1 0 (-1) (-1) h16 (by decide)
  have h18 : Balance 62979 64179 127159 0 (-1) :=
    balance_step 31489 32089 63579 0 1 1 1 0 (-1) (-1) h17 (by decide)
  have h19 : Balance 125958 128359 254318 0 (-1) :=
    balance_step 62979 64179 127159 0 0 1 0 0 (-1) (-1) h18 (by decide)
  have h20 : Balance 251917 256718 508636 0 (-1) :=
    balance_step 125958 128359 254318 0 1 0 0 0 (-1) (-1) h19 (by decide)
  have h21 : Balance 503835 513437 1017273 0 (-1) :=
    balance_step 251917 256718 508636 0 1 1 1 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 1007670 1026875 2034546 0 (-1) :=
    balance_step 503835 513437 1017273 0 0 1 0 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 2015340 2053751 4069092 0 (-1) :=
    balance_step 1007670 1026875 2034546 0 0 1 0 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 4030680 4107503 8138184 0 (-1) :=
    balance_step 2015340 2053751 4069092 0 0 1 0 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 8061361 8215007 16276369 0 (-1) :=
    balance_step 4030680 4107503 8138184 0 1 1 1 0 (-1) (-1) h24 (by decide)
  have h26 : Balance 16122723 16430015 32552739 0 (-1) :=
    balance_step 8061361 8215007 16276369 0 1 1 1 0 (-1) (-1) h25 (by decide)
  have h27 : Balance 32245447 32860031 65105479 0 (-1) :=
    balance_step 16122723 16430015 32552739 0 1 1 1 0 (-1) (-1) h26 (by decide)
  have h28 : Balance 64490895 65720063 130210959 0 (-1) :=
    balance_step 32245447 32860031 65105479 0 1 1 1 0 (-1) (-1) h27 (by decide)
  have h29 : Balance 128981791 131440127 260421919 0 (-1) :=
    balance_step 64490895 65720063 130210959 0 1 1 1 0 (-1) (-1) h28 (by decide)
  have h30 : Balance 257963583 262880254 520843838 0 (-1) :=
    balance_step 128981791 131440127 260421919 0 1 0 0 0 (-1) (-1) h29 (by decide)
  have h31 : Balance 515927167 525760509 1041687676 0 (0) :=
    balance_step 257963583 262880254 520843838 0 1 1 0 0 (-1) (0) h30 (by decide)
  have h32 : Balance 1031854335 1051521018 2083375353 0 (0) :=
    balance_step 515927167 525760509 1041687676 0 1 0 1 0 (0) (0) h31 (by decide)
  exact h32
theorem offset14 : 1046481556+1051521018 = 2098002574+0 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 0 0 1 0 (-1) :=
    balance_step 0 0 0 0 0 0 1 0 (0) (-1) h1 (by decide)
  have h3 : Balance 1 1 3 0 (-1) :=
    balance_step 0 0 1 0 1 1 1 0 (-1) (-1) h2 (by decide)
  have h4 : Balance 3 3 7 0 (-1) :=
    balance_step 1 1 3 0 1 1 1 0 (-1) (-1) h3 (by decide)
  have h5 : Balance 7 7 15 0 (-1) :=
    balance_step 3 3 7 0 1 1 1 0 (-1) (-1) h4 (by decide)
  have h6 : Balance 15 15 31 0 (-1) :=
    balance_step 7 7 15 0 1 1 1 0 (-1) (-1) h5 (by decide)
  have h7 : Balance 31 31 62 0 (0) :=
    balance_step 15 15 31 0 1 1 0 0 (-1) (0) h6 (by decide)
  have h8 : Balance 62 62 125 0 (-1) :=
    balance_step 31 31 62 0 0 0 1 0 (0) (-1) h7 (by decide)
  have h9 : Balance 124 125 250 0 (-1) :=
    balance_step 62 62 125 0 0 1 0 0 (-1) (-1) h8 (by decide)
  have h10 : Balance 249 250 500 0 (-1) :=
    balance_step 124 125 250 0 1 0 0 0 (-1) (-1) h9 (by decide)
  have h11 : Balance 499 501 1000 0 (0) :=
    balance_step 249 250 500 0 1 1 0 0 (-1) (0) h10 (by decide)
  have h12 : Balance 998 1002 2000 0 (0) :=
    balance_step 499 501 1000 0 0 0 0 0 (0) (0) h11 (by decide)
  have h13 : Balance 1996 2005 4001 0 (0) :=
    balance_step 998 1002 2000 0 0 1 1 0 (0) (0) h12 (by decide)
  have h14 : Balance 3992 4011 8003 0 (0) :=
    balance_step 1996 2005 4001 0 0 1 1 0 (0) (0) h13 (by decide)
  have h15 : Balance 7984 8022 16006 0 (0) :=
    balance_step 3992 4011 8003 0 0 0 0 0 (0) (0) h14 (by decide)
  have h16 : Balance 15968 16044 32012 0 (0) :=
    balance_step 7984 8022 16006 0 0 0 0 0 (0) (0) h15 (by decide)
  have h17 : Balance 31936 32089 64025 0 (0) :=
    balance_step 15968 16044 32012 0 0 1 1 0 (0) (0) h16 (by decide)
  have h18 : Balance 63872 64179 128051 0 (0) :=
    balance_step 31936 32089 64025 0 0 1 1 0 (0) (0) h17 (by decide)
  have h19 : Balance 127744 128359 256103 0 (0) :=
    balance_step 63872 64179 128051 0 0 1 1 0 (0) (0) h18 (by decide)
  have h20 : Balance 255488 256718 512207 0 (-1) :=
    balance_step 127744 128359 256103 0 0 0 1 0 (0) (-1) h19 (by decide)
  have h21 : Balance 510977 513437 1024415 0 (-1) :=
    balance_step 255488 256718 512207 0 1 1 1 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 1021954 1026875 2048830 0 (-1) :=
    balance_step 510977 513437 1024415 0 0 1 0 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 2043909 2053751 4097661 0 (-1) :=
    balance_step 1021954 1026875 2048830 0 1 1 1 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 4087818 4107503 8195322 0 (-1) :=
    balance_step 2043909 2053751 4097661 0 0 1 0 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 8175637 8215007 16390645 0 (-1) :=
    balance_step 4087818 4107503 8195322 0 1 1 1 0 (-1) (-1) h24 (by decide)
  have h26 : Balance 16351274 16430015 32781290 0 (-1) :=
    balance_step 8175637 8215007 16390645 0 0 1 0 0 (-1) (-1) h25 (by decide)
  have h27 : Balance 32702548 32860031 65562580 0 (-1) :=
    balance_step 16351274 16430015 32781290 0 0 1 0 0 (-1) (-1) h26 (by decide)
  have h28 : Balance 65405097 65720063 131125160 0 (0) :=
    balance_step 32702548 32860031 65562580 0 1 1 0 0 (-1) (0) h27 (by decide)
  have h29 : Balance 130810194 131440127 262250321 0 (0) :=
    balance_step 65405097 65720063 131125160 0 0 1 1 0 (0) (0) h28 (by decide)
  have h30 : Balance 261620389 262880254 524500643 0 (0) :=
    balance_step 130810194 131440127 262250321 0 1 0 1 0 (0) (0) h29 (by decide)
  have h31 : Balance 523240778 525760509 1049001287 0 (0) :=
    balance_step 261620389 262880254 524500643 0 0 1 1 0 (0) (0) h30 (by decide)
  have h32 : Balance 1046481556 1051521018 2098002574 0 (0) :=
    balance_step 523240778 525760509 1049001287 0 0 0 0 0 (0) (0) h31 (by decide)
  exact h32
theorem offset15 : 1095962629+1051521018 = 0+2147483647 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 1 0 0 1 (0) :=
    balance_step 0 0 0 0 1 0 0 1 (0) (0) h1 (by decide)
  have h3 : Balance 2 1 0 3 (0) :=
    balance_step 1 0 0 1 0 1 0 1 (0) (0) h2 (by decide)
  have h4 : Balance 4 3 0 7 (0) :=
    balance_step 2 1 0 3 0 1 0 1 (0) (0) h3 (by decide)
  have h5 : Balance 8 7 0 15 (0) :=
    balance_step 4 3 0 7 0 1 0 1 (0) (0) h4 (by decide)
  have h6 : Balance 16 15 0 31 (0) :=
    balance_step 8 7 0 15 0 1 0 1 (0) (0) h5 (by decide)
  have h7 : Balance 32 31 0 63 (0) :=
    balance_step 16 15 0 31 0 1 0 1 (0) (0) h6 (by decide)
  have h8 : Balance 65 62 0 127 (0) :=
    balance_step 32 31 0 63 1 0 0 1 (0) (0) h7 (by decide)
  have h9 : Balance 130 125 0 255 (0) :=
    balance_step 65 62 0 127 0 1 0 1 (0) (0) h8 (by decide)
  have h10 : Balance 261 250 0 511 (0) :=
    balance_step 130 125 0 255 1 0 0 1 (0) (0) h9 (by decide)
  have h11 : Balance 522 501 0 1023 (0) :=
    balance_step 261 250 0 511 0 1 0 1 (0) (0) h10 (by decide)
  have h12 : Balance 1045 1002 0 2047 (0) :=
    balance_step 522 501 0 1023 1 0 0 1 (0) (0) h11 (by decide)
  have h13 : Balance 2090 2005 0 4095 (0) :=
    balance_step 1045 1002 0 2047 0 1 0 1 (0) (0) h12 (by decide)
  have h14 : Balance 4180 4011 0 8191 (0) :=
    balance_step 2090 2005 0 4095 0 1 0 1 (0) (0) h13 (by decide)
  have h15 : Balance 8361 8022 0 16383 (0) :=
    balance_step 4180 4011 0 8191 1 0 0 1 (0) (0) h14 (by decide)
  have h16 : Balance 16723 16044 0 32767 (0) :=
    balance_step 8361 8022 0 16383 1 0 0 1 (0) (0) h15 (by decide)
  have h17 : Balance 33446 32089 0 65535 (0) :=
    balance_step 16723 16044 0 32767 0 1 0 1 (0) (0) h16 (by decide)
  have h18 : Balance 66892 64179 0 131071 (0) :=
    balance_step 33446 32089 0 65535 0 1 0 1 (0) (0) h17 (by decide)
  have h19 : Balance 133784 128359 0 262143 (0) :=
    balance_step 66892 64179 0 131071 0 1 0 1 (0) (0) h18 (by decide)
  have h20 : Balance 267569 256718 0 524287 (0) :=
    balance_step 133784 128359 0 262143 1 0 0 1 (0) (0) h19 (by decide)
  have h21 : Balance 535138 513437 0 1048575 (0) :=
    balance_step 267569 256718 0 524287 0 1 0 1 (0) (0) h20 (by decide)
  have h22 : Balance 1070276 1026875 0 2097151 (0) :=
    balance_step 535138 513437 0 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 2140552 2053751 0 4194303 (0) :=
    balance_step 1070276 1026875 0 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 4281104 4107503 0 8388607 (0) :=
    balance_step 2140552 2053751 0 4194303 0 1 0 1 (0) (0) h23 (by decide)
  have h25 : Balance 8562208 8215007 0 16777215 (0) :=
    balance_step 4281104 4107503 0 8388607 0 1 0 1 (0) (0) h24 (by decide)
  have h26 : Balance 17124416 16430015 0 33554431 (0) :=
    balance_step 8562208 8215007 0 16777215 0 1 0 1 (0) (0) h25 (by decide)
  have h27 : Balance 34248832 32860031 0 67108863 (0) :=
    balance_step 17124416 16430015 0 33554431 0 1 0 1 (0) (0) h26 (by decide)
  have h28 : Balance 68497664 65720063 0 134217727 (0) :=
    balance_step 34248832 32860031 0 67108863 0 1 0 1 (0) (0) h27 (by decide)
  have h29 : Balance 136995328 131440127 0 268435455 (0) :=
    balance_step 68497664 65720063 0 134217727 0 1 0 1 (0) (0) h28 (by decide)
  have h30 : Balance 273990657 262880254 0 536870911 (0) :=
    balance_step 136995328 131440127 0 268435455 1 0 0 1 (0) (0) h29 (by decide)
  have h31 : Balance 547981314 525760509 0 1073741823 (0) :=
    balance_step 273990657 262880254 0 536870911 0 1 0 1 (0) (0) h30 (by decide)
  have h32 : Balance 1095962629 1051521018 0 2147483647 (0) :=
    balance_step 547981314 525760509 0 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset16 : 1214936737+1051521018 = 118974108+2147483647 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 1 0 0 1 (0) :=
    balance_step 0 0 0 0 1 0 0 1 (0) (0) h1 (by decide)
  have h3 : Balance 2 1 0 3 (0) :=
    balance_step 1 0 0 1 0 1 0 1 (0) (0) h2 (by decide)
  have h4 : Balance 4 3 0 7 (0) :=
    balance_step 2 1 0 3 0 1 0 1 (0) (0) h3 (by decide)
  have h5 : Balance 9 7 0 15 (1) :=
    balance_step 4 3 0 7 1 1 0 1 (0) (1) h4 (by decide)
  have h6 : Balance 18 15 1 31 (1) :=
    balance_step 9 7 0 15 0 1 1 1 (1) (1) h5 (by decide)
  have h7 : Balance 36 31 3 63 (1) :=
    balance_step 18 15 1 31 0 1 1 1 (1) (1) h6 (by decide)
  have h8 : Balance 72 62 7 127 (0) :=
    balance_step 36 31 3 63 0 0 1 1 (1) (0) h7 (by decide)
  have h9 : Balance 144 125 14 255 (0) :=
    balance_step 72 62 7 127 0 1 0 1 (0) (0) h8 (by decide)
  have h10 : Balance 289 250 28 511 (0) :=
    balance_step 144 125 14 255 1 0 0 1 (0) (0) h9 (by decide)
  have h11 : Balance 579 501 56 1023 (1) :=
    balance_step 289 250 28 511 1 1 0 1 (0) (1) h10 (by decide)
  have h12 : Balance 1158 1002 113 2047 (0) :=
    balance_step 579 501 56 1023 0 0 1 1 (1) (0) h11 (by decide)
  have h13 : Balance 2317 2005 226 4095 (1) :=
    balance_step 1158 1002 113 2047 1 1 0 1 (0) (1) h12 (by decide)
  have h14 : Balance 4634 4011 453 8191 (1) :=
    balance_step 2317 2005 226 4095 0 1 1 1 (1) (1) h13 (by decide)
  have h15 : Balance 9269 8022 907 16383 (1) :=
    balance_step 4634 4011 453 8191 1 0 1 1 (1) (1) h14 (by decide)
  have h16 : Balance 18538 16044 1815 32767 (0) :=
    balance_step 9269 8022 907 16383 0 0 1 1 (1) (0) h15 (by decide)
  have h17 : Balance 37076 32089 3630 65535 (0) :=
    balance_step 18538 16044 1815 32767 0 1 0 1 (0) (0) h16 (by decide)
  have h18 : Balance 74153 64179 7261 131071 (0) :=
    balance_step 37076 32089 3630 65535 1 1 1 1 (0) (0) h17 (by decide)
  have h19 : Balance 148307 128359 14523 262143 (0) :=
    balance_step 74153 64179 7261 131071 1 1 1 1 (0) (0) h18 (by decide)
  have h20 : Balance 296615 256718 29046 524287 (0) :=
    balance_step 148307 128359 14523 262143 1 0 0 1 (0) (0) h19 (by decide)
  have h21 : Balance 593230 513437 58092 1048575 (0) :=
    balance_step 296615 256718 29046 524287 0 1 0 1 (0) (0) h20 (by decide)
  have h22 : Balance 1186461 1026875 116185 2097151 (0) :=
    balance_step 593230 513437 58092 1048575 1 1 1 1 (0) (0) h21 (by decide)
  have h23 : Balance 2372923 2053751 232371 4194303 (0) :=
    balance_step 1186461 1026875 116185 2097151 1 1 1 1 (0) (0) h22 (by decide)
  have h24 : Balance 4745846 4107503 464742 8388607 (0) :=
    balance_step 2372923 2053751 232371 4194303 0 1 0 1 (0) (0) h23 (by decide)
  have h25 : Balance 9491693 8215007 929485 16777215 (0) :=
    balance_step 4745846 4107503 464742 8388607 1 1 1 1 (0) (0) h24 (by decide)
  have h26 : Balance 18983386 16430015 1858970 33554431 (0) :=
    balance_step 9491693 8215007 929485 16777215 0 1 0 1 (0) (0) h25 (by decide)
  have h27 : Balance 37966773 32860031 3717940 67108863 (1) :=
    balance_step 18983386 16430015 1858970 33554431 1 1 0 1 (0) (1) h26 (by decide)
  have h28 : Balance 75933546 65720063 7435881 134217727 (1) :=
    balance_step 37966773 32860031 3717940 67108863 0 1 1 1 (1) (1) h27 (by decide)
  have h29 : Balance 151867092 131440127 14871763 268435455 (1) :=
    balance_step 75933546 65720063 7435881 134217727 0 1 1 1 (1) (1) h28 (by decide)
  have h30 : Balance 303734184 262880254 29743527 536870911 (0) :=
    balance_step 151867092 131440127 14871763 268435455 0 0 1 1 (1) (0) h29 (by decide)
  have h31 : Balance 607468368 525760509 59487054 1073741823 (0) :=
    balance_step 303734184 262880254 29743527 536870911 0 1 0 1 (0) (0) h30 (by decide)
  have h32 : Balance 1214936737 1051521018 118974108 2147483647 (0) :=
    balance_step 607468368 525760509 59487054 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset17 : 1546489432+1051521018 = 450526803+2147483647 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 1 0 0 1 (0) :=
    balance_step 0 0 0 0 1 0 0 1 (0) (0) h1 (by decide)
  have h3 : Balance 2 1 0 3 (0) :=
    balance_step 1 0 0 1 0 1 0 1 (0) (0) h2 (by decide)
  have h4 : Balance 5 3 1 7 (0) :=
    balance_step 2 1 0 3 1 1 1 1 (0) (0) h3 (by decide)
  have h5 : Balance 11 7 3 15 (0) :=
    balance_step 5 3 1 7 1 1 1 1 (0) (0) h4 (by decide)
  have h6 : Balance 23 15 6 31 (1) :=
    balance_step 11 7 3 15 1 1 0 1 (0) (1) h5 (by decide)
  have h7 : Balance 46 31 13 63 (1) :=
    balance_step 23 15 6 31 0 1 1 1 (1) (1) h6 (by decide)
  have h8 : Balance 92 62 26 127 (1) :=
    balance_step 46 31 13 63 0 0 0 1 (1) (1) h7 (by decide)
  have h9 : Balance 184 125 53 255 (1) :=
    balance_step 92 62 26 127 0 1 1 1 (1) (1) h8 (by decide)
  have h10 : Balance 368 250 107 511 (0) :=
    balance_step 184 125 53 255 0 0 1 1 (1) (0) h9 (by decide)
  have h11 : Balance 737 501 214 1023 (1) :=
    balance_step 368 250 107 511 1 1 0 1 (0) (1) h10 (by decide)
  have h12 : Balance 1474 1002 429 2047 (0) :=
    balance_step 737 501 214 1023 0 0 1 1 (1) (0) h11 (by decide)
  have h13 : Balance 2949 2005 859 4095 (0) :=
    balance_step 1474 1002 429 2047 1 1 1 1 (0) (0) h12 (by decide)
  have h14 : Balance 5899 4011 1718 8191 (1) :=
    balance_step 2949 2005 859 4095 1 1 0 1 (0) (1) h13 (by decide)
  have h15 : Balance 11798 8022 3437 16383 (0) :=
    balance_step 5899 4011 1718 8191 0 0 1 1 (1) (0) h14 (by decide)
  have h16 : Balance 23597 16044 6874 32767 (0) :=
    balance_step 11798 8022 3437 16383 1 0 0 1 (0) (0) h15 (by decide)
  have h17 : Balance 47195 32089 13748 65535 (1) :=
    balance_step 23597 16044 6874 32767 1 1 0 1 (0) (1) h16 (by decide)
  have h18 : Balance 94390 64179 27497 131071 (1) :=
    balance_step 47195 32089 13748 65535 0 1 1 1 (1) (1) h17 (by decide)
  have h19 : Balance 188780 128359 54995 262143 (1) :=
    balance_step 94390 64179 27497 131071 0 1 1 1 (1) (1) h18 (by decide)
  have h20 : Balance 377560 256718 109991 524287 (0) :=
    balance_step 188780 128359 54995 262143 0 0 1 1 (1) (0) h19 (by decide)
  have h21 : Balance 755121 513437 219983 1048575 (0) :=
    balance_step 377560 256718 109991 524287 1 1 1 1 (0) (0) h20 (by decide)
  have h22 : Balance 1510243 1026875 439967 2097151 (0) :=
    balance_step 755121 513437 219983 1048575 1 1 1 1 (0) (0) h21 (by decide)
  have h23 : Balance 3020487 2053751 879935 4194303 (0) :=
    balance_step 1510243 1026875 439967 2097151 1 1 1 1 (0) (0) h22 (by decide)
  have h24 : Balance 6040974 4107503 1759870 8388607 (0) :=
    balance_step 3020487 2053751 879935 4194303 0 1 0 1 (0) (0) h23 (by decide)
  have h25 : Balance 12081948 8215007 3519740 16777215 (0) :=
    balance_step 6040974 4107503 1759870 8388607 0 1 0 1 (0) (0) h24 (by decide)
  have h26 : Balance 24163897 16430015 7039481 33554431 (0) :=
    balance_step 12081948 8215007 3519740 16777215 1 1 1 1 (0) (0) h25 (by decide)
  have h27 : Balance 48327794 32860031 14078962 67108863 (0) :=
    balance_step 24163897 16430015 7039481 33554431 0 1 0 1 (0) (0) h26 (by decide)
  have h28 : Balance 96655589 65720063 28157925 134217727 (0) :=
    balance_step 48327794 32860031 14078962 67108863 1 1 1 1 (0) (0) h27 (by decide)
  have h29 : Balance 193311179 131440127 56315850 268435455 (1) :=
    balance_step 96655589 65720063 28157925 134217727 1 1 0 1 (0) (1) h28 (by decide)
  have h30 : Balance 386622358 262880254 112631700 536870911 (1) :=
    balance_step 193311179 131440127 56315850 268435455 0 0 0 1 (1) (1) h29 (by decide)
  have h31 : Balance 773244716 525760509 225263401 1073741823 (1) :=
    balance_step 386622358 262880254 112631700 536870911 0 1 1 1 (1) (1) h30 (by decide)
  have h32 : Balance 1546489432 1051521018 450526803 2147483647 (0) :=
    balance_step 773244716 525760509 225263401 1073741823 0 0 1 1 (1) (0) h31 (by decide)
  exact h32
theorem offset18 : 1649667347+1051521018 = 553704718+2147483647 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 1 0 0 1 (0) :=
    balance_step 0 0 0 0 1 0 0 1 (0) (0) h1 (by decide)
  have h3 : Balance 3 1 1 3 (0) :=
    balance_step 1 0 0 1 1 1 1 1 (0) (0) h2 (by decide)
  have h4 : Balance 6 3 2 7 (0) :=
    balance_step 3 1 1 3 0 1 0 1 (0) (0) h3 (by decide)
  have h5 : Balance 12 7 4 15 (0) :=
    balance_step 6 3 2 7 0 1 0 1 (0) (0) h4 (by decide)
  have h6 : Balance 24 15 8 31 (0) :=
    balance_step 12 7 4 15 0 1 0 1 (0) (0) h5 (by decide)
  have h7 : Balance 49 31 16 63 (1) :=
    balance_step 24 15 8 31 1 1 0 1 (0) (1) h6 (by decide)
  have h8 : Balance 98 62 33 127 (0) :=
    balance_step 49 31 16 63 0 0 1 1 (1) (0) h7 (by decide)
  have h9 : Balance 196 125 66 255 (0) :=
    balance_step 98 62 33 127 0 1 0 1 (0) (0) h8 (by decide)
  have h10 : Balance 393 250 132 511 (0) :=
    balance_step 196 125 66 255 1 0 0 1 (0) (0) h9 (by decide)
  have h11 : Balance 786 501 264 1023 (0) :=
    balance_step 393 250 132 511 0 1 0 1 (0) (0) h10 (by decide)
  have h12 : Balance 1573 1002 528 2047 (0) :=
    balance_step 786 501 264 1023 1 0 0 1 (0) (0) h11 (by decide)
  have h13 : Balance 3146 2005 1056 4095 (0) :=
    balance_step 1573 1002 528 2047 0 1 0 1 (0) (0) h12 (by decide)
  have h14 : Balance 6292 4011 2112 8191 (0) :=
    balance_step 3146 2005 1056 4095 0 1 0 1 (0) (0) h13 (by decide)
  have h15 : Balance 12585 8022 4224 16383 (0) :=
    balance_step 6292 4011 2112 8191 1 0 0 1 (0) (0) h14 (by decide)
  have h16 : Balance 25171 16044 8448 32767 (0) :=
    balance_step 12585 8022 4224 16383 1 0 0 1 (0) (0) h15 (by decide)
  have h17 : Balance 50343 32089 16897 65535 (0) :=
    balance_step 25171 16044 8448 32767 1 1 1 1 (0) (0) h16 (by decide)
  have h18 : Balance 100687 64179 33795 131071 (0) :=
    balance_step 50343 32089 16897 65535 1 1 1 1 (0) (0) h17 (by decide)
  have h19 : Balance 201375 128359 67590 262143 (1) :=
    balance_step 100687 64179 33795 131071 1 1 0 1 (0) (1) h18 (by decide)
  have h20 : Balance 402750 256718 135181 524287 (0) :=
    balance_step 201375 128359 67590 262143 0 0 1 1 (1) (0) h19 (by decide)
  have h21 : Balance 805501 513437 270363 1048575 (0) :=
    balance_step 402750 256718 135181 524287 1 1 1 1 (0) (0) h20 (by decide)
  have h22 : Balance 1611003 1026875 540727 2097151 (0) :=
    balance_step 805501 513437 270363 1048575 1 1 1 1 (0) (0) h21 (by decide)
  have h23 : Balance 3222006 2053751 1081454 4194303 (0) :=
    balance_step 1611003 1026875 540727 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 6444013 4107503 2162909 8388607 (0) :=
    balance_step 3222006 2053751 1081454 4194303 1 1 1 1 (0) (0) h23 (by decide)
  have h25 : Balance 12888026 8215007 4325818 16777215 (0) :=
    balance_step 6444013 4107503 2162909 8388607 0 1 0 1 (0) (0) h24 (by decide)
  have h26 : Balance 25776052 16430015 8651636 33554431 (0) :=
    balance_step 12888026 8215007 4325818 16777215 0 1 0 1 (0) (0) h25 (by decide)
  have h27 : Balance 51552104 32860031 17303272 67108863 (0) :=
    balance_step 25776052 16430015 8651636 33554431 0 1 0 1 (0) (0) h26 (by decide)
  have h28 : Balance 103104209 65720063 34606544 134217727 (1) :=
    balance_step 51552104 32860031 17303272 67108863 1 1 0 1 (0) (1) h27 (by decide)
  have h29 : Balance 206208418 131440127 69213089 268435455 (1) :=
    balance_step 103104209 65720063 34606544 134217727 0 1 1 1 (1) (1) h28 (by decide)
  have h30 : Balance 412416836 262880254 138426179 536870911 (0) :=
    balance_step 206208418 131440127 69213089 268435455 0 0 1 1 (1) (0) h29 (by decide)
  have h31 : Balance 824833673 525760509 276852359 1073741823 (0) :=
    balance_step 412416836 262880254 138426179 536870911 1 1 1 1 (0) (0) h30 (by decide)
  have h32 : Balance 1649667347 1051521018 553704718 2147483647 (0) :=
    balance_step 824833673 525760509 276852359 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset19 : 1657047221+1051521018 = 561084592+2147483647 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 1 0 0 1 (0) :=
    balance_step 0 0 0 0 1 0 0 1 (0) (0) h1 (by decide)
  have h3 : Balance 3 1 1 3 (0) :=
    balance_step 1 0 0 1 1 1 1 1 (0) (0) h2 (by decide)
  have h4 : Balance 6 3 2 7 (0) :=
    balance_step 3 1 1 3 0 1 0 1 (0) (0) h3 (by decide)
  have h5 : Balance 12 7 4 15 (0) :=
    balance_step 6 3 2 7 0 1 0 1 (0) (0) h4 (by decide)
  have h6 : Balance 24 15 8 31 (0) :=
    balance_step 12 7 4 15 0 1 0 1 (0) (0) h5 (by decide)
  have h7 : Balance 49 31 16 63 (1) :=
    balance_step 24 15 8 31 1 1 0 1 (0) (1) h6 (by decide)
  have h8 : Balance 98 62 33 127 (0) :=
    balance_step 49 31 16 63 0 0 1 1 (1) (0) h7 (by decide)
  have h9 : Balance 197 125 66 255 (1) :=
    balance_step 98 62 33 127 1 1 0 1 (0) (1) h8 (by decide)
  have h10 : Balance 395 250 133 511 (1) :=
    balance_step 197 125 66 255 1 0 1 1 (1) (1) h9 (by decide)
  have h11 : Balance 790 501 267 1023 (1) :=
    balance_step 395 250 133 511 0 1 1 1 (1) (1) h10 (by decide)
  have h12 : Balance 1580 1002 535 2047 (0) :=
    balance_step 790 501 267 1023 0 0 1 1 (1) (0) h11 (by decide)
  have h13 : Balance 3160 2005 1070 4095 (0) :=
    balance_step 1580 1002 535 2047 0 1 0 1 (0) (0) h12 (by decide)
  have h14 : Balance 6321 4011 2140 8191 (1) :=
    balance_step 3160 2005 1070 4095 1 1 0 1 (0) (1) h13 (by decide)
  have h15 : Balance 12642 8022 4280 16383 (1) :=
    balance_step 6321 4011 2140 8191 0 0 0 1 (1) (1) h14 (by decide)
  have h16 : Balance 25284 16044 8561 32767 (0) :=
    balance_step 12642 8022 4280 16383 0 0 1 1 (1) (0) h15 (by decide)
  have h17 : Balance 50569 32089 17122 65535 (1) :=
    balance_step 25284 16044 8561 32767 1 1 0 1 (0) (1) h16 (by decide)
  have h18 : Balance 101138 64179 34245 131071 (1) :=
    balance_step 50569 32089 17122 65535 0 1 1 1 (1) (1) h17 (by decide)
  have h19 : Balance 202276 128359 68491 262143 (1) :=
    balance_step 101138 64179 34245 131071 0 1 1 1 (1) (1) h18 (by decide)
  have h20 : Balance 404552 256718 136983 524287 (0) :=
    balance_step 202276 128359 68491 262143 0 0 1 1 (1) (0) h19 (by decide)
  have h21 : Balance 809105 513437 273967 1048575 (0) :=
    balance_step 404552 256718 136983 524287 1 1 1 1 (0) (0) h20 (by decide)
  have h22 : Balance 1618210 1026875 547934 2097151 (0) :=
    balance_step 809105 513437 273967 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 3236420 2053751 1095868 4194303 (0) :=
    balance_step 1618210 1026875 547934 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 6472840 4107503 2191736 8388607 (0) :=
    balance_step 3236420 2053751 1095868 4194303 0 1 0 1 (0) (0) h23 (by decide)
  have h25 : Balance 12945681 8215007 4383473 16777215 (0) :=
    balance_step 6472840 4107503 2191736 8388607 1 1 1 1 (0) (0) h24 (by decide)
  have h26 : Balance 25891362 16430015 8766946 33554431 (0) :=
    balance_step 12945681 8215007 4383473 16777215 0 1 0 1 (0) (0) h25 (by decide)
  have h27 : Balance 51782725 32860031 17533893 67108863 (0) :=
    balance_step 25891362 16430015 8766946 33554431 1 1 1 1 (0) (0) h26 (by decide)
  have h28 : Balance 103565451 65720063 35067787 134217727 (0) :=
    balance_step 51782725 32860031 17533893 67108863 1 1 1 1 (0) (0) h27 (by decide)
  have h29 : Balance 207130902 131440127 70135574 268435455 (0) :=
    balance_step 103565451 65720063 35067787 134217727 0 1 0 1 (0) (0) h28 (by decide)
  have h30 : Balance 414261805 262880254 140271148 536870911 (0) :=
    balance_step 207130902 131440127 70135574 268435455 1 0 0 1 (0) (0) h29 (by decide)
  have h31 : Balance 828523610 525760509 280542296 1073741823 (0) :=
    balance_step 414261805 262880254 140271148 536870911 0 1 0 1 (0) (0) h30 (by decide)
  have h32 : Balance 1657047221 1051521018 561084592 2147483647 (0) :=
    balance_step 828523610 525760509 280542296 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset20 : 1761530072+1051521018 = 665567443+2147483647 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 1 0 0 1 (0) :=
    balance_step 0 0 0 0 1 0 0 1 (0) (0) h1 (by decide)
  have h3 : Balance 3 1 1 3 (0) :=
    balance_step 1 0 0 1 1 1 1 1 (0) (0) h2 (by decide)
  have h4 : Balance 6 3 2 7 (0) :=
    balance_step 3 1 1 3 0 1 0 1 (0) (0) h3 (by decide)
  have h5 : Balance 13 7 4 15 (1) :=
    balance_step 6 3 2 7 1 1 0 1 (0) (1) h4 (by decide)
  have h6 : Balance 26 15 9 31 (1) :=
    balance_step 13 7 4 15 0 1 1 1 (1) (1) h5 (by decide)
  have h7 : Balance 52 31 19 63 (1) :=
    balance_step 26 15 9 31 0 1 1 1 (1) (1) h6 (by decide)
  have h8 : Balance 104 62 39 127 (0) :=
    balance_step 52 31 19 63 0 0 1 1 (1) (0) h7 (by decide)
  have h9 : Balance 209 125 79 255 (0) :=
    balance_step 104 62 39 127 1 1 1 1 (0) (0) h8 (by decide)
  have h10 : Balance 419 250 158 511 (0) :=
    balance_step 209 125 79 255 1 0 0 1 (0) (0) h9 (by decide)
  have h11 : Balance 839 501 317 1023 (0) :=
    balance_step 419 250 158 511 1 1 1 1 (0) (0) h10 (by decide)
  have h12 : Balance 1679 1002 634 2047 (0) :=
    balance_step 839 501 317 1023 1 0 0 1 (0) (0) h11 (by decide)
  have h13 : Balance 3359 2005 1269 4095 (0) :=
    balance_step 1679 1002 634 2047 1 1 1 1 (0) (0) h12 (by decide)
  have h14 : Balance 6719 4011 2538 8191 (1) :=
    balance_step 3359 2005 1269 4095 1 1 0 1 (0) (1) h13 (by decide)
  have h15 : Balance 13439 8022 5077 16383 (1) :=
    balance_step 6719 4011 2538 8191 1 0 1 1 (1) (1) h14 (by decide)
  have h16 : Balance 26878 16044 10155 32767 (0) :=
    balance_step 13439 8022 5077 16383 0 0 1 1 (1) (0) h15 (by decide)
  have h17 : Balance 53757 32089 20311 65535 (0) :=
    balance_step 26878 16044 10155 32767 1 1 1 1 (0) (0) h16 (by decide)
  have h18 : Balance 107515 64179 40623 131071 (0) :=
    balance_step 53757 32089 20311 65535 1 1 1 1 (0) (0) h17 (by decide)
  have h19 : Balance 215030 128359 81246 262143 (0) :=
    balance_step 107515 64179 40623 131071 0 1 0 1 (0) (0) h18 (by decide)
  have h20 : Balance 430061 256718 162492 524287 (0) :=
    balance_step 215030 128359 81246 262143 1 0 0 1 (0) (0) h19 (by decide)
  have h21 : Balance 860122 513437 324984 1048575 (0) :=
    balance_step 430061 256718 162492 524287 0 1 0 1 (0) (0) h20 (by decide)
  have h22 : Balance 1720244 1026875 649968 2097151 (0) :=
    balance_step 860122 513437 324984 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 3440488 2053751 1299936 4194303 (0) :=
    balance_step 1720244 1026875 649968 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 6880976 4107503 2599872 8388607 (0) :=
    balance_step 3440488 2053751 1299936 4194303 0 1 0 1 (0) (0) h23 (by decide)
  have h25 : Balance 13761953 8215007 5199745 16777215 (0) :=
    balance_step 6880976 4107503 2599872 8388607 1 1 1 1 (0) (0) h24 (by decide)
  have h26 : Balance 27523907 16430015 10399491 33554431 (0) :=
    balance_step 13761953 8215007 5199745 16777215 1 1 1 1 (0) (0) h25 (by decide)
  have h27 : Balance 55047814 32860031 20798982 67108863 (0) :=
    balance_step 27523907 16430015 10399491 33554431 0 1 0 1 (0) (0) h26 (by decide)
  have h28 : Balance 110095629 65720063 41597965 134217727 (0) :=
    balance_step 55047814 32860031 20798982 67108863 1 1 1 1 (0) (0) h27 (by decide)
  have h29 : Balance 220191259 131440127 83195930 268435455 (1) :=
    balance_step 110095629 65720063 41597965 134217727 1 1 0 1 (0) (1) h28 (by decide)
  have h30 : Balance 440382518 262880254 166391860 536870911 (1) :=
    balance_step 220191259 131440127 83195930 268435455 0 0 0 1 (1) (1) h29 (by decide)
  have h31 : Balance 880765036 525760509 332783721 1073741823 (1) :=
    balance_step 440382518 262880254 166391860 536870911 0 1 1 1 (1) (1) h30 (by decide)
  have h32 : Balance 1761530072 1051521018 665567443 2147483647 (0) :=
    balance_step 880765036 525760509 332783721 1073741823 0 0 1 1 (1) (0) h31 (by decide)
  exact h32
theorem offset21 : 1764668891+1051521018 = 668706262+2147483647 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 1 0 0 1 (0) :=
    balance_step 0 0 0 0 1 0 0 1 (0) (0) h1 (by decide)
  have h3 : Balance 3 1 1 3 (0) :=
    balance_step 1 0 0 1 1 1 1 1 (0) (0) h2 (by decide)
  have h4 : Balance 6 3 2 7 (0) :=
    balance_step 3 1 1 3 0 1 0 1 (0) (0) h3 (by decide)
  have h5 : Balance 13 7 4 15 (1) :=
    balance_step 6 3 2 7 1 1 0 1 (0) (1) h4 (by decide)
  have h6 : Balance 26 15 9 31 (1) :=
    balance_step 13 7 4 15 0 1 1 1 (1) (1) h5 (by decide)
  have h7 : Balance 52 31 19 63 (1) :=
    balance_step 26 15 9 31 0 1 1 1 (1) (1) h6 (by decide)
  have h8 : Balance 105 62 39 127 (1) :=
    balance_step 52 31 19 63 1 0 1 1 (1) (1) h7 (by decide)
  have h9 : Balance 210 125 79 255 (1) :=
    balance_step 105 62 39 127 0 1 1 1 (1) (1) h8 (by decide)
  have h10 : Balance 420 250 159 511 (0) :=
    balance_step 210 125 79 255 0 0 1 1 (1) (0) h9 (by decide)
  have h11 : Balance 841 501 318 1023 (1) :=
    balance_step 420 250 159 511 1 1 0 1 (0) (1) h10 (by decide)
  have h12 : Balance 1682 1002 637 2047 (0) :=
    balance_step 841 501 318 1023 0 0 1 1 (1) (0) h11 (by decide)
  have h13 : Balance 3365 2005 1275 4095 (0) :=
    balance_step 1682 1002 637 2047 1 1 1 1 (0) (0) h12 (by decide)
  have h14 : Balance 6731 4011 2550 8191 (1) :=
    balance_step 3365 2005 1275 4095 1 1 0 1 (0) (1) h13 (by decide)
  have h15 : Balance 13463 8022 5101 16383 (1) :=
    balance_step 6731 4011 2550 8191 1 0 1 1 (1) (1) h14 (by decide)
  have h16 : Balance 26926 16044 10203 32767 (0) :=
    balance_step 13463 8022 5101 16383 0 0 1 1 (1) (0) h15 (by decide)
  have h17 : Balance 53853 32089 20407 65535 (0) :=
    balance_step 26926 16044 10203 32767 1 1 1 1 (0) (0) h16 (by decide)
  have h18 : Balance 107706 64179 40814 131071 (0) :=
    balance_step 53853 32089 20407 65535 0 1 0 1 (0) (0) h17 (by decide)
  have h19 : Balance 215413 128359 81629 262143 (0) :=
    balance_step 107706 64179 40814 131071 1 1 1 1 (0) (0) h18 (by decide)
  have h20 : Balance 430827 256718 163258 524287 (0) :=
    balance_step 215413 128359 81629 262143 1 0 0 1 (0) (0) h19 (by decide)
  have h21 : Balance 861654 513437 326516 1048575 (0) :=
    balance_step 430827 256718 163258 524287 0 1 0 1 (0) (0) h20 (by decide)
  have h22 : Balance 1723309 1026875 653033 2097151 (0) :=
    balance_step 861654 513437 326516 1048575 1 1 1 1 (0) (0) h21 (by decide)
  have h23 : Balance 3446618 2053751 1306066 4194303 (0) :=
    balance_step 1723309 1026875 653033 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 6893237 4107503 2612133 8388607 (0) :=
    balance_step 3446618 2053751 1306066 4194303 1 1 1 1 (0) (0) h23 (by decide)
  have h25 : Balance 13786475 8215007 5224267 16777215 (0) :=
    balance_step 6893237 4107503 2612133 8388607 1 1 1 1 (0) (0) h24 (by decide)
  have h26 : Balance 27572951 16430015 10448535 33554431 (0) :=
    balance_step 13786475 8215007 5224267 16777215 1 1 1 1 (0) (0) h25 (by decide)
  have h27 : Balance 55145902 32860031 20897070 67108863 (0) :=
    balance_step 27572951 16430015 10448535 33554431 0 1 0 1 (0) (0) h26 (by decide)
  have h28 : Balance 110291805 65720063 41794141 134217727 (0) :=
    balance_step 55145902 32860031 20897070 67108863 1 1 1 1 (0) (0) h27 (by decide)
  have h29 : Balance 220583611 131440127 83588282 268435455 (1) :=
    balance_step 110291805 65720063 41794141 134217727 1 1 0 1 (0) (1) h28 (by decide)
  have h30 : Balance 441167222 262880254 167176565 536870911 (0) :=
    balance_step 220583611 131440127 83588282 268435455 0 0 1 1 (1) (0) h29 (by decide)
  have h31 : Balance 882334445 525760509 334353131 1073741823 (0) :=
    balance_step 441167222 262880254 167176565 536870911 1 1 1 1 (0) (0) h30 (by decide)
  have h32 : Balance 1764668891 1051521018 668706262 2147483647 (0) :=
    balance_step 882334445 525760509 334353131 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset22 : 1807663260+1051521018 = 711700631+2147483647 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 1 0 0 1 (0) :=
    balance_step 0 0 0 0 1 0 0 1 (0) (0) h1 (by decide)
  have h3 : Balance 3 1 1 3 (0) :=
    balance_step 1 0 0 1 1 1 1 1 (0) (0) h2 (by decide)
  have h4 : Balance 6 3 2 7 (0) :=
    balance_step 3 1 1 3 0 1 0 1 (0) (0) h3 (by decide)
  have h5 : Balance 13 7 5 15 (0) :=
    balance_step 6 3 2 7 1 1 1 1 (0) (0) h4 (by decide)
  have h6 : Balance 26 15 10 31 (0) :=
    balance_step 13 7 5 15 0 1 0 1 (0) (0) h5 (by decide)
  have h7 : Balance 53 31 21 63 (0) :=
    balance_step 26 15 10 31 1 1 1 1 (0) (0) h6 (by decide)
  have h8 : Balance 107 62 42 127 (0) :=
    balance_step 53 31 21 63 1 0 0 1 (0) (0) h7 (by decide)
  have h9 : Balance 215 125 84 255 (1) :=
    balance_step 107 62 42 127 1 1 0 1 (0) (1) h8 (by decide)
  have h10 : Balance 430 250 169 511 (0) :=
    balance_step 215 125 84 255 0 0 1 1 (1) (0) h9 (by decide)
  have h11 : Balance 861 501 339 1023 (0) :=
    balance_step 430 250 169 511 1 1 1 1 (0) (0) h10 (by decide)
  have h12 : Balance 1723 1002 678 2047 (0) :=
    balance_step 861 501 339 1023 1 0 0 1 (0) (0) h11 (by decide)
  have h13 : Balance 3447 2005 1357 4095 (0) :=
    balance_step 1723 1002 678 2047 1 1 1 1 (0) (0) h12 (by decide)
  have h14 : Balance 6895 4011 2714 8191 (1) :=
    balance_step 3447 2005 1357 4095 1 1 0 1 (0) (1) h13 (by decide)
  have h15 : Balance 13791 8022 5429 16383 (1) :=
    balance_step 6895 4011 2714 8191 1 0 1 1 (1) (1) h14 (by decide)
  have h16 : Balance 27582 16044 10859 32767 (0) :=
    balance_step 13791 8022 5429 16383 0 0 1 1 (1) (0) h15 (by decide)
  have h17 : Balance 55165 32089 21719 65535 (0) :=
    balance_step 27582 16044 10859 32767 1 1 1 1 (0) (0) h16 (by decide)
  have h18 : Balance 110331 64179 43438 131071 (1) :=
    balance_step 55165 32089 21719 65535 1 1 0 1 (0) (1) h17 (by decide)
  have h19 : Balance 220662 128359 86877 262143 (1) :=
    balance_step 110331 64179 43438 131071 0 1 1 1 (1) (1) h18 (by decide)
  have h20 : Balance 441324 256718 173755 524287 (0) :=
    balance_step 220662 128359 86877 262143 0 0 1 1 (1) (0) h19 (by decide)
  have h21 : Balance 882648 513437 347510 1048575 (0) :=
    balance_step 441324 256718 173755 524287 0 1 0 1 (0) (0) h20 (by decide)
  have h22 : Balance 1765296 1026875 695020 2097151 (0) :=
    balance_step 882648 513437 347510 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 3530592 2053751 1390040 4194303 (0) :=
    balance_step 1765296 1026875 695020 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 7061184 4107503 2780080 8388607 (0) :=
    balance_step 3530592 2053751 1390040 4194303 0 1 0 1 (0) (0) h23 (by decide)
  have h25 : Balance 14122369 8215007 5560161 16777215 (0) :=
    balance_step 7061184 4107503 2780080 8388607 1 1 1 1 (0) (0) h24 (by decide)
  have h26 : Balance 28244738 16430015 11120322 33554431 (0) :=
    balance_step 14122369 8215007 5560161 16777215 0 1 0 1 (0) (0) h25 (by decide)
  have h27 : Balance 56489476 32860031 22240644 67108863 (0) :=
    balance_step 28244738 16430015 11120322 33554431 0 1 0 1 (0) (0) h26 (by decide)
  have h28 : Balance 112978953 65720063 44481289 134217727 (0) :=
    balance_step 56489476 32860031 22240644 67108863 1 1 1 1 (0) (0) h27 (by decide)
  have h29 : Balance 225957907 131440127 88962578 268435455 (1) :=
    balance_step 112978953 65720063 44481289 134217727 1 1 0 1 (0) (1) h28 (by decide)
  have h30 : Balance 451915815 262880254 177925157 536870911 (1) :=
    balance_step 225957907 131440127 88962578 268435455 1 0 1 1 (1) (1) h29 (by decide)
  have h31 : Balance 903831630 525760509 355850315 1073741823 (1) :=
    balance_step 451915815 262880254 177925157 536870911 0 1 1 1 (1) (1) h30 (by decide)
  have h32 : Balance 1807663260 1051521018 711700631 2147483647 (0) :=
    balance_step 903831630 525760509 355850315 1073741823 0 0 1 1 (1) (0) h31 (by decide)
  exact h32
theorem offset23 : 1836937261+1051521018 = 740974632+2147483647 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 1 0 0 1 (0) :=
    balance_step 0 0 0 0 1 0 0 1 (0) (0) h1 (by decide)
  have h3 : Balance 3 1 1 3 (0) :=
    balance_step 1 0 0 1 1 1 1 1 (0) (0) h2 (by decide)
  have h4 : Balance 6 3 2 7 (0) :=
    balance_step 3 1 1 3 0 1 0 1 (0) (0) h3 (by decide)
  have h5 : Balance 13 7 5 15 (0) :=
    balance_step 6 3 2 7 1 1 1 1 (0) (0) h4 (by decide)
  have h6 : Balance 27 15 11 31 (0) :=
    balance_step 13 7 5 15 1 1 1 1 (0) (0) h5 (by decide)
  have h7 : Balance 54 31 22 63 (0) :=
    balance_step 27 15 11 31 0 1 0 1 (0) (0) h6 (by decide)
  have h8 : Balance 109 62 44 127 (0) :=
    balance_step 54 31 22 63 1 0 0 1 (0) (0) h7 (by decide)
  have h9 : Balance 218 125 88 255 (0) :=
    balance_step 109 62 44 127 0 1 0 1 (0) (0) h8 (by decide)
  have h10 : Balance 437 250 176 511 (0) :=
    balance_step 218 125 88 255 1 0 0 1 (0) (0) h9 (by decide)
  have h11 : Balance 875 501 353 1023 (0) :=
    balance_step 437 250 176 511 1 1 1 1 (0) (0) h10 (by decide)
  have h12 : Balance 1751 1002 706 2047 (0) :=
    balance_step 875 501 353 1023 1 0 0 1 (0) (0) h11 (by decide)
  have h13 : Balance 3503 2005 1413 4095 (0) :=
    balance_step 1751 1002 706 2047 1 1 1 1 (0) (0) h12 (by decide)
  have h14 : Balance 7007 4011 2826 8191 (1) :=
    balance_step 3503 2005 1413 4095 1 1 0 1 (0) (1) h13 (by decide)
  have h15 : Balance 14014 8022 5653 16383 (0) :=
    balance_step 7007 4011 2826 8191 0 0 1 1 (1) (0) h14 (by decide)
  have h16 : Balance 28029 16044 11306 32767 (0) :=
    balance_step 14014 8022 5653 16383 1 0 0 1 (0) (0) h15 (by decide)
  have h17 : Balance 56058 32089 22612 65535 (0) :=
    balance_step 28029 16044 11306 32767 0 1 0 1 (0) (0) h16 (by decide)
  have h18 : Balance 112117 64179 45225 131071 (0) :=
    balance_step 56058 32089 22612 65535 1 1 1 1 (0) (0) h17 (by decide)
  have h19 : Balance 224235 128359 90451 262143 (0) :=
    balance_step 112117 64179 45225 131071 1 1 1 1 (0) (0) h18 (by decide)
  have h20 : Balance 448471 256718 180902 524287 (0) :=
    balance_step 224235 128359 90451 262143 1 0 0 1 (0) (0) h19 (by decide)
  have h21 : Balance 896942 513437 361804 1048575 (0) :=
    balance_step 448471 256718 180902 524287 0 1 0 1 (0) (0) h20 (by decide)
  have h22 : Balance 1793884 1026875 723608 2097151 (0) :=
    balance_step 896942 513437 361804 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 3587768 2053751 1447216 4194303 (0) :=
    balance_step 1793884 1026875 723608 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 7175536 4107503 2894432 8388607 (0) :=
    balance_step 3587768 2053751 1447216 4194303 0 1 0 1 (0) (0) h23 (by decide)
  have h25 : Balance 14351072 8215007 5788864 16777215 (0) :=
    balance_step 7175536 4107503 2894432 8388607 0 1 0 1 (0) (0) h24 (by decide)
  have h26 : Balance 28702144 16430015 11577728 33554431 (0) :=
    balance_step 14351072 8215007 5788864 16777215 0 1 0 1 (0) (0) h25 (by decide)
  have h27 : Balance 57404289 32860031 23155457 67108863 (0) :=
    balance_step 28702144 16430015 11577728 33554431 1 1 1 1 (0) (0) h26 (by decide)
  have h28 : Balance 114808578 65720063 46310914 134217727 (0) :=
    balance_step 57404289 32860031 23155457 67108863 0 1 0 1 (0) (0) h27 (by decide)
  have h29 : Balance 229617157 131440127 92621829 268435455 (0) :=
    balance_step 114808578 65720063 46310914 134217727 1 1 1 1 (0) (0) h28 (by decide)
  have h30 : Balance 459234315 262880254 185243658 536870911 (0) :=
    balance_step 229617157 131440127 92621829 268435455 1 0 0 1 (0) (0) h29 (by decide)
  have h31 : Balance 918468630 525760509 370487316 1073741823 (0) :=
    balance_step 459234315 262880254 185243658 536870911 0 1 0 1 (0) (0) h30 (by decide)
  have h32 : Balance 1836937261 1051521018 740974632 2147483647 (0) :=
    balance_step 918468630 525760509 370487316 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset24 : 1841894216+1051521018 = 745931587+2147483647 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 1 0 0 1 (0) :=
    balance_step 0 0 0 0 1 0 0 1 (0) (0) h1 (by decide)
  have h3 : Balance 3 1 1 3 (0) :=
    balance_step 1 0 0 1 1 1 1 1 (0) (0) h2 (by decide)
  have h4 : Balance 6 3 2 7 (0) :=
    balance_step 3 1 1 3 0 1 0 1 (0) (0) h3 (by decide)
  have h5 : Balance 13 7 5 15 (0) :=
    balance_step 6 3 2 7 1 1 1 1 (0) (0) h4 (by decide)
  have h6 : Balance 27 15 11 31 (0) :=
    balance_step 13 7 5 15 1 1 1 1 (0) (0) h5 (by decide)
  have h7 : Balance 54 31 22 63 (0) :=
    balance_step 27 15 11 31 0 1 0 1 (0) (0) h6 (by decide)
  have h8 : Balance 109 62 44 127 (0) :=
    balance_step 54 31 22 63 1 0 0 1 (0) (0) h7 (by decide)
  have h9 : Balance 219 125 88 255 (1) :=
    balance_step 109 62 44 127 1 1 0 1 (0) (1) h8 (by decide)
  have h10 : Balance 439 250 177 511 (1) :=
    balance_step 219 125 88 255 1 0 1 1 (1) (1) h9 (by decide)
  have h11 : Balance 878 501 355 1023 (1) :=
    balance_step 439 250 177 511 0 1 1 1 (1) (1) h10 (by decide)
  have h12 : Balance 1756 1002 711 2047 (0) :=
    balance_step 878 501 355 1023 0 0 1 1 (1) (0) h11 (by decide)
  have h13 : Balance 3513 2005 1422 4095 (1) :=
    balance_step 1756 1002 711 2047 1 1 0 1 (0) (1) h12 (by decide)
  have h14 : Balance 7026 4011 2845 8191 (1) :=
    balance_step 3513 2005 1422 4095 0 1 1 1 (1) (1) h13 (by decide)
  have h15 : Balance 14052 8022 5691 16383 (0) :=
    balance_step 7026 4011 2845 8191 0 0 1 1 (1) (0) h14 (by decide)
  have h16 : Balance 28105 16044 11382 32767 (0) :=
    balance_step 14052 8022 5691 16383 1 0 0 1 (0) (0) h15 (by decide)
  have h17 : Balance 56210 32089 22764 65535 (0) :=
    balance_step 28105 16044 11382 32767 0 1 0 1 (0) (0) h16 (by decide)
  have h18 : Balance 112420 64179 45528 131071 (0) :=
    balance_step 56210 32089 22764 65535 0 1 0 1 (0) (0) h17 (by decide)
  have h19 : Balance 224840 128359 91056 262143 (0) :=
    balance_step 112420 64179 45528 131071 0 1 0 1 (0) (0) h18 (by decide)
  have h20 : Balance 449681 256718 182112 524287 (0) :=
    balance_step 224840 128359 91056 262143 1 0 0 1 (0) (0) h19 (by decide)
  have h21 : Balance 899362 513437 364224 1048575 (0) :=
    balance_step 449681 256718 182112 524287 0 1 0 1 (0) (0) h20 (by decide)
  have h22 : Balance 1798724 1026875 728448 2097151 (0) :=
    balance_step 899362 513437 364224 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 3597449 2053751 1456897 4194303 (0) :=
    balance_step 1798724 1026875 728448 2097151 1 1 1 1 (0) (0) h22 (by decide)
  have h24 : Balance 7194899 4107503 2913795 8388607 (0) :=
    balance_step 3597449 2053751 1456897 4194303 1 1 1 1 (0) (0) h23 (by decide)
  have h25 : Balance 14389798 8215007 5827590 16777215 (0) :=
    balance_step 7194899 4107503 2913795 8388607 0 1 0 1 (0) (0) h24 (by decide)
  have h26 : Balance 28779597 16430015 11655181 33554431 (0) :=
    balance_step 14389798 8215007 5827590 16777215 1 1 1 1 (0) (0) h25 (by decide)
  have h27 : Balance 57559194 32860031 23310362 67108863 (0) :=
    balance_step 28779597 16430015 11655181 33554431 0 1 0 1 (0) (0) h26 (by decide)
  have h28 : Balance 115118388 65720063 46620724 134217727 (0) :=
    balance_step 57559194 32860031 23310362 67108863 0 1 0 1 (0) (0) h27 (by decide)
  have h29 : Balance 230236777 131440127 93241448 268435455 (1) :=
    balance_step 115118388 65720063 46620724 134217727 1 1 0 1 (0) (1) h28 (by decide)
  have h30 : Balance 460473554 262880254 186482896 536870911 (1) :=
    balance_step 230236777 131440127 93241448 268435455 0 0 0 1 (1) (1) h29 (by decide)
  have h31 : Balance 920947108 525760509 372965793 1073741823 (1) :=
    balance_step 460473554 262880254 186482896 536870911 0 1 1 1 (1) (1) h30 (by decide)
  have h32 : Balance 1841894216 1051521018 745931587 2147483647 (0) :=
    balance_step 920947108 525760509 372965793 1073741823 0 0 1 1 (1) (0) h31 (by decide)
  exact h32
theorem offset25 : 2054173171+1051521018 = 958210542+2147483647 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 1 0 0 1 (0) :=
    balance_step 0 0 0 0 1 0 0 1 (0) (0) h1 (by decide)
  have h3 : Balance 3 1 1 3 (0) :=
    balance_step 1 0 0 1 1 1 1 1 (0) (0) h2 (by decide)
  have h4 : Balance 7 3 3 7 (0) :=
    balance_step 3 1 1 3 1 1 1 1 (0) (0) h3 (by decide)
  have h5 : Balance 15 7 7 15 (0) :=
    balance_step 7 3 3 7 1 1 1 1 (0) (0) h4 (by decide)
  have h6 : Balance 30 15 14 31 (0) :=
    balance_step 15 7 7 15 0 1 0 1 (0) (0) h5 (by decide)
  have h7 : Balance 61 31 28 63 (1) :=
    balance_step 30 15 14 31 1 1 0 1 (0) (1) h6 (by decide)
  have h8 : Balance 122 62 57 127 (0) :=
    balance_step 61 31 28 63 0 0 1 1 (1) (0) h7 (by decide)
  have h9 : Balance 244 125 114 255 (0) :=
    balance_step 122 62 57 127 0 1 0 1 (0) (0) h8 (by decide)
  have h10 : Balance 489 250 228 511 (0) :=
    balance_step 244 125 114 255 1 0 0 1 (0) (0) h9 (by decide)
  have h11 : Balance 979 501 456 1023 (1) :=
    balance_step 489 250 228 511 1 1 0 1 (0) (1) h10 (by decide)
  have h12 : Balance 1959 1002 913 2047 (1) :=
    balance_step 979 501 456 1023 1 0 1 1 (1) (1) h11 (by decide)
  have h13 : Balance 3918 2005 1827 4095 (1) :=
    balance_step 1959 1002 913 2047 0 1 1 1 (1) (1) h12 (by decide)
  have h14 : Balance 7836 4011 3655 8191 (1) :=
    balance_step 3918 2005 1827 4095 0 1 1 1 (1) (1) h13 (by decide)
  have h15 : Balance 15672 8022 7310 16383 (1) :=
    balance_step 7836 4011 3655 8191 0 0 0 1 (1) (1) h14 (by decide)
  have h16 : Balance 31344 16044 14621 32767 (0) :=
    balance_step 15672 8022 7310 16383 0 0 1 1 (1) (0) h15 (by decide)
  have h17 : Balance 62688 32089 29242 65535 (0) :=
    balance_step 31344 16044 14621 32767 0 1 0 1 (0) (0) h16 (by decide)
  have h18 : Balance 125376 64179 58484 131071 (0) :=
    balance_step 62688 32089 29242 65535 0 1 0 1 (0) (0) h17 (by decide)
  have h19 : Balance 250753 128359 116969 262143 (0) :=
    balance_step 125376 64179 58484 131071 1 1 1 1 (0) (0) h18 (by decide)
  have h20 : Balance 501507 256718 233938 524287 (0) :=
    balance_step 250753 128359 116969 262143 1 0 0 1 (0) (0) h19 (by decide)
  have h21 : Balance 1003014 513437 467876 1048575 (0) :=
    balance_step 501507 256718 233938 524287 0 1 0 1 (0) (0) h20 (by decide)
  have h22 : Balance 2006028 1026875 935752 2097151 (0) :=
    balance_step 1003014 513437 467876 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 4012056 2053751 1871504 4194303 (0) :=
    balance_step 2006028 1026875 935752 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 8024113 4107503 3743009 8388607 (0) :=
    balance_step 4012056 2053751 1871504 4194303 1 1 1 1 (0) (0) h23 (by decide)
  have h25 : Balance 16048227 8215007 7486019 16777215 (0) :=
    balance_step 8024113 4107503 3743009 8388607 1 1 1 1 (0) (0) h24 (by decide)
  have h26 : Balance 32096455 16430015 14972039 33554431 (0) :=
    balance_step 16048227 8215007 7486019 16777215 1 1 1 1 (0) (0) h25 (by decide)
  have h27 : Balance 64192911 32860031 29944079 67108863 (0) :=
    balance_step 32096455 16430015 14972039 33554431 1 1 1 1 (0) (0) h26 (by decide)
  have h28 : Balance 128385823 65720063 59888158 134217727 (1) :=
    balance_step 64192911 32860031 29944079 67108863 1 1 0 1 (0) (1) h27 (by decide)
  have h29 : Balance 256771646 131440127 119776317 268435455 (1) :=
    balance_step 128385823 65720063 59888158 134217727 0 1 1 1 (1) (1) h28 (by decide)
  have h30 : Balance 513543292 262880254 239552635 536870911 (0) :=
    balance_step 256771646 131440127 119776317 268435455 0 0 1 1 (1) (0) h29 (by decide)
  have h31 : Balance 1027086585 525760509 479105271 1073741823 (0) :=
    balance_step 513543292 262880254 239552635 536870911 1 1 1 1 (0) (0) h30 (by decide)
  have h32 : Balance 2054173171 1051521018 958210542 2147483647 (0) :=
    balance_step 1027086585 525760509 479105271 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset26 : 2089423379+1051521018 = 993460750+2147483647 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 1 0 0 1 (0) :=
    balance_step 0 0 0 0 1 0 0 1 (0) (0) h1 (by decide)
  have h3 : Balance 3 1 1 3 (0) :=
    balance_step 1 0 0 1 1 1 1 1 (0) (0) h2 (by decide)
  have h4 : Balance 7 3 3 7 (0) :=
    balance_step 3 1 1 3 1 1 1 1 (0) (0) h3 (by decide)
  have h5 : Balance 15 7 7 15 (0) :=
    balance_step 7 3 3 7 1 1 1 1 (0) (0) h4 (by decide)
  have h6 : Balance 31 15 14 31 (1) :=
    balance_step 15 7 7 15 1 1 0 1 (0) (1) h5 (by decide)
  have h7 : Balance 62 31 29 63 (1) :=
    balance_step 31 15 14 31 0 1 1 1 (1) (1) h6 (by decide)
  have h8 : Balance 124 62 59 127 (0) :=
    balance_step 62 31 29 63 0 0 1 1 (1) (0) h7 (by decide)
  have h9 : Balance 249 125 118 255 (1) :=
    balance_step 124 62 59 127 1 1 0 1 (0) (1) h8 (by decide)
  have h10 : Balance 498 250 236 511 (1) :=
    balance_step 249 125 118 255 0 0 0 1 (1) (1) h9 (by decide)
  have h11 : Balance 996 501 473 1023 (1) :=
    balance_step 498 250 236 511 0 1 1 1 (1) (1) h10 (by decide)
  have h12 : Balance 1992 1002 947 2047 (0) :=
    balance_step 996 501 473 1023 0 0 1 1 (1) (0) h11 (by decide)
  have h13 : Balance 3985 2005 1894 4095 (1) :=
    balance_step 1992 1002 947 2047 1 1 0 1 (0) (1) h12 (by decide)
  have h14 : Balance 7970 4011 3789 8191 (1) :=
    balance_step 3985 2005 1894 4095 0 1 1 1 (1) (1) h13 (by decide)
  have h15 : Balance 15941 8022 7579 16383 (1) :=
    balance_step 7970 4011 3789 8191 1 0 1 1 (1) (1) h14 (by decide)
  have h16 : Balance 31882 16044 15159 32767 (0) :=
    balance_step 15941 8022 7579 16383 0 0 1 1 (1) (0) h15 (by decide)
  have h17 : Balance 63764 32089 30318 65535 (0) :=
    balance_step 31882 16044 15159 32767 0 1 0 1 (0) (0) h16 (by decide)
  have h18 : Balance 127528 64179 60636 131071 (0) :=
    balance_step 63764 32089 30318 65535 0 1 0 1 (0) (0) h17 (by decide)
  have h19 : Balance 255056 128359 121272 262143 (0) :=
    balance_step 127528 64179 60636 131071 0 1 0 1 (0) (0) h18 (by decide)
  have h20 : Balance 510113 256718 242544 524287 (0) :=
    balance_step 255056 128359 121272 262143 1 0 0 1 (0) (0) h19 (by decide)
  have h21 : Balance 1020226 513437 485088 1048575 (0) :=
    balance_step 510113 256718 242544 524287 0 1 0 1 (0) (0) h20 (by decide)
  have h22 : Balance 2040452 1026875 970176 2097151 (0) :=
    balance_step 1020226 513437 485088 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 4080905 2053751 1940353 4194303 (0) :=
    balance_step 2040452 1026875 970176 2097151 1 1 1 1 (0) (0) h22 (by decide)
  have h24 : Balance 8161810 4107503 3880706 8388607 (0) :=
    balance_step 4080905 2053751 1940353 4194303 0 1 0 1 (0) (0) h23 (by decide)
  have h25 : Balance 16323620 8215007 7761412 16777215 (0) :=
    balance_step 8161810 4107503 3880706 8388607 0 1 0 1 (0) (0) h24 (by decide)
  have h26 : Balance 32647240 16430015 15522824 33554431 (0) :=
    balance_step 16323620 8215007 7761412 16777215 0 1 0 1 (0) (0) h25 (by decide)
  have h27 : Balance 65294480 32860031 31045648 67108863 (0) :=
    balance_step 32647240 16430015 15522824 33554431 0 1 0 1 (0) (0) h26 (by decide)
  have h28 : Balance 130588961 65720063 62091296 134217727 (1) :=
    balance_step 65294480 32860031 31045648 67108863 1 1 0 1 (0) (1) h27 (by decide)
  have h29 : Balance 261177922 131440127 124182593 268435455 (1) :=
    balance_step 130588961 65720063 62091296 134217727 0 1 1 1 (1) (1) h28 (by decide)
  have h30 : Balance 522355844 262880254 248365187 536870911 (0) :=
    balance_step 261177922 131440127 124182593 268435455 0 0 1 1 (1) (0) h29 (by decide)
  have h31 : Balance 1044711689 525760509 496730375 1073741823 (0) :=
    balance_step 522355844 262880254 248365187 536870911 1 1 1 1 (0) (0) h30 (by decide)
  have h32 : Balance 2089423379 1051521018 993460750 2147483647 (0) :=
    balance_step 1044711689 525760509 496730375 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset27 : 2134309165+1051521018 = 1038346536+2147483647 := by
  apply balance_correct
  have h0 := balance_zero
  have h1 : Balance 0 0 0 0 (0) :=
    balance_step 0 0 0 0 0 0 0 0 (0) (0) h0 (by decide)
  have h2 : Balance 1 0 0 1 (0) :=
    balance_step 0 0 0 0 1 0 0 1 (0) (0) h1 (by decide)
  have h3 : Balance 3 1 1 3 (0) :=
    balance_step 1 0 0 1 1 1 1 1 (0) (0) h2 (by decide)
  have h4 : Balance 7 3 3 7 (0) :=
    balance_step 3 1 1 3 1 1 1 1 (0) (0) h3 (by decide)
  have h5 : Balance 15 7 7 15 (0) :=
    balance_step 7 3 3 7 1 1 1 1 (0) (0) h4 (by decide)
  have h6 : Balance 31 15 15 31 (0) :=
    balance_step 15 7 7 15 1 1 1 1 (0) (0) h5 (by decide)
  have h7 : Balance 63 31 30 63 (1) :=
    balance_step 31 15 15 31 1 1 0 1 (0) (1) h6 (by decide)
  have h8 : Balance 127 62 61 127 (1) :=
    balance_step 63 31 30 63 1 0 1 1 (1) (1) h7 (by decide)
  have h9 : Balance 254 125 123 255 (1) :=
    balance_step 127 62 61 127 0 1 1 1 (1) (1) h8 (by decide)
  have h10 : Balance 508 250 247 511 (0) :=
    balance_step 254 125 123 255 0 0 1 1 (1) (0) h9 (by decide)
  have h11 : Balance 1017 501 495 1023 (0) :=
    balance_step 508 250 247 511 1 1 1 1 (0) (0) h10 (by decide)
  have h12 : Balance 2035 1002 990 2047 (0) :=
    balance_step 1017 501 495 1023 1 0 0 1 (0) (0) h11 (by decide)
  have h13 : Balance 4070 2005 1980 4095 (0) :=
    balance_step 2035 1002 990 2047 0 1 0 1 (0) (0) h12 (by decide)
  have h14 : Balance 8141 4011 3960 8191 (1) :=
    balance_step 4070 2005 1980 4095 1 1 0 1 (0) (1) h13 (by decide)
  have h15 : Balance 16283 8022 7921 16383 (1) :=
    balance_step 8141 4011 3960 8191 1 0 1 1 (1) (1) h14 (by decide)
  have h16 : Balance 32566 16044 15843 32767 (0) :=
    balance_step 16283 8022 7921 16383 0 0 1 1 (1) (0) h15 (by decide)
  have h17 : Balance 65133 32089 31687 65535 (0) :=
    balance_step 32566 16044 15843 32767 1 1 1 1 (0) (0) h16 (by decide)
  have h18 : Balance 130267 64179 63375 131071 (0) :=
    balance_step 65133 32089 31687 65535 1 1 1 1 (0) (0) h17 (by decide)
  have h19 : Balance 260535 128359 126751 262143 (0) :=
    balance_step 130267 64179 63375 131071 1 1 1 1 (0) (0) h18 (by decide)
  have h20 : Balance 521071 256718 253502 524287 (0) :=
    balance_step 260535 128359 126751 262143 1 0 0 1 (0) (0) h19 (by decide)
  have h21 : Balance 1042143 513437 507005 1048575 (0) :=
    balance_step 521071 256718 253502 524287 1 1 1 1 (0) (0) h20 (by decide)
  have h22 : Balance 2084286 1026875 1014010 2097151 (0) :=
    balance_step 1042143 513437 507005 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 4168572 2053751 2028020 4194303 (0) :=
    balance_step 2084286 1026875 1014010 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 8337145 4107503 4056041 8388607 (0) :=
    balance_step 4168572 2053751 2028020 4194303 1 1 1 1 (0) (0) h23 (by decide)
  have h25 : Balance 16674290 8215007 8112082 16777215 (0) :=
    balance_step 8337145 4107503 4056041 8388607 0 1 0 1 (0) (0) h24 (by decide)
  have h26 : Balance 33348580 16430015 16224164 33554431 (0) :=
    balance_step 16674290 8215007 8112082 16777215 0 1 0 1 (0) (0) h25 (by decide)
  have h27 : Balance 66697161 32860031 32448329 67108863 (0) :=
    balance_step 33348580 16430015 16224164 33554431 1 1 1 1 (0) (0) h26 (by decide)
  have h28 : Balance 133394322 65720063 64896658 134217727 (0) :=
    balance_step 66697161 32860031 32448329 67108863 0 1 0 1 (0) (0) h27 (by decide)
  have h29 : Balance 266788645 131440127 129793317 268435455 (0) :=
    balance_step 133394322 65720063 64896658 134217727 1 1 1 1 (0) (0) h28 (by decide)
  have h30 : Balance 533577291 262880254 259586634 536870911 (0) :=
    balance_step 266788645 131440127 129793317 268435455 1 0 0 1 (0) (0) h29 (by decide)
  have h31 : Balance 1067154582 525760509 519173268 1073741823 (0) :=
    balance_step 533577291 262880254 259586634 536870911 0 1 0 1 (0) (0) h30 (by decide)
  have h32 : Balance 2134309165 1051521018 1038346536 2147483647 (0) :=
    balance_step 1067154582 525760509 519173268 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32

end PTOP.Satisfier.OffsetCertificate
