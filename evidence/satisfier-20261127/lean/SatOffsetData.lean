import SatReadbackCore

namespace PTOP.Satisfier.OffsetCertificate
open PTOP.Satisfier.Readback
set_option maxHeartbeats 800000

theorem offset0 : 40881166+1051521018 = 1092402184+0 := by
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
  have h6 : Balance 0 15 16 0 (-1) :=
    balance_step 0 7 8 0 0 1 0 0 (-1) (-1) h5 (by decide)
  have h7 : Balance 1 31 32 0 (0) :=
    balance_step 0 15 16 0 1 1 0 0 (-1) (0) h6 (by decide)
  have h8 : Balance 2 62 65 0 (-1) :=
    balance_step 1 31 32 0 0 0 1 0 (0) (-1) h7 (by decide)
  have h9 : Balance 4 125 130 0 (-1) :=
    balance_step 2 62 65 0 0 1 0 0 (-1) (-1) h8 (by decide)
  have h10 : Balance 9 250 260 0 (-1) :=
    balance_step 4 125 130 0 1 0 0 0 (-1) (-1) h9 (by decide)
  have h11 : Balance 19 501 520 0 (0) :=
    balance_step 9 250 260 0 1 1 0 0 (-1) (0) h10 (by decide)
  have h12 : Balance 38 1002 1041 0 (-1) :=
    balance_step 19 501 520 0 0 0 1 0 (0) (-1) h11 (by decide)
  have h13 : Balance 77 2005 2083 0 (-1) :=
    balance_step 38 1002 1041 0 1 1 1 0 (-1) (-1) h12 (by decide)
  have h14 : Balance 155 4011 4167 0 (-1) :=
    balance_step 77 2005 2083 0 1 1 1 0 (-1) (-1) h13 (by decide)
  have h15 : Balance 311 8022 8334 0 (-1) :=
    balance_step 155 4011 4167 0 1 0 0 0 (-1) (-1) h14 (by decide)
  have h16 : Balance 623 16044 16668 0 (-1) :=
    balance_step 311 8022 8334 0 1 0 0 0 (-1) (-1) h15 (by decide)
  have h17 : Balance 1247 32089 33337 0 (-1) :=
    balance_step 623 16044 16668 0 1 1 1 0 (-1) (-1) h16 (by decide)
  have h18 : Balance 2495 64179 66674 0 (0) :=
    balance_step 1247 32089 33337 0 1 1 0 0 (-1) (0) h17 (by decide)
  have h19 : Balance 4990 128359 133349 0 (0) :=
    balance_step 2495 64179 66674 0 0 1 1 0 (0) (0) h18 (by decide)
  have h20 : Balance 9980 256718 266699 0 (-1) :=
    balance_step 4990 128359 133349 0 0 0 1 0 (0) (-1) h19 (by decide)
  have h21 : Balance 19961 513437 533399 0 (-1) :=
    balance_step 9980 256718 266699 0 1 1 1 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 39923 1026875 1066799 0 (-1) :=
    balance_step 19961 513437 533399 0 1 1 1 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 79846 2053751 2133598 0 (-1) :=
    balance_step 39923 1026875 1066799 0 0 1 0 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 159692 4107503 4267196 0 (-1) :=
    balance_step 79846 2053751 2133598 0 0 1 0 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 319384 8215007 8534392 0 (-1) :=
    balance_step 159692 4107503 4267196 0 0 1 0 0 (-1) (-1) h24 (by decide)
  have h26 : Balance 638768 16430015 17068784 0 (-1) :=
    balance_step 319384 8215007 8534392 0 0 1 0 0 (-1) (-1) h25 (by decide)
  have h27 : Balance 1277536 32860031 34137568 0 (-1) :=
    balance_step 638768 16430015 17068784 0 0 1 0 0 (-1) (-1) h26 (by decide)
  have h28 : Balance 2555072 65720063 68275136 0 (-1) :=
    balance_step 1277536 32860031 34137568 0 0 1 0 0 (-1) (-1) h27 (by decide)
  have h29 : Balance 5110145 131440127 136550273 0 (-1) :=
    balance_step 2555072 65720063 68275136 0 1 1 1 0 (-1) (-1) h28 (by decide)
  have h30 : Balance 10220291 262880254 273100546 0 (-1) :=
    balance_step 5110145 131440127 136550273 0 1 0 0 0 (-1) (-1) h29 (by decide)
  have h31 : Balance 20440583 525760509 546201092 0 (0) :=
    balance_step 10220291 262880254 273100546 0 1 1 0 0 (-1) (0) h30 (by decide)
  have h32 : Balance 40881166 1051521018 1092402184 0 (0) :=
    balance_step 20440583 525760509 546201092 0 0 0 0 0 (0) (0) h31 (by decide)
  exact h32
theorem offset1 : 103505714+1051521018 = 1155026732+0 := by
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
  have h8 : Balance 6 62 68 0 (0) :=
    balance_step 3 31 34 0 0 0 0 0 (0) (0) h7 (by decide)
  have h9 : Balance 12 125 137 0 (0) :=
    balance_step 6 62 68 0 0 1 1 0 (0) (0) h8 (by decide)
  have h10 : Balance 24 250 275 0 (-1) :=
    balance_step 12 125 137 0 0 0 1 0 (0) (-1) h9 (by decide)
  have h11 : Balance 49 501 550 0 (0) :=
    balance_step 24 250 275 0 1 1 0 0 (-1) (0) h10 (by decide)
  have h12 : Balance 98 1002 1101 0 (-1) :=
    balance_step 49 501 550 0 0 0 1 0 (0) (-1) h11 (by decide)
  have h13 : Balance 197 2005 2203 0 (-1) :=
    balance_step 98 1002 1101 0 1 1 1 0 (-1) (-1) h12 (by decide)
  have h14 : Balance 394 4011 4406 0 (-1) :=
    balance_step 197 2005 2203 0 0 1 0 0 (-1) (-1) h13 (by decide)
  have h15 : Balance 789 8022 8812 0 (-1) :=
    balance_step 394 4011 4406 0 1 0 0 0 (-1) (-1) h14 (by decide)
  have h16 : Balance 1579 16044 17624 0 (-1) :=
    balance_step 789 8022 8812 0 1 0 0 0 (-1) (-1) h15 (by decide)
  have h17 : Balance 3158 32089 35248 0 (-1) :=
    balance_step 1579 16044 17624 0 0 1 0 0 (-1) (-1) h16 (by decide)
  have h18 : Balance 6317 64179 70497 0 (-1) :=
    balance_step 3158 32089 35248 0 1 1 1 0 (-1) (-1) h17 (by decide)
  have h19 : Balance 12634 128359 140994 0 (-1) :=
    balance_step 6317 64179 70497 0 0 1 0 0 (-1) (-1) h18 (by decide)
  have h20 : Balance 25269 256718 281988 0 (-1) :=
    balance_step 12634 128359 140994 0 1 0 0 0 (-1) (-1) h19 (by decide)
  have h21 : Balance 50539 513437 563977 0 (-1) :=
    balance_step 25269 256718 281988 0 1 1 1 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 101079 1026875 1127955 0 (-1) :=
    balance_step 50539 513437 563977 0 1 1 1 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 202159 2053751 2255911 0 (-1) :=
    balance_step 101079 1026875 1127955 0 1 1 1 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 404319 4107503 4511823 0 (-1) :=
    balance_step 202159 2053751 2255911 0 1 1 1 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 808638 8215007 9023646 0 (-1) :=
    balance_step 404319 4107503 4511823 0 0 1 0 0 (-1) (-1) h24 (by decide)
  have h26 : Balance 1617276 16430015 18047292 0 (-1) :=
    balance_step 808638 8215007 9023646 0 0 1 0 0 (-1) (-1) h25 (by decide)
  have h27 : Balance 3234553 32860031 36094585 0 (-1) :=
    balance_step 1617276 16430015 18047292 0 1 1 1 0 (-1) (-1) h26 (by decide)
  have h28 : Balance 6469107 65720063 72189170 0 (0) :=
    balance_step 3234553 32860031 36094585 0 1 1 0 0 (-1) (0) h27 (by decide)
  have h29 : Balance 12938214 131440127 144378341 0 (0) :=
    balance_step 6469107 65720063 72189170 0 0 1 1 0 (0) (0) h28 (by decide)
  have h30 : Balance 25876428 262880254 288756683 0 (-1) :=
    balance_step 12938214 131440127 144378341 0 0 0 1 0 (0) (-1) h29 (by decide)
  have h31 : Balance 51752857 525760509 577513366 0 (0) :=
    balance_step 25876428 262880254 288756683 0 1 1 0 0 (-1) (0) h30 (by decide)
  have h32 : Balance 103505714 1051521018 1155026732 0 (0) :=
    balance_step 51752857 525760509 577513366 0 0 0 0 0 (0) (0) h31 (by decide)
  exact h32
theorem offset2 : 104841626+1051521018 = 1156362644+0 := by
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
  have h8 : Balance 6 62 68 0 (0) :=
    balance_step 3 31 34 0 0 0 0 0 (0) (0) h7 (by decide)
  have h9 : Balance 12 125 137 0 (0) :=
    balance_step 6 62 68 0 0 1 1 0 (0) (0) h8 (by decide)
  have h10 : Balance 24 250 275 0 (-1) :=
    balance_step 12 125 137 0 0 0 1 0 (0) (-1) h9 (by decide)
  have h11 : Balance 49 501 551 0 (-1) :=
    balance_step 24 250 275 0 1 1 1 0 (-1) (-1) h10 (by decide)
  have h12 : Balance 99 1002 1102 0 (-1) :=
    balance_step 49 501 551 0 1 0 0 0 (-1) (-1) h11 (by decide)
  have h13 : Balance 199 2005 2205 0 (-1) :=
    balance_step 99 1002 1102 0 1 1 1 0 (-1) (-1) h12 (by decide)
  have h14 : Balance 399 4011 4411 0 (-1) :=
    balance_step 199 2005 2205 0 1 1 1 0 (-1) (-1) h13 (by decide)
  have h15 : Balance 799 8022 8822 0 (-1) :=
    balance_step 399 4011 4411 0 1 0 0 0 (-1) (-1) h14 (by decide)
  have h16 : Balance 1599 16044 17644 0 (-1) :=
    balance_step 799 8022 8822 0 1 0 0 0 (-1) (-1) h15 (by decide)
  have h17 : Balance 3199 32089 35289 0 (-1) :=
    balance_step 1599 16044 17644 0 1 1 1 0 (-1) (-1) h16 (by decide)
  have h18 : Balance 6399 64179 70578 0 (0) :=
    balance_step 3199 32089 35289 0 1 1 0 0 (-1) (0) h17 (by decide)
  have h19 : Balance 12798 128359 141157 0 (0) :=
    balance_step 6399 64179 70578 0 0 1 1 0 (0) (0) h18 (by decide)
  have h20 : Balance 25596 256718 282315 0 (-1) :=
    balance_step 12798 128359 141157 0 0 0 1 0 (0) (-1) h19 (by decide)
  have h21 : Balance 51192 513437 564630 0 (-1) :=
    balance_step 25596 256718 282315 0 0 1 0 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 102384 1026875 1129260 0 (-1) :=
    balance_step 51192 513437 564630 0 0 1 0 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 204768 2053751 2258520 0 (-1) :=
    balance_step 102384 1026875 1129260 0 0 1 0 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 409537 4107503 4517041 0 (-1) :=
    balance_step 204768 2053751 2258520 0 1 1 1 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 819075 8215007 9034083 0 (-1) :=
    balance_step 409537 4107503 4517041 0 1 1 1 0 (-1) (-1) h24 (by decide)
  have h26 : Balance 1638150 16430015 18068166 0 (-1) :=
    balance_step 819075 8215007 9034083 0 0 1 0 0 (-1) (-1) h25 (by decide)
  have h27 : Balance 3276300 32860031 36136332 0 (-1) :=
    balance_step 1638150 16430015 18068166 0 0 1 0 0 (-1) (-1) h26 (by decide)
  have h28 : Balance 6552601 65720063 72272665 0 (-1) :=
    balance_step 3276300 32860031 36136332 0 1 1 1 0 (-1) (-1) h27 (by decide)
  have h29 : Balance 13105203 131440127 144545330 0 (0) :=
    balance_step 6552601 65720063 72272665 0 1 1 0 0 (-1) (0) h28 (by decide)
  have h30 : Balance 26210406 262880254 289090661 0 (-1) :=
    balance_step 13105203 131440127 144545330 0 0 0 1 0 (0) (-1) h29 (by decide)
  have h31 : Balance 52420813 525760509 578181322 0 (0) :=
    balance_step 26210406 262880254 289090661 0 1 1 0 0 (-1) (0) h30 (by decide)
  have h32 : Balance 104841626 1051521018 1156362644 0 (0) :=
    balance_step 52420813 525760509 578181322 0 0 0 0 0 (0) (0) h31 (by decide)
  exact h32
theorem offset3 : 163202459+1051521018 = 1214723477+0 := by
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
theorem offset4 : 228521044+1051521018 = 1280042062+0 := by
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
theorem offset5 : 248459395+1051521018 = 1299980413+0 := by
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
theorem offset6 : 317355450+1051521018 = 1368876468+0 := by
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
  have h6 : Balance 4 15 20 0 (-1) :=
    balance_step 2 7 10 0 0 1 0 0 (-1) (-1) h5 (by decide)
  have h7 : Balance 9 31 40 0 (0) :=
    balance_step 4 15 20 0 1 1 0 0 (-1) (0) h6 (by decide)
  have h8 : Balance 18 62 81 0 (-1) :=
    balance_step 9 31 40 0 0 0 1 0 (0) (-1) h7 (by decide)
  have h9 : Balance 37 125 163 0 (-1) :=
    balance_step 18 62 81 0 1 1 1 0 (-1) (-1) h8 (by decide)
  have h10 : Balance 75 250 326 0 (-1) :=
    balance_step 37 125 163 0 1 0 0 0 (-1) (-1) h9 (by decide)
  have h11 : Balance 151 501 652 0 (0) :=
    balance_step 75 250 326 0 1 1 0 0 (-1) (0) h10 (by decide)
  have h12 : Balance 302 1002 1305 0 (-1) :=
    balance_step 151 501 652 0 0 0 1 0 (0) (-1) h11 (by decide)
  have h13 : Balance 605 2005 2610 0 (0) :=
    balance_step 302 1002 1305 0 1 1 0 0 (-1) (0) h12 (by decide)
  have h14 : Balance 1210 4011 5221 0 (0) :=
    balance_step 605 2005 2610 0 0 1 1 0 (0) (0) h13 (by decide)
  have h15 : Balance 2421 8022 10443 0 (0) :=
    balance_step 1210 4011 5221 0 1 0 1 0 (0) (0) h14 (by decide)
  have h16 : Balance 4842 16044 20887 0 (-1) :=
    balance_step 2421 8022 10443 0 0 0 1 0 (0) (-1) h15 (by decide)
  have h17 : Balance 9684 32089 41774 0 (-1) :=
    balance_step 4842 16044 20887 0 0 1 0 0 (-1) (-1) h16 (by decide)
  have h18 : Balance 19369 64179 83549 0 (-1) :=
    balance_step 9684 32089 41774 0 1 1 1 0 (-1) (-1) h17 (by decide)
  have h19 : Balance 38739 128359 167099 0 (-1) :=
    balance_step 19369 64179 83549 0 1 1 1 0 (-1) (-1) h18 (by decide)
  have h20 : Balance 77479 256718 334198 0 (-1) :=
    balance_step 38739 128359 167099 0 1 0 0 0 (-1) (-1) h19 (by decide)
  have h21 : Balance 154958 513437 668396 0 (-1) :=
    balance_step 77479 256718 334198 0 0 1 0 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 309917 1026875 1336793 0 (-1) :=
    balance_step 154958 513437 668396 0 1 1 1 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 619834 2053751 2673586 0 (-1) :=
    balance_step 309917 1026875 1336793 0 0 1 0 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 1239669 4107503 5347173 0 (-1) :=
    balance_step 619834 2053751 2673586 0 1 1 1 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 2479339 8215007 10694347 0 (-1) :=
    balance_step 1239669 4107503 5347173 0 1 1 1 0 (-1) (-1) h24 (by decide)
  have h26 : Balance 4958678 16430015 21388694 0 (-1) :=
    balance_step 2479339 8215007 10694347 0 0 1 0 0 (-1) (-1) h25 (by decide)
  have h27 : Balance 9917357 32860031 42777389 0 (-1) :=
    balance_step 4958678 16430015 21388694 0 1 1 1 0 (-1) (-1) h26 (by decide)
  have h28 : Balance 19834715 65720063 85554779 0 (-1) :=
    balance_step 9917357 32860031 42777389 0 1 1 1 0 (-1) (-1) h27 (by decide)
  have h29 : Balance 39669431 131440127 171109558 0 (0) :=
    balance_step 19834715 65720063 85554779 0 1 1 0 0 (-1) (0) h28 (by decide)
  have h30 : Balance 79338862 262880254 342219117 0 (-1) :=
    balance_step 39669431 131440127 171109558 0 0 0 1 0 (0) (-1) h29 (by decide)
  have h31 : Balance 158677725 525760509 684438234 0 (0) :=
    balance_step 79338862 262880254 342219117 0 1 1 0 0 (-1) (0) h30 (by decide)
  have h32 : Balance 317355450 1051521018 1368876468 0 (0) :=
    balance_step 158677725 525760509 684438234 0 0 0 0 0 (0) (0) h31 (by decide)
  exact h32
theorem offset7 : 346725128+1051521018 = 1398246146+0 := by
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
theorem offset8 : 433910735+1051521018 = 1485431753+0 := by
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
  have h5 : Balance 3 7 11 0 (-1) :=
    balance_step 1 3 5 0 1 1 1 0 (-1) (-1) h4 (by decide)
  have h6 : Balance 6 15 22 0 (-1) :=
    balance_step 3 7 11 0 0 1 0 0 (-1) (-1) h5 (by decide)
  have h7 : Balance 12 31 44 0 (-1) :=
    balance_step 6 15 22 0 0 1 0 0 (-1) (-1) h6 (by decide)
  have h8 : Balance 25 62 88 0 (-1) :=
    balance_step 12 31 44 0 1 0 0 0 (-1) (-1) h7 (by decide)
  have h9 : Balance 51 125 177 0 (-1) :=
    balance_step 25 62 88 0 1 1 1 0 (-1) (-1) h8 (by decide)
  have h10 : Balance 103 250 354 0 (-1) :=
    balance_step 51 125 177 0 1 0 0 0 (-1) (-1) h9 (by decide)
  have h11 : Balance 206 501 708 0 (-1) :=
    balance_step 103 250 354 0 0 1 0 0 (-1) (-1) h10 (by decide)
  have h12 : Balance 413 1002 1416 0 (-1) :=
    balance_step 206 501 708 0 1 0 0 0 (-1) (-1) h11 (by decide)
  have h13 : Balance 827 2005 2833 0 (-1) :=
    balance_step 413 1002 1416 0 1 1 1 0 (-1) (-1) h12 (by decide)
  have h14 : Balance 1655 4011 5666 0 (0) :=
    balance_step 827 2005 2833 0 1 1 0 0 (-1) (0) h13 (by decide)
  have h15 : Balance 3310 8022 11332 0 (0) :=
    balance_step 1655 4011 5666 0 0 0 0 0 (0) (0) h14 (by decide)
  have h16 : Balance 6620 16044 22665 0 (-1) :=
    balance_step 3310 8022 11332 0 0 0 1 0 (0) (-1) h15 (by decide)
  have h17 : Balance 13241 32089 45331 0 (-1) :=
    balance_step 6620 16044 22665 0 1 1 1 0 (-1) (-1) h16 (by decide)
  have h18 : Balance 26483 64179 90663 0 (-1) :=
    balance_step 13241 32089 45331 0 1 1 1 0 (-1) (-1) h17 (by decide)
  have h19 : Balance 52967 128359 181327 0 (-1) :=
    balance_step 26483 64179 90663 0 1 1 1 0 (-1) (-1) h18 (by decide)
  have h20 : Balance 105935 256718 362654 0 (-1) :=
    balance_step 52967 128359 181327 0 1 0 0 0 (-1) (-1) h19 (by decide)
  have h21 : Balance 211870 513437 725308 0 (-1) :=
    balance_step 105935 256718 362654 0 0 1 0 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 423740 1026875 1450616 0 (-1) :=
    balance_step 211870 513437 725308 0 0 1 0 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 847481 2053751 2901233 0 (-1) :=
    balance_step 423740 1026875 1450616 0 1 1 1 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 1694963 4107503 5802467 0 (-1) :=
    balance_step 847481 2053751 2901233 0 1 1 1 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 3389927 8215007 11604935 0 (-1) :=
    balance_step 1694963 4107503 5802467 0 1 1 1 0 (-1) (-1) h24 (by decide)
  have h26 : Balance 6779855 16430015 23209871 0 (-1) :=
    balance_step 3389927 8215007 11604935 0 1 1 1 0 (-1) (-1) h25 (by decide)
  have h27 : Balance 13559710 32860031 46419742 0 (-1) :=
    balance_step 6779855 16430015 23209871 0 0 1 0 0 (-1) (-1) h26 (by decide)
  have h28 : Balance 27119420 65720063 92839484 0 (-1) :=
    balance_step 13559710 32860031 46419742 0 0 1 0 0 (-1) (-1) h27 (by decide)
  have h29 : Balance 54238841 131440127 185678969 0 (-1) :=
    balance_step 27119420 65720063 92839484 0 1 1 1 0 (-1) (-1) h28 (by decide)
  have h30 : Balance 108477683 262880254 371357938 0 (-1) :=
    balance_step 54238841 131440127 185678969 0 1 0 0 0 (-1) (-1) h29 (by decide)
  have h31 : Balance 216955367 525760509 742715876 0 (0) :=
    balance_step 108477683 262880254 371357938 0 1 1 0 0 (-1) (0) h30 (by decide)
  have h32 : Balance 433910735 1051521018 1485431753 0 (0) :=
    balance_step 216955367 525760509 742715876 0 1 0 1 0 (0) (0) h31 (by decide)
  exact h32
theorem offset9 : 562712644+1051521018 = 1614233662+0 := by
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
  have h7 : Balance 16 31 48 0 (-1) :=
    balance_step 8 15 24 0 0 1 0 0 (-1) (-1) h6 (by decide)
  have h8 : Balance 33 62 96 0 (-1) :=
    balance_step 16 31 48 0 1 0 0 0 (-1) (-1) h7 (by decide)
  have h9 : Balance 67 125 192 0 (0) :=
    balance_step 33 62 96 0 1 1 0 0 (-1) (0) h8 (by decide)
  have h10 : Balance 134 250 384 0 (0) :=
    balance_step 67 125 192 0 0 0 0 0 (0) (0) h9 (by decide)
  have h11 : Balance 268 501 769 0 (0) :=
    balance_step 134 250 384 0 0 1 1 0 (0) (0) h10 (by decide)
  have h12 : Balance 536 1002 1539 0 (-1) :=
    balance_step 268 501 769 0 0 0 1 0 (0) (-1) h11 (by decide)
  have h13 : Balance 1073 2005 3078 0 (0) :=
    balance_step 536 1002 1539 0 1 1 0 0 (-1) (0) h12 (by decide)
  have h14 : Balance 2146 4011 6157 0 (0) :=
    balance_step 1073 2005 3078 0 0 1 1 0 (0) (0) h13 (by decide)
  have h15 : Balance 4293 8022 12315 0 (0) :=
    balance_step 2146 4011 6157 0 1 0 1 0 (0) (0) h14 (by decide)
  have h16 : Balance 8586 16044 24631 0 (-1) :=
    balance_step 4293 8022 12315 0 0 0 1 0 (0) (-1) h15 (by decide)
  have h17 : Balance 17172 32089 49262 0 (-1) :=
    balance_step 8586 16044 24631 0 0 1 0 0 (-1) (-1) h16 (by decide)
  have h18 : Balance 34345 64179 98525 0 (-1) :=
    balance_step 17172 32089 49262 0 1 1 1 0 (-1) (-1) h17 (by decide)
  have h19 : Balance 68690 128359 197050 0 (-1) :=
    balance_step 34345 64179 98525 0 0 1 0 0 (-1) (-1) h18 (by decide)
  have h20 : Balance 137381 256718 394100 0 (-1) :=
    balance_step 68690 128359 197050 0 1 0 0 0 (-1) (-1) h19 (by decide)
  have h21 : Balance 274762 513437 788200 0 (-1) :=
    balance_step 137381 256718 394100 0 0 1 0 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 549524 1026875 1576400 0 (-1) :=
    balance_step 274762 513437 788200 0 0 1 0 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 1099048 2053751 3152800 0 (-1) :=
    balance_step 549524 1026875 1576400 0 0 1 0 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 2198096 4107503 6305600 0 (-1) :=
    balance_step 1099048 2053751 3152800 0 0 1 0 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 4396192 8215007 12611200 0 (-1) :=
    balance_step 2198096 4107503 6305600 0 0 1 0 0 (-1) (-1) h24 (by decide)
  have h26 : Balance 8792385 16430015 25222400 0 (0) :=
    balance_step 4396192 8215007 12611200 0 1 1 0 0 (-1) (0) h25 (by decide)
  have h27 : Balance 17584770 32860031 50444801 0 (0) :=
    balance_step 8792385 16430015 25222400 0 0 1 1 0 (0) (0) h26 (by decide)
  have h28 : Balance 35169540 65720063 100889603 0 (0) :=
    balance_step 17584770 32860031 50444801 0 0 1 1 0 (0) (0) h27 (by decide)
  have h29 : Balance 70339080 131440127 201779207 0 (0) :=
    balance_step 35169540 65720063 100889603 0 0 1 1 0 (0) (0) h28 (by decide)
  have h30 : Balance 140678161 262880254 403558415 0 (0) :=
    balance_step 70339080 131440127 201779207 0 1 0 1 0 (0) (0) h29 (by decide)
  have h31 : Balance 281356322 525760509 807116831 0 (0) :=
    balance_step 140678161 262880254 403558415 0 0 1 1 0 (0) (0) h30 (by decide)
  have h32 : Balance 562712644 1051521018 1614233662 0 (0) :=
    balance_step 281356322 525760509 807116831 0 0 0 0 0 (0) (0) h31 (by decide)
  exact h32
theorem offset10 : 602005867+1051521018 = 1653526885+0 := by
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
theorem offset11 : 628703965+1051521018 = 1680224983+0 := by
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
theorem offset12 : 711569769+1051521018 = 1763090787+0 := by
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
  have h6 : Balance 10 15 26 0 (-1) :=
    balance_step 5 7 13 0 0 1 0 0 (-1) (-1) h5 (by decide)
  have h7 : Balance 21 31 52 0 (0) :=
    balance_step 10 15 26 0 1 1 0 0 (-1) (0) h6 (by decide)
  have h8 : Balance 42 62 105 0 (-1) :=
    balance_step 21 31 52 0 0 0 1 0 (0) (-1) h7 (by decide)
  have h9 : Balance 84 125 210 0 (-1) :=
    balance_step 42 62 105 0 0 1 0 0 (-1) (-1) h8 (by decide)
  have h10 : Balance 169 250 420 0 (-1) :=
    balance_step 84 125 210 0 1 0 0 0 (-1) (-1) h9 (by decide)
  have h11 : Balance 339 501 840 0 (0) :=
    balance_step 169 250 420 0 1 1 0 0 (-1) (0) h10 (by decide)
  have h12 : Balance 678 1002 1681 0 (-1) :=
    balance_step 339 501 840 0 0 0 1 0 (0) (-1) h11 (by decide)
  have h13 : Balance 1357 2005 3362 0 (0) :=
    balance_step 678 1002 1681 0 1 1 0 0 (-1) (0) h12 (by decide)
  have h14 : Balance 2714 4011 6725 0 (0) :=
    balance_step 1357 2005 3362 0 0 1 1 0 (0) (0) h13 (by decide)
  have h15 : Balance 5428 8022 13451 0 (-1) :=
    balance_step 2714 4011 6725 0 0 0 1 0 (0) (-1) h14 (by decide)
  have h16 : Balance 10857 16044 26902 0 (-1) :=
    balance_step 5428 8022 13451 0 1 0 0 0 (-1) (-1) h15 (by decide)
  have h17 : Balance 21715 32089 53805 0 (-1) :=
    balance_step 10857 16044 26902 0 1 1 1 0 (-1) (-1) h16 (by decide)
  have h18 : Balance 43430 64179 107610 0 (-1) :=
    balance_step 21715 32089 53805 0 0 1 0 0 (-1) (-1) h17 (by decide)
  have h19 : Balance 86861 128359 215221 0 (-1) :=
    balance_step 43430 64179 107610 0 1 1 1 0 (-1) (-1) h18 (by decide)
  have h20 : Balance 173723 256718 430442 0 (-1) :=
    balance_step 86861 128359 215221 0 1 0 0 0 (-1) (-1) h19 (by decide)
  have h21 : Balance 347446 513437 860884 0 (-1) :=
    balance_step 173723 256718 430442 0 0 1 0 0 (-1) (-1) h20 (by decide)
  have h22 : Balance 694892 1026875 1721768 0 (-1) :=
    balance_step 347446 513437 860884 0 0 1 0 0 (-1) (-1) h21 (by decide)
  have h23 : Balance 1389784 2053751 3443536 0 (-1) :=
    balance_step 694892 1026875 1721768 0 0 1 0 0 (-1) (-1) h22 (by decide)
  have h24 : Balance 2779569 4107503 6887073 0 (-1) :=
    balance_step 1389784 2053751 3443536 0 1 1 1 0 (-1) (-1) h23 (by decide)
  have h25 : Balance 5559138 8215007 13774146 0 (-1) :=
    balance_step 2779569 4107503 6887073 0 0 1 0 0 (-1) (-1) h24 (by decide)
  have h26 : Balance 11118277 16430015 27548293 0 (-1) :=
    balance_step 5559138 8215007 13774146 0 1 1 1 0 (-1) (-1) h25 (by decide)
  have h27 : Balance 22236555 32860031 55096587 0 (-1) :=
    balance_step 11118277 16430015 27548293 0 1 1 1 0 (-1) (-1) h26 (by decide)
  have h28 : Balance 44473110 65720063 110193174 0 (-1) :=
    balance_step 22236555 32860031 55096587 0 0 1 0 0 (-1) (-1) h27 (by decide)
  have h29 : Balance 88946221 131440127 220386348 0 (0) :=
    balance_step 44473110 65720063 110193174 0 1 1 0 0 (-1) (0) h28 (by decide)
  have h30 : Balance 177892442 262880254 440772696 0 (0) :=
    balance_step 88946221 131440127 220386348 0 0 0 0 0 (0) (0) h29 (by decide)
  have h31 : Balance 355784884 525760509 881545393 0 (0) :=
    balance_step 177892442 262880254 440772696 0 0 1 1 0 (0) (0) h30 (by decide)
  have h32 : Balance 711569769 1051521018 1763090787 0 (0) :=
    balance_step 355784884 525760509 881545393 0 1 0 1 0 (0) (0) h31 (by decide)
  exact h32
theorem offset13 : 749307875+1051521018 = 1800828893+0 := by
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
theorem offset14 : 803983598+1051521018 = 1855504616+0 := by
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
theorem offset15 : 973366555+1051521018 = 2024887573+0 := by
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
theorem offset16 : 1001875166+1051521018 = 2053396184+0 := by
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
theorem offset17 : 1031854335+1051521018 = 2083375353+0 := by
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
theorem offset18 : 1095963649+1051521018 = 1020+2147483647 := by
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
  have h22 : Balance 1070277 1026875 0 2097151 (1) :=
    balance_step 535138 513437 0 1048575 1 1 0 1 (0) (1) h21 (by decide)
  have h23 : Balance 2140554 2053751 1 4194303 (1) :=
    balance_step 1070277 1026875 0 2097151 0 1 1 1 (1) (1) h22 (by decide)
  have h24 : Balance 4281108 4107503 3 8388607 (1) :=
    balance_step 2140554 2053751 1 4194303 0 1 1 1 (1) (1) h23 (by decide)
  have h25 : Balance 8562216 8215007 7 16777215 (1) :=
    balance_step 4281108 4107503 3 8388607 0 1 1 1 (1) (1) h24 (by decide)
  have h26 : Balance 17124432 16430015 15 33554431 (1) :=
    balance_step 8562216 8215007 7 16777215 0 1 1 1 (1) (1) h25 (by decide)
  have h27 : Balance 34248864 32860031 31 67108863 (1) :=
    balance_step 17124432 16430015 15 33554431 0 1 1 1 (1) (1) h26 (by decide)
  have h28 : Balance 68497728 65720063 63 134217727 (1) :=
    balance_step 34248864 32860031 31 67108863 0 1 1 1 (1) (1) h27 (by decide)
  have h29 : Balance 136995456 131440127 127 268435455 (1) :=
    balance_step 68497728 65720063 63 134217727 0 1 1 1 (1) (1) h28 (by decide)
  have h30 : Balance 273990912 262880254 255 536870911 (0) :=
    balance_step 136995456 131440127 127 268435455 0 0 1 1 (1) (0) h29 (by decide)
  have h31 : Balance 547981824 525760509 510 1073741823 (0) :=
    balance_step 273990912 262880254 255 536870911 0 1 0 1 (0) (0) h30 (by decide)
  have h32 : Balance 1095963649 1051521018 1020 2147483647 (0) :=
    balance_step 547981824 525760509 510 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset19 : 1095964769+1051521018 = 2140+2147483647 := by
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
  have h21 : Balance 535139 513437 1 1048575 (0) :=
    balance_step 267569 256718 0 524287 1 1 1 1 (0) (0) h20 (by decide)
  have h22 : Balance 1070278 1026875 2 2097151 (0) :=
    balance_step 535139 513437 1 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 2140556 2053751 4 4194303 (0) :=
    balance_step 1070278 1026875 2 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 4281112 4107503 8 8388607 (0) :=
    balance_step 2140556 2053751 4 4194303 0 1 0 1 (0) (0) h23 (by decide)
  have h25 : Balance 8562224 8215007 16 16777215 (0) :=
    balance_step 4281112 4107503 8 8388607 0 1 0 1 (0) (0) h24 (by decide)
  have h26 : Balance 17124449 16430015 33 33554431 (0) :=
    balance_step 8562224 8215007 16 16777215 1 1 1 1 (0) (0) h25 (by decide)
  have h27 : Balance 34248899 32860031 66 67108863 (1) :=
    balance_step 17124449 16430015 33 33554431 1 1 0 1 (0) (1) h26 (by decide)
  have h28 : Balance 68497798 65720063 133 134217727 (1) :=
    balance_step 34248899 32860031 66 67108863 0 1 1 1 (1) (1) h27 (by decide)
  have h29 : Balance 136995596 131440127 267 268435455 (1) :=
    balance_step 68497798 65720063 133 134217727 0 1 1 1 (1) (1) h28 (by decide)
  have h30 : Balance 273991192 262880254 535 536870911 (0) :=
    balance_step 136995596 131440127 267 268435455 0 0 1 1 (1) (0) h29 (by decide)
  have h31 : Balance 547982384 525760509 1070 1073741823 (0) :=
    balance_step 273991192 262880254 535 536870911 0 1 0 1 (0) (0) h30 (by decide)
  have h32 : Balance 1095964769 1051521018 2140 2147483647 (0) :=
    balance_step 547982384 525760509 1070 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset20 : 1095964789+1051521018 = 2160+2147483647 := by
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
  have h21 : Balance 535139 513437 1 1048575 (0) :=
    balance_step 267569 256718 0 524287 1 1 1 1 (0) (0) h20 (by decide)
  have h22 : Balance 1070278 1026875 2 2097151 (0) :=
    balance_step 535139 513437 1 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 2140556 2053751 4 4194303 (0) :=
    balance_step 1070278 1026875 2 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 4281112 4107503 8 8388607 (0) :=
    balance_step 2140556 2053751 4 4194303 0 1 0 1 (0) (0) h23 (by decide)
  have h25 : Balance 8562224 8215007 16 16777215 (0) :=
    balance_step 4281112 4107503 8 8388607 0 1 0 1 (0) (0) h24 (by decide)
  have h26 : Balance 17124449 16430015 33 33554431 (0) :=
    balance_step 8562224 8215007 16 16777215 1 1 1 1 (0) (0) h25 (by decide)
  have h27 : Balance 34248899 32860031 67 67108863 (0) :=
    balance_step 17124449 16430015 33 33554431 1 1 1 1 (0) (0) h26 (by decide)
  have h28 : Balance 68497799 65720063 135 134217727 (0) :=
    balance_step 34248899 32860031 67 67108863 1 1 1 1 (0) (0) h27 (by decide)
  have h29 : Balance 136995598 131440127 270 268435455 (0) :=
    balance_step 68497799 65720063 135 134217727 0 1 0 1 (0) (0) h28 (by decide)
  have h30 : Balance 273991197 262880254 540 536870911 (0) :=
    balance_step 136995598 131440127 270 268435455 1 0 0 1 (0) (0) h29 (by decide)
  have h31 : Balance 547982394 525760509 1080 1073741823 (0) :=
    balance_step 273991197 262880254 540 536870911 0 1 0 1 (0) (0) h30 (by decide)
  have h32 : Balance 1095964789 1051521018 2160 2147483647 (0) :=
    balance_step 547982394 525760509 1080 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset21 : 1095964809+1051521018 = 2180+2147483647 := by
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
  have h21 : Balance 535139 513437 1 1048575 (0) :=
    balance_step 267569 256718 0 524287 1 1 1 1 (0) (0) h20 (by decide)
  have h22 : Balance 1070278 1026875 2 2097151 (0) :=
    balance_step 535139 513437 1 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 2140556 2053751 4 4194303 (0) :=
    balance_step 1070278 1026875 2 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 4281112 4107503 8 8388607 (0) :=
    balance_step 2140556 2053751 4 4194303 0 1 0 1 (0) (0) h23 (by decide)
  have h25 : Balance 8562225 8215007 17 16777215 (0) :=
    balance_step 4281112 4107503 8 8388607 1 1 1 1 (0) (0) h24 (by decide)
  have h26 : Balance 17124450 16430015 34 33554431 (0) :=
    balance_step 8562225 8215007 17 16777215 0 1 0 1 (0) (0) h25 (by decide)
  have h27 : Balance 34248900 32860031 68 67108863 (0) :=
    balance_step 17124450 16430015 34 33554431 0 1 0 1 (0) (0) h26 (by decide)
  have h28 : Balance 68497800 65720063 136 134217727 (0) :=
    balance_step 34248900 32860031 68 67108863 0 1 0 1 (0) (0) h27 (by decide)
  have h29 : Balance 136995601 131440127 272 268435455 (1) :=
    balance_step 68497800 65720063 136 134217727 1 1 0 1 (0) (1) h28 (by decide)
  have h30 : Balance 273991202 262880254 545 536870911 (0) :=
    balance_step 136995601 131440127 272 268435455 0 0 1 1 (1) (0) h29 (by decide)
  have h31 : Balance 547982404 525760509 1090 1073741823 (0) :=
    balance_step 273991202 262880254 545 536870911 0 1 0 1 (0) (0) h30 (by decide)
  have h32 : Balance 1095964809 1051521018 2180 2147483647 (0) :=
    balance_step 547982404 525760509 1090 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset22 : 1095964829+1051521018 = 2200+2147483647 := by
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
  have h21 : Balance 535139 513437 1 1048575 (0) :=
    balance_step 267569 256718 0 524287 1 1 1 1 (0) (0) h20 (by decide)
  have h22 : Balance 1070278 1026875 2 2097151 (0) :=
    balance_step 535139 513437 1 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 2140556 2053751 4 4194303 (0) :=
    balance_step 1070278 1026875 2 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 4281112 4107503 8 8388607 (0) :=
    balance_step 2140556 2053751 4 4194303 0 1 0 1 (0) (0) h23 (by decide)
  have h25 : Balance 8562225 8215007 17 16777215 (0) :=
    balance_step 4281112 4107503 8 8388607 1 1 1 1 (0) (0) h24 (by decide)
  have h26 : Balance 17124450 16430015 34 33554431 (0) :=
    balance_step 8562225 8215007 17 16777215 0 1 0 1 (0) (0) h25 (by decide)
  have h27 : Balance 34248900 32860031 68 67108863 (0) :=
    balance_step 17124450 16430015 34 33554431 0 1 0 1 (0) (0) h26 (by decide)
  have h28 : Balance 68497801 65720063 137 134217727 (0) :=
    balance_step 34248900 32860031 68 67108863 1 1 1 1 (0) (0) h27 (by decide)
  have h29 : Balance 136995603 131440127 275 268435455 (0) :=
    balance_step 68497801 65720063 137 134217727 1 1 1 1 (0) (0) h28 (by decide)
  have h30 : Balance 273991207 262880254 550 536870911 (0) :=
    balance_step 136995603 131440127 275 268435455 1 0 0 1 (0) (0) h29 (by decide)
  have h31 : Balance 547982414 525760509 1100 1073741823 (0) :=
    balance_step 273991207 262880254 550 536870911 0 1 0 1 (0) (0) h30 (by decide)
  have h32 : Balance 1095964829 1051521018 2200 2147483647 (0) :=
    balance_step 547982414 525760509 1100 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset23 : 1095964869+1051521018 = 2240+2147483647 := by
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
  have h21 : Balance 535139 513437 1 1048575 (0) :=
    balance_step 267569 256718 0 524287 1 1 1 1 (0) (0) h20 (by decide)
  have h22 : Balance 1070278 1026875 2 2097151 (0) :=
    balance_step 535139 513437 1 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 2140556 2053751 4 4194303 (0) :=
    balance_step 1070278 1026875 2 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 4281112 4107503 8 8388607 (0) :=
    balance_step 2140556 2053751 4 4194303 0 1 0 1 (0) (0) h23 (by decide)
  have h25 : Balance 8562225 8215007 17 16777215 (0) :=
    balance_step 4281112 4107503 8 8388607 1 1 1 1 (0) (0) h24 (by decide)
  have h26 : Balance 17124451 16430015 35 33554431 (0) :=
    balance_step 8562225 8215007 17 16777215 1 1 1 1 (0) (0) h25 (by decide)
  have h27 : Balance 34248902 32860031 70 67108863 (0) :=
    balance_step 17124451 16430015 35 33554431 0 1 0 1 (0) (0) h26 (by decide)
  have h28 : Balance 68497804 65720063 140 134217727 (0) :=
    balance_step 34248902 32860031 70 67108863 0 1 0 1 (0) (0) h27 (by decide)
  have h29 : Balance 136995608 131440127 280 268435455 (0) :=
    balance_step 68497804 65720063 140 134217727 0 1 0 1 (0) (0) h28 (by decide)
  have h30 : Balance 273991217 262880254 560 536870911 (0) :=
    balance_step 136995608 131440127 280 268435455 1 0 0 1 (0) (0) h29 (by decide)
  have h31 : Balance 547982434 525760509 1120 1073741823 (0) :=
    balance_step 273991217 262880254 560 536870911 0 1 0 1 (0) (0) h30 (by decide)
  have h32 : Balance 1095964869 1051521018 2240 2147483647 (0) :=
    balance_step 547982434 525760509 1120 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset24 : 1095964889+1051521018 = 2260+2147483647 := by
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
  have h21 : Balance 535139 513437 1 1048575 (0) :=
    balance_step 267569 256718 0 524287 1 1 1 1 (0) (0) h20 (by decide)
  have h22 : Balance 1070278 1026875 2 2097151 (0) :=
    balance_step 535139 513437 1 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 2140556 2053751 4 4194303 (0) :=
    balance_step 1070278 1026875 2 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 4281112 4107503 8 8388607 (0) :=
    balance_step 2140556 2053751 4 4194303 0 1 0 1 (0) (0) h23 (by decide)
  have h25 : Balance 8562225 8215007 17 16777215 (0) :=
    balance_step 4281112 4107503 8 8388607 1 1 1 1 (0) (0) h24 (by decide)
  have h26 : Balance 17124451 16430015 35 33554431 (0) :=
    balance_step 8562225 8215007 17 16777215 1 1 1 1 (0) (0) h25 (by decide)
  have h27 : Balance 34248902 32860031 70 67108863 (0) :=
    balance_step 17124451 16430015 35 33554431 0 1 0 1 (0) (0) h26 (by decide)
  have h28 : Balance 68497805 65720063 141 134217727 (0) :=
    balance_step 34248902 32860031 70 67108863 1 1 1 1 (0) (0) h27 (by decide)
  have h29 : Balance 136995611 131440127 282 268435455 (1) :=
    balance_step 68497805 65720063 141 134217727 1 1 0 1 (0) (1) h28 (by decide)
  have h30 : Balance 273991222 262880254 565 536870911 (0) :=
    balance_step 136995611 131440127 282 268435455 0 0 1 1 (1) (0) h29 (by decide)
  have h31 : Balance 547982444 525760509 1130 1073741823 (0) :=
    balance_step 273991222 262880254 565 536870911 0 1 0 1 (0) (0) h30 (by decide)
  have h32 : Balance 1095964889 1051521018 2260 2147483647 (0) :=
    balance_step 547982444 525760509 1130 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset25 : 1095964949+1051521018 = 2320+2147483647 := by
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
  have h21 : Balance 535139 513437 1 1048575 (0) :=
    balance_step 267569 256718 0 524287 1 1 1 1 (0) (0) h20 (by decide)
  have h22 : Balance 1070278 1026875 2 2097151 (0) :=
    balance_step 535139 513437 1 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 2140556 2053751 4 4194303 (0) :=
    balance_step 1070278 1026875 2 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 4281113 4107503 9 8388607 (0) :=
    balance_step 2140556 2053751 4 4194303 1 1 1 1 (0) (0) h23 (by decide)
  have h25 : Balance 8562226 8215007 18 16777215 (0) :=
    balance_step 4281113 4107503 9 8388607 0 1 0 1 (0) (0) h24 (by decide)
  have h26 : Balance 17124452 16430015 36 33554431 (0) :=
    balance_step 8562226 8215007 18 16777215 0 1 0 1 (0) (0) h25 (by decide)
  have h27 : Balance 34248904 32860031 72 67108863 (0) :=
    balance_step 17124452 16430015 36 33554431 0 1 0 1 (0) (0) h26 (by decide)
  have h28 : Balance 68497809 65720063 145 134217727 (0) :=
    balance_step 34248904 32860031 72 67108863 1 1 1 1 (0) (0) h27 (by decide)
  have h29 : Balance 136995618 131440127 290 268435455 (0) :=
    balance_step 68497809 65720063 145 134217727 0 1 0 1 (0) (0) h28 (by decide)
  have h30 : Balance 273991237 262880254 580 536870911 (0) :=
    balance_step 136995618 131440127 290 268435455 1 0 0 1 (0) (0) h29 (by decide)
  have h31 : Balance 547982474 525760509 1160 1073741823 (0) :=
    balance_step 273991237 262880254 580 536870911 0 1 0 1 (0) (0) h30 (by decide)
  have h32 : Balance 1095964949 1051521018 2320 2147483647 (0) :=
    balance_step 547982474 525760509 1160 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset26 : 1095964969+1051521018 = 2340+2147483647 := by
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
  have h21 : Balance 535139 513437 1 1048575 (0) :=
    balance_step 267569 256718 0 524287 1 1 1 1 (0) (0) h20 (by decide)
  have h22 : Balance 1070278 1026875 2 2097151 (0) :=
    balance_step 535139 513437 1 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 2140556 2053751 4 4194303 (0) :=
    balance_step 1070278 1026875 2 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 4281113 4107503 9 8388607 (0) :=
    balance_step 2140556 2053751 4 4194303 1 1 1 1 (0) (0) h23 (by decide)
  have h25 : Balance 8562226 8215007 18 16777215 (0) :=
    balance_step 4281113 4107503 9 8388607 0 1 0 1 (0) (0) h24 (by decide)
  have h26 : Balance 17124452 16430015 36 33554431 (0) :=
    balance_step 8562226 8215007 18 16777215 0 1 0 1 (0) (0) h25 (by decide)
  have h27 : Balance 34248905 32860031 73 67108863 (0) :=
    balance_step 17124452 16430015 36 33554431 1 1 1 1 (0) (0) h26 (by decide)
  have h28 : Balance 68497810 65720063 146 134217727 (0) :=
    balance_step 34248905 32860031 73 67108863 0 1 0 1 (0) (0) h27 (by decide)
  have h29 : Balance 136995621 131440127 292 268435455 (1) :=
    balance_step 68497810 65720063 146 134217727 1 1 0 1 (0) (1) h28 (by decide)
  have h30 : Balance 273991242 262880254 585 536870911 (0) :=
    balance_step 136995621 131440127 292 268435455 0 0 1 1 (1) (0) h29 (by decide)
  have h31 : Balance 547982484 525760509 1170 1073741823 (0) :=
    balance_step 273991242 262880254 585 536870911 0 1 0 1 (0) (0) h30 (by decide)
  have h32 : Balance 1095964969 1051521018 2340 2147483647 (0) :=
    balance_step 547982484 525760509 1170 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset27 : 1095964989+1051521018 = 2360+2147483647 := by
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
  have h21 : Balance 535139 513437 1 1048575 (0) :=
    balance_step 267569 256718 0 524287 1 1 1 1 (0) (0) h20 (by decide)
  have h22 : Balance 1070278 1026875 2 2097151 (0) :=
    balance_step 535139 513437 1 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 2140556 2053751 4 4194303 (0) :=
    balance_step 1070278 1026875 2 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 4281113 4107503 9 8388607 (0) :=
    balance_step 2140556 2053751 4 4194303 1 1 1 1 (0) (0) h23 (by decide)
  have h25 : Balance 8562226 8215007 18 16777215 (0) :=
    balance_step 4281113 4107503 9 8388607 0 1 0 1 (0) (0) h24 (by decide)
  have h26 : Balance 17124452 16430015 36 33554431 (0) :=
    balance_step 8562226 8215007 18 16777215 0 1 0 1 (0) (0) h25 (by decide)
  have h27 : Balance 34248905 32860031 73 67108863 (0) :=
    balance_step 17124452 16430015 36 33554431 1 1 1 1 (0) (0) h26 (by decide)
  have h28 : Balance 68497811 65720063 147 134217727 (0) :=
    balance_step 34248905 32860031 73 67108863 1 1 1 1 (0) (0) h27 (by decide)
  have h29 : Balance 136995623 131440127 295 268435455 (0) :=
    balance_step 68497811 65720063 147 134217727 1 1 1 1 (0) (0) h28 (by decide)
  have h30 : Balance 273991247 262880254 590 536870911 (0) :=
    balance_step 136995623 131440127 295 268435455 1 0 0 1 (0) (0) h29 (by decide)
  have h31 : Balance 547982494 525760509 1180 1073741823 (0) :=
    balance_step 273991247 262880254 590 536870911 0 1 0 1 (0) (0) h30 (by decide)
  have h32 : Balance 1095964989 1051521018 2360 2147483647 (0) :=
    balance_step 547982494 525760509 1180 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset28 : 1095965009+1051521018 = 2380+2147483647 := by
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
  have h21 : Balance 535139 513437 1 1048575 (0) :=
    balance_step 267569 256718 0 524287 1 1 1 1 (0) (0) h20 (by decide)
  have h22 : Balance 1070278 1026875 2 2097151 (0) :=
    balance_step 535139 513437 1 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 2140556 2053751 4 4194303 (0) :=
    balance_step 1070278 1026875 2 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 4281113 4107503 9 8388607 (0) :=
    balance_step 2140556 2053751 4 4194303 1 1 1 1 (0) (0) h23 (by decide)
  have h25 : Balance 8562226 8215007 18 16777215 (0) :=
    balance_step 4281113 4107503 9 8388607 0 1 0 1 (0) (0) h24 (by decide)
  have h26 : Balance 17124453 16430015 37 33554431 (0) :=
    balance_step 8562226 8215007 18 16777215 1 1 1 1 (0) (0) h25 (by decide)
  have h27 : Balance 34248906 32860031 74 67108863 (0) :=
    balance_step 17124453 16430015 37 33554431 0 1 0 1 (0) (0) h26 (by decide)
  have h28 : Balance 68497813 65720063 148 134217727 (1) :=
    balance_step 34248906 32860031 74 67108863 1 1 0 1 (0) (1) h27 (by decide)
  have h29 : Balance 136995626 131440127 297 268435455 (1) :=
    balance_step 68497813 65720063 148 134217727 0 1 1 1 (1) (1) h28 (by decide)
  have h30 : Balance 273991252 262880254 595 536870911 (0) :=
    balance_step 136995626 131440127 297 268435455 0 0 1 1 (1) (0) h29 (by decide)
  have h31 : Balance 547982504 525760509 1190 1073741823 (0) :=
    balance_step 273991252 262880254 595 536870911 0 1 0 1 (0) (0) h30 (by decide)
  have h32 : Balance 1095965009 1051521018 2380 2147483647 (0) :=
    balance_step 547982504 525760509 1190 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset29 : 1095965049+1051521018 = 2420+2147483647 := by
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
  have h21 : Balance 535139 513437 1 1048575 (0) :=
    balance_step 267569 256718 0 524287 1 1 1 1 (0) (0) h20 (by decide)
  have h22 : Balance 1070278 1026875 2 2097151 (0) :=
    balance_step 535139 513437 1 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 2140556 2053751 4 4194303 (0) :=
    balance_step 1070278 1026875 2 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 4281113 4107503 9 8388607 (0) :=
    balance_step 2140556 2053751 4 4194303 1 1 1 1 (0) (0) h23 (by decide)
  have h25 : Balance 8562226 8215007 18 16777215 (0) :=
    balance_step 4281113 4107503 9 8388607 0 1 0 1 (0) (0) h24 (by decide)
  have h26 : Balance 17124453 16430015 37 33554431 (0) :=
    balance_step 8562226 8215007 18 16777215 1 1 1 1 (0) (0) h25 (by decide)
  have h27 : Balance 34248907 32860031 75 67108863 (0) :=
    balance_step 17124453 16430015 37 33554431 1 1 1 1 (0) (0) h26 (by decide)
  have h28 : Balance 68497815 65720063 151 134217727 (0) :=
    balance_step 34248907 32860031 75 67108863 1 1 1 1 (0) (0) h27 (by decide)
  have h29 : Balance 136995631 131440127 302 268435455 (1) :=
    balance_step 68497815 65720063 151 134217727 1 1 0 1 (0) (1) h28 (by decide)
  have h30 : Balance 273991262 262880254 605 536870911 (0) :=
    balance_step 136995631 131440127 302 268435455 0 0 1 1 (1) (0) h29 (by decide)
  have h31 : Balance 547982524 525760509 1210 1073741823 (0) :=
    balance_step 273991262 262880254 605 536870911 0 1 0 1 (0) (0) h30 (by decide)
  have h32 : Balance 1095965049 1051521018 2420 2147483647 (0) :=
    balance_step 547982524 525760509 1210 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset30 : 1095965089+1051521018 = 2460+2147483647 := by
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
  have h21 : Balance 535139 513437 1 1048575 (0) :=
    balance_step 267569 256718 0 524287 1 1 1 1 (0) (0) h20 (by decide)
  have h22 : Balance 1070278 1026875 2 2097151 (0) :=
    balance_step 535139 513437 1 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 2140556 2053751 4 4194303 (0) :=
    balance_step 1070278 1026875 2 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 4281113 4107503 9 8388607 (0) :=
    balance_step 2140556 2053751 4 4194303 1 1 1 1 (0) (0) h23 (by decide)
  have h25 : Balance 8562227 8215007 19 16777215 (0) :=
    balance_step 4281113 4107503 9 8388607 1 1 1 1 (0) (0) h24 (by decide)
  have h26 : Balance 17124454 16430015 38 33554431 (0) :=
    balance_step 8562227 8215007 19 16777215 0 1 0 1 (0) (0) h25 (by decide)
  have h27 : Balance 34248909 32860031 76 67108863 (1) :=
    balance_step 17124454 16430015 38 33554431 1 1 0 1 (0) (1) h26 (by decide)
  have h28 : Balance 68497818 65720063 153 134217727 (1) :=
    balance_step 34248909 32860031 76 67108863 0 1 1 1 (1) (1) h27 (by decide)
  have h29 : Balance 136995636 131440127 307 268435455 (1) :=
    balance_step 68497818 65720063 153 134217727 0 1 1 1 (1) (1) h28 (by decide)
  have h30 : Balance 273991272 262880254 615 536870911 (0) :=
    balance_step 136995636 131440127 307 268435455 0 0 1 1 (1) (0) h29 (by decide)
  have h31 : Balance 547982544 525760509 1230 1073741823 (0) :=
    balance_step 273991272 262880254 615 536870911 0 1 0 1 (0) (0) h30 (by decide)
  have h32 : Balance 1095965089 1051521018 2460 2147483647 (0) :=
    balance_step 547982544 525760509 1230 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset31 : 1095965129+1051521018 = 2500+2147483647 := by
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
  have h21 : Balance 535139 513437 1 1048575 (0) :=
    balance_step 267569 256718 0 524287 1 1 1 1 (0) (0) h20 (by decide)
  have h22 : Balance 1070278 1026875 2 2097151 (0) :=
    balance_step 535139 513437 1 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 2140556 2053751 4 4194303 (0) :=
    balance_step 1070278 1026875 2 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 4281113 4107503 9 8388607 (0) :=
    balance_step 2140556 2053751 4 4194303 1 1 1 1 (0) (0) h23 (by decide)
  have h25 : Balance 8562227 8215007 19 16777215 (0) :=
    balance_step 4281113 4107503 9 8388607 1 1 1 1 (0) (0) h24 (by decide)
  have h26 : Balance 17124455 16430015 39 33554431 (0) :=
    balance_step 8562227 8215007 19 16777215 1 1 1 1 (0) (0) h25 (by decide)
  have h27 : Balance 34248910 32860031 78 67108863 (0) :=
    balance_step 17124455 16430015 39 33554431 0 1 0 1 (0) (0) h26 (by decide)
  have h28 : Balance 68497820 65720063 156 134217727 (0) :=
    balance_step 34248910 32860031 78 67108863 0 1 0 1 (0) (0) h27 (by decide)
  have h29 : Balance 136995641 131440127 312 268435455 (1) :=
    balance_step 68497820 65720063 156 134217727 1 1 0 1 (0) (1) h28 (by decide)
  have h30 : Balance 273991282 262880254 625 536870911 (0) :=
    balance_step 136995641 131440127 312 268435455 0 0 1 1 (1) (0) h29 (by decide)
  have h31 : Balance 547982564 525760509 1250 1073741823 (0) :=
    balance_step 273991282 262880254 625 536870911 0 1 0 1 (0) (0) h30 (by decide)
  have h32 : Balance 1095965129 1051521018 2500 2147483647 (0) :=
    balance_step 547982564 525760509 1250 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset32 : 1095965849+1051521018 = 3220+2147483647 := by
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
  have h21 : Balance 535139 513437 1 1048575 (0) :=
    balance_step 267569 256718 0 524287 1 1 1 1 (0) (0) h20 (by decide)
  have h22 : Balance 1070279 1026875 3 2097151 (0) :=
    balance_step 535139 513437 1 1048575 1 1 1 1 (0) (0) h21 (by decide)
  have h23 : Balance 2140558 2053751 6 4194303 (0) :=
    balance_step 1070279 1026875 3 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 4281116 4107503 12 8388607 (0) :=
    balance_step 2140558 2053751 6 4194303 0 1 0 1 (0) (0) h23 (by decide)
  have h25 : Balance 8562233 8215007 25 16777215 (0) :=
    balance_step 4281116 4107503 12 8388607 1 1 1 1 (0) (0) h24 (by decide)
  have h26 : Balance 17124466 16430015 50 33554431 (0) :=
    balance_step 8562233 8215007 25 16777215 0 1 0 1 (0) (0) h25 (by decide)
  have h27 : Balance 34248932 32860031 100 67108863 (0) :=
    balance_step 17124466 16430015 50 33554431 0 1 0 1 (0) (0) h26 (by decide)
  have h28 : Balance 68497865 65720063 201 134217727 (0) :=
    balance_step 34248932 32860031 100 67108863 1 1 1 1 (0) (0) h27 (by decide)
  have h29 : Balance 136995731 131440127 402 268435455 (1) :=
    balance_step 68497865 65720063 201 134217727 1 1 0 1 (0) (1) h28 (by decide)
  have h30 : Balance 273991462 262880254 805 536870911 (0) :=
    balance_step 136995731 131440127 402 268435455 0 0 1 1 (1) (0) h29 (by decide)
  have h31 : Balance 547982924 525760509 1610 1073741823 (0) :=
    balance_step 273991462 262880254 805 536870911 0 1 0 1 (0) (0) h30 (by decide)
  have h32 : Balance 1095965849 1051521018 3220 2147483647 (0) :=
    balance_step 547982924 525760509 1610 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset33 : 1228302511+1051521018 = 132339882+2147483647 := by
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
  have h8 : Balance 73 62 7 127 (1) :=
    balance_step 36 31 3 63 1 0 1 1 (1) (1) h7 (by decide)
  have h9 : Balance 146 125 15 255 (1) :=
    balance_step 73 62 7 127 0 1 1 1 (1) (1) h8 (by decide)
  have h10 : Balance 292 250 31 511 (0) :=
    balance_step 146 125 15 255 0 0 1 1 (1) (0) h9 (by decide)
  have h11 : Balance 585 501 63 1023 (0) :=
    balance_step 292 250 31 511 1 1 1 1 (0) (0) h10 (by decide)
  have h12 : Balance 1171 1002 126 2047 (0) :=
    balance_step 585 501 63 1023 1 0 0 1 (0) (0) h11 (by decide)
  have h13 : Balance 2342 2005 252 4095 (0) :=
    balance_step 1171 1002 126 2047 0 1 0 1 (0) (0) h12 (by decide)
  have h14 : Balance 4685 4011 504 8191 (1) :=
    balance_step 2342 2005 252 4095 1 1 0 1 (0) (1) h13 (by decide)
  have h15 : Balance 9371 8022 1009 16383 (1) :=
    balance_step 4685 4011 504 8191 1 0 1 1 (1) (1) h14 (by decide)
  have h16 : Balance 18742 16044 2019 32767 (0) :=
    balance_step 9371 8022 1009 16383 0 0 1 1 (1) (0) h15 (by decide)
  have h17 : Balance 37484 32089 4038 65535 (0) :=
    balance_step 18742 16044 2019 32767 0 1 0 1 (0) (0) h16 (by decide)
  have h18 : Balance 74969 64179 8077 131071 (0) :=
    balance_step 37484 32089 4038 65535 1 1 1 1 (0) (0) h17 (by decide)
  have h19 : Balance 149939 128359 16154 262143 (1) :=
    balance_step 74969 64179 8077 131071 1 1 0 1 (0) (1) h18 (by decide)
  have h20 : Balance 299878 256718 32309 524287 (0) :=
    balance_step 149939 128359 16154 262143 0 0 1 1 (1) (0) h19 (by decide)
  have h21 : Balance 599757 513437 64619 1048575 (0) :=
    balance_step 299878 256718 32309 524287 1 1 1 1 (0) (0) h20 (by decide)
  have h22 : Balance 1199514 1026875 129238 2097151 (0) :=
    balance_step 599757 513437 64619 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 2399028 2053751 258476 4194303 (0) :=
    balance_step 1199514 1026875 129238 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 4798056 4107503 516952 8388607 (0) :=
    balance_step 2399028 2053751 258476 4194303 0 1 0 1 (0) (0) h23 (by decide)
  have h25 : Balance 9596113 8215007 1033905 16777215 (0) :=
    balance_step 4798056 4107503 516952 8388607 1 1 1 1 (0) (0) h24 (by decide)
  have h26 : Balance 19192226 16430015 2067810 33554431 (0) :=
    balance_step 9596113 8215007 1033905 16777215 0 1 0 1 (0) (0) h25 (by decide)
  have h27 : Balance 38384453 32860031 4135621 67108863 (0) :=
    balance_step 19192226 16430015 2067810 33554431 1 1 1 1 (0) (0) h26 (by decide)
  have h28 : Balance 76768906 65720063 8271242 134217727 (0) :=
    balance_step 38384453 32860031 4135621 67108863 0 1 0 1 (0) (0) h27 (by decide)
  have h29 : Balance 153537813 131440127 16542485 268435455 (0) :=
    balance_step 76768906 65720063 8271242 134217727 1 1 1 1 (0) (0) h28 (by decide)
  have h30 : Balance 307075627 262880254 33084970 536870911 (0) :=
    balance_step 153537813 131440127 16542485 268435455 1 0 0 1 (0) (0) h29 (by decide)
  have h31 : Balance 614151255 525760509 66169941 1073741823 (0) :=
    balance_step 307075627 262880254 33084970 536870911 1 1 1 1 (0) (0) h30 (by decide)
  have h32 : Balance 1228302511 1051521018 132339882 2147483647 (0) :=
    balance_step 614151255 525760509 66169941 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset34 : 1442600183+1051521018 = 346637554+2147483647 := by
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
  have h5 : Balance 10 7 2 15 (0) :=
    balance_step 5 3 1 7 0 1 0 1 (0) (0) h4 (by decide)
  have h6 : Balance 21 15 5 31 (0) :=
    balance_step 10 7 2 15 1 1 1 1 (0) (0) h5 (by decide)
  have h7 : Balance 42 31 10 63 (0) :=
    balance_step 21 15 5 31 0 1 0 1 (0) (0) h6 (by decide)
  have h8 : Balance 85 62 20 127 (0) :=
    balance_step 42 31 10 63 1 0 0 1 (0) (0) h7 (by decide)
  have h9 : Balance 171 125 41 255 (0) :=
    balance_step 85 62 20 127 1 1 1 1 (0) (0) h8 (by decide)
  have h10 : Balance 343 250 82 511 (0) :=
    balance_step 171 125 41 255 1 0 0 1 (0) (0) h9 (by decide)
  have h11 : Balance 687 501 165 1023 (0) :=
    balance_step 343 250 82 511 1 1 1 1 (0) (0) h10 (by decide)
  have h12 : Balance 1375 1002 330 2047 (0) :=
    balance_step 687 501 165 1023 1 0 0 1 (0) (0) h11 (by decide)
  have h13 : Balance 2751 2005 661 4095 (0) :=
    balance_step 1375 1002 330 2047 1 1 1 1 (0) (0) h12 (by decide)
  have h14 : Balance 5503 4011 1322 8191 (1) :=
    balance_step 2751 2005 661 4095 1 1 0 1 (0) (1) h13 (by decide)
  have h15 : Balance 11006 8022 2644 16383 (1) :=
    balance_step 5503 4011 1322 8191 0 0 0 1 (1) (1) h14 (by decide)
  have h16 : Balance 22012 16044 5289 32767 (0) :=
    balance_step 11006 8022 2644 16383 0 0 1 1 (1) (0) h15 (by decide)
  have h17 : Balance 44024 32089 10578 65535 (0) :=
    balance_step 22012 16044 5289 32767 0 1 0 1 (0) (0) h16 (by decide)
  have h18 : Balance 88049 64179 21157 131071 (0) :=
    balance_step 44024 32089 10578 65535 1 1 1 1 (0) (0) h17 (by decide)
  have h19 : Balance 176098 128359 42314 262143 (0) :=
    balance_step 88049 64179 21157 131071 0 1 0 1 (0) (0) h18 (by decide)
  have h20 : Balance 352197 256718 84628 524287 (0) :=
    balance_step 176098 128359 42314 262143 1 0 0 1 (0) (0) h19 (by decide)
  have h21 : Balance 704394 513437 169256 1048575 (0) :=
    balance_step 352197 256718 84628 524287 0 1 0 1 (0) (0) h20 (by decide)
  have h22 : Balance 1408789 1026875 338513 2097151 (0) :=
    balance_step 704394 513437 169256 1048575 1 1 1 1 (0) (0) h21 (by decide)
  have h23 : Balance 2817578 2053751 677026 4194303 (0) :=
    balance_step 1408789 1026875 338513 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 5635156 4107503 1354052 8388607 (0) :=
    balance_step 2817578 2053751 677026 4194303 0 1 0 1 (0) (0) h23 (by decide)
  have h25 : Balance 11270313 8215007 2708105 16777215 (0) :=
    balance_step 5635156 4107503 1354052 8388607 1 1 1 1 (0) (0) h24 (by decide)
  have h26 : Balance 22540627 16430015 5416211 33554431 (0) :=
    balance_step 11270313 8215007 2708105 16777215 1 1 1 1 (0) (0) h25 (by decide)
  have h27 : Balance 45081255 32860031 10832423 67108863 (0) :=
    balance_step 22540627 16430015 5416211 33554431 1 1 1 1 (0) (0) h26 (by decide)
  have h28 : Balance 90162511 65720063 21664847 134217727 (0) :=
    balance_step 45081255 32860031 10832423 67108863 1 1 1 1 (0) (0) h27 (by decide)
  have h29 : Balance 180325022 131440127 43329694 268435455 (0) :=
    balance_step 90162511 65720063 21664847 134217727 0 1 0 1 (0) (0) h28 (by decide)
  have h30 : Balance 360650045 262880254 86659388 536870911 (0) :=
    balance_step 180325022 131440127 43329694 268435455 1 0 0 1 (0) (0) h29 (by decide)
  have h31 : Balance 721300091 525760509 173318777 1073741823 (0) :=
    balance_step 360650045 262880254 86659388 536870911 1 1 1 1 (0) (0) h30 (by decide)
  have h32 : Balance 1442600183 1051521018 346637554 2147483647 (0) :=
    balance_step 721300091 525760509 173318777 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset35 : 1446980050+1051521018 = 351017421+2147483647 := by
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
  have h5 : Balance 10 7 2 15 (0) :=
    balance_step 5 3 1 7 0 1 0 1 (0) (0) h4 (by decide)
  have h6 : Balance 21 15 5 31 (0) :=
    balance_step 10 7 2 15 1 1 1 1 (0) (0) h5 (by decide)
  have h7 : Balance 43 31 10 63 (1) :=
    balance_step 21 15 5 31 1 1 0 1 (0) (1) h6 (by decide)
  have h8 : Balance 86 62 20 127 (1) :=
    balance_step 43 31 10 63 0 0 0 1 (1) (1) h7 (by decide)
  have h9 : Balance 172 125 41 255 (1) :=
    balance_step 86 62 20 127 0 1 1 1 (1) (1) h8 (by decide)
  have h10 : Balance 344 250 83 511 (0) :=
    balance_step 172 125 41 255 0 0 1 1 (1) (0) h9 (by decide)
  have h11 : Balance 689 501 167 1023 (0) :=
    balance_step 344 250 83 511 1 1 1 1 (0) (0) h10 (by decide)
  have h12 : Balance 1379 1002 334 2047 (0) :=
    balance_step 689 501 167 1023 1 0 0 1 (0) (0) h11 (by decide)
  have h13 : Balance 2759 2005 669 4095 (0) :=
    balance_step 1379 1002 334 2047 1 1 1 1 (0) (0) h12 (by decide)
  have h14 : Balance 5519 4011 1339 8191 (0) :=
    balance_step 2759 2005 669 4095 1 1 1 1 (0) (0) h13 (by decide)
  have h15 : Balance 11039 8022 2678 16383 (0) :=
    balance_step 5519 4011 1339 8191 1 0 0 1 (0) (0) h14 (by decide)
  have h16 : Balance 22079 16044 5356 32767 (0) :=
    balance_step 11039 8022 2678 16383 1 0 0 1 (0) (0) h15 (by decide)
  have h17 : Balance 44158 32089 10712 65535 (0) :=
    balance_step 22079 16044 5356 32767 0 1 0 1 (0) (0) h16 (by decide)
  have h18 : Balance 88316 64179 21424 131071 (0) :=
    balance_step 44158 32089 10712 65535 0 1 0 1 (0) (0) h17 (by decide)
  have h19 : Balance 176633 128359 42848 262143 (1) :=
    balance_step 88316 64179 21424 131071 1 1 0 1 (0) (1) h18 (by decide)
  have h20 : Balance 353266 256718 85697 524287 (0) :=
    balance_step 176633 128359 42848 262143 0 0 1 1 (1) (0) h19 (by decide)
  have h21 : Balance 706533 513437 171395 1048575 (0) :=
    balance_step 353266 256718 85697 524287 1 1 1 1 (0) (0) h20 (by decide)
  have h22 : Balance 1413066 1026875 342790 2097151 (0) :=
    balance_step 706533 513437 171395 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 2826132 2053751 685580 4194303 (0) :=
    balance_step 1413066 1026875 342790 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 5652265 4107503 1371161 8388607 (0) :=
    balance_step 2826132 2053751 685580 4194303 1 1 1 1 (0) (0) h23 (by decide)
  have h25 : Balance 11304531 8215007 2742323 16777215 (0) :=
    balance_step 5652265 4107503 1371161 8388607 1 1 1 1 (0) (0) h24 (by decide)
  have h26 : Balance 22609063 16430015 5484647 33554431 (0) :=
    balance_step 11304531 8215007 2742323 16777215 1 1 1 1 (0) (0) h25 (by decide)
  have h27 : Balance 45218126 32860031 10969294 67108863 (0) :=
    balance_step 22609063 16430015 5484647 33554431 0 1 0 1 (0) (0) h26 (by decide)
  have h28 : Balance 90436253 65720063 21938588 134217727 (1) :=
    balance_step 45218126 32860031 10969294 67108863 1 1 0 1 (0) (1) h27 (by decide)
  have h29 : Balance 180872506 131440127 43877177 268435455 (1) :=
    balance_step 90436253 65720063 21938588 134217727 0 1 1 1 (1) (1) h28 (by decide)
  have h30 : Balance 361745012 262880254 87754355 536870911 (0) :=
    balance_step 180872506 131440127 43877177 268435455 0 0 1 1 (1) (0) h29 (by decide)
  have h31 : Balance 723490025 525760509 175508710 1073741823 (1) :=
    balance_step 361745012 262880254 87754355 536870911 1 1 0 1 (0) (1) h30 (by decide)
  have h32 : Balance 1446980050 1051521018 351017421 2147483647 (0) :=
    balance_step 723490025 525760509 175508710 1073741823 0 0 1 1 (1) (0) h31 (by decide)
  exact h32
theorem offset36 : 1546489432+1051521018 = 450526803+2147483647 := by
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
theorem offset37 : 1649667347+1051521018 = 553704718+2147483647 := by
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
theorem offset38 : 1657047221+1051521018 = 561084592+2147483647 := by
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
theorem offset39 : 1713942709+1051521018 = 617980080+2147483647 := by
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
  have h6 : Balance 25 15 9 31 (0) :=
    balance_step 12 7 4 15 1 1 1 1 (0) (0) h5 (by decide)
  have h7 : Balance 51 31 18 63 (1) :=
    balance_step 25 15 9 31 1 1 0 1 (0) (1) h6 (by decide)
  have h8 : Balance 102 62 36 127 (1) :=
    balance_step 51 31 18 63 0 0 0 1 (1) (1) h7 (by decide)
  have h9 : Balance 204 125 73 255 (1) :=
    balance_step 102 62 36 127 0 1 1 1 (1) (1) h8 (by decide)
  have h10 : Balance 408 250 147 511 (0) :=
    balance_step 204 125 73 255 0 0 1 1 (1) (0) h9 (by decide)
  have h11 : Balance 817 501 294 1023 (1) :=
    balance_step 408 250 147 511 1 1 0 1 (0) (1) h10 (by decide)
  have h12 : Balance 1634 1002 589 2047 (0) :=
    balance_step 817 501 294 1023 0 0 1 1 (1) (0) h11 (by decide)
  have h13 : Balance 3269 2005 1178 4095 (1) :=
    balance_step 1634 1002 589 2047 1 1 0 1 (0) (1) h12 (by decide)
  have h14 : Balance 6538 4011 2357 8191 (1) :=
    balance_step 3269 2005 1178 4095 0 1 1 1 (1) (1) h13 (by decide)
  have h15 : Balance 13076 8022 4714 16383 (1) :=
    balance_step 6538 4011 2357 8191 0 0 0 1 (1) (1) h14 (by decide)
  have h16 : Balance 26152 16044 9429 32767 (0) :=
    balance_step 13076 8022 4714 16383 0 0 1 1 (1) (0) h15 (by decide)
  have h17 : Balance 52305 32089 18859 65535 (0) :=
    balance_step 26152 16044 9429 32767 1 1 1 1 (0) (0) h16 (by decide)
  have h18 : Balance 104610 64179 37718 131071 (0) :=
    balance_step 52305 32089 18859 65535 0 1 0 1 (0) (0) h17 (by decide)
  have h19 : Balance 209221 128359 75437 262143 (0) :=
    balance_step 104610 64179 37718 131071 1 1 1 1 (0) (0) h18 (by decide)
  have h20 : Balance 418443 256718 150874 524287 (0) :=
    balance_step 209221 128359 75437 262143 1 0 0 1 (0) (0) h19 (by decide)
  have h21 : Balance 836886 513437 301748 1048575 (0) :=
    balance_step 418443 256718 150874 524287 0 1 0 1 (0) (0) h20 (by decide)
  have h22 : Balance 1673772 1026875 603496 2097151 (0) :=
    balance_step 836886 513437 301748 1048575 0 1 0 1 (0) (0) h21 (by decide)
  have h23 : Balance 3347544 2053751 1206992 4194303 (0) :=
    balance_step 1673772 1026875 603496 2097151 0 1 0 1 (0) (0) h22 (by decide)
  have h24 : Balance 6695088 4107503 2413984 8388607 (0) :=
    balance_step 3347544 2053751 1206992 4194303 0 1 0 1 (0) (0) h23 (by decide)
  have h25 : Balance 13390177 8215007 4827969 16777215 (0) :=
    balance_step 6695088 4107503 2413984 8388607 1 1 1 1 (0) (0) h24 (by decide)
  have h26 : Balance 26780354 16430015 9655938 33554431 (0) :=
    balance_step 13390177 8215007 4827969 16777215 0 1 0 1 (0) (0) h25 (by decide)
  have h27 : Balance 53560709 32860031 19311877 67108863 (0) :=
    balance_step 26780354 16430015 9655938 33554431 1 1 1 1 (0) (0) h26 (by decide)
  have h28 : Balance 107121419 65720063 38623755 134217727 (0) :=
    balance_step 53560709 32860031 19311877 67108863 1 1 1 1 (0) (0) h27 (by decide)
  have h29 : Balance 214242838 131440127 77247510 268435455 (0) :=
    balance_step 107121419 65720063 38623755 134217727 0 1 0 1 (0) (0) h28 (by decide)
  have h30 : Balance 428485677 262880254 154495020 536870911 (0) :=
    balance_step 214242838 131440127 77247510 268435455 1 0 0 1 (0) (0) h29 (by decide)
  have h31 : Balance 856971354 525760509 308990040 1073741823 (0) :=
    balance_step 428485677 262880254 154495020 536870911 0 1 0 1 (0) (0) h30 (by decide)
  have h32 : Balance 1713942709 1051521018 617980080 2147483647 (0) :=
    balance_step 856971354 525760509 308990040 1073741823 1 0 0 1 (0) (0) h31 (by decide)
  exact h32
theorem offset40 : 1761530072+1051521018 = 665567443+2147483647 := by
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
theorem offset41 : 1807663260+1051521018 = 711700631+2147483647 := by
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
theorem offset42 : 1841894216+1051521018 = 745931587+2147483647 := by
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
theorem offset43 : 2054173171+1051521018 = 958210542+2147483647 := by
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
theorem offset44 : 2134309165+1051521018 = 1038346536+2147483647 := by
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
