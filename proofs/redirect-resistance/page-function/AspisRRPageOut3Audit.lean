import AspisRRPageOut3Final7
import AspisRRPageOut3Final7Num

/-!
# AspisRRPageOut3Audit — Step 3 Closure & Axiom Audit for `kLive = 7` Wallet Headlines (`fin7`)

Imports the final headline module `AspisRRPageOut3Final7` and its numeric corollaries
`AspisRRPageOut3Final7Num`, and prints `#check` and `#print axioms` for the three headlines
and numeric corollaries.
-/

#check @AspisRRPageOut3Final7.redirect_resistance_wallet7_table
#check @AspisRRPageOut3Final7.redirect_resistance_wallet7_compiled
#check @AspisRRPageOut3Final7.redirect_resistance_wallet7_averaged_public_aux
#check @AspisRRPageOut3Final7Num.walletTotalError7_001_le_two_pow_neg100
#check @AspisRRPageOut3Final7Num.walletTotalError7_002p20_le

#print axioms AspisRRPageOut3Final7.redirect_resistance_wallet7_table
#print axioms AspisRRPageOut3Final7.redirect_resistance_wallet7_compiled
#print axioms AspisRRPageOut3Final7.redirect_resistance_wallet7_averaged_public_aux
#print axioms AspisRRPageOut3Final7Num.walletTotalError7_001_le_two_pow_neg100
#print axioms AspisRRPageOut3Final7Num.walletTotalError7_002p20_le
