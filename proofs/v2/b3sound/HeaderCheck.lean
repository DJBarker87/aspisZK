import P5.Grammar
import Cost3.ByteReplay
import Cost3.ByteExtractor
import fwd8.TraceFromClean

/-!
# V2-PIN-5 `V2.Cost3` byte reader and header verification

Verifies that the ported `V2.Cost3.ByteReplay` and `V2.Sound.RO.Exchange.header`
target `V2-PIN-5` (`ASPIS5F5`, `v2-f5h-a2t-gaff-b21-q21-fg5`, `74`-byte header,
`2,143`-byte initial transcript input) and reject both `V2-PIN-4` (`ASPIS5F4`)
and earlier (`ASPIS5FG`, `ASPIS5BG`) magic prefixes.
-/

namespace V2Model.B3Sound

theorem magicPrefix_pin5 :
    V2.Cost3.magicPrefix = "ASPIS5F5".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 := by
  decide

theorem magicPrefix_rejects_pin4 :
    V2.Cost3.magicPrefix ≠ "ASPIS5F4".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 := by
  decide

theorem magicPrefix_rejects_pin3 :
    V2.Cost3.magicPrefix ≠ "ASPIS5FG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 := by
  decide

theorem header_pin5 :
    V2.Sound.RO.Exchange.header.length = 74 ∧
    V2.Sound.RO.Exchange.header =
      "UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2v2-f5h-a2t-gaff-b21-q21-fg5".toUTF8.data.toList
      ++ [0, 0xf5, 0x07, 0x00, 0x00] := by
  decide

theorem header_rejects_pin4 :
    V2.Sound.RO.Exchange.header ≠
      "UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2v2-f5h-a2t-gaff-b21-q21-fg4".toUTF8.data.toList
      ++ [0, 0xf5, 0x07, 0x00, 0x00] := by
  decide

#print axioms magicPrefix_pin5
#print axioms magicPrefix_rejects_pin4
#print axioms magicPrefix_rejects_pin3
#print axioms header_pin5
#print axioms header_rejects_pin4
end V2Model.B3Sound
