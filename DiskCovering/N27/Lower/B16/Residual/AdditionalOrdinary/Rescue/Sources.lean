module

public import DiskCovering.N27.Lower.Residual.CompactGeneralOrdinary
meta import DiskCovering.N27.Lower.Residual.CompactGeneralOrdinary

@[expose] public section

namespace DiskCovering.N27.Residual.AdditionalOrdinary.B16Rescue.Sources
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def code : String := String.join [
  "BgGDAgDBQCYIDRQADSRBDTSDDUTFDVUHDWVJDXWKDQXN4Blgi4i5I24iw13xBn5t_6ssB-tq18lX3jy3i5Ixyzmp7Thi3kryb00m18lXln9hptRn8nlrybnl4krybqgosk_T6ni28lX5tnlryb4h8jptRv7-3i5Im7118lXgy_lp7Tp_rv13xBrsw3i5Iry6-6ssBv6lw13xBi7ov13xBys7myrY8-p_6ssB0yhwmvZop2gs1OAA0_58qwQk0ozhrOAA9--o51Pmqjp51PAA2h80hrO6zs-qwQAAhi1is1Ox1vwmvZx72-6ssBAAAAAAjo4myrYAAAAAl-jqqqjdBB9CZAnCKDXWMDQXO4B2mkslsM4j6nwkZrg4_rnT4j6nwkZ2mkslsMrg4_rnTwowmhid4g6nwkZktk3p7S7ikx9ufllwmhid19z5nhYz8t4sqwB-nkx9ufykxs7viB-nkx9ufz8t4sqwBykxs7viBllwmhid7ikx9uf19z5nhY4g6nwkZwowmhidktk3p7S0-4hlrX0-4hlrX-kjhukOAAvjrytqQ9s48myOAAgg53nkR6l53nmQAAxpkukjgB3s70gmDAAAA3s70gmDxpkukjgBAA6l53nmQgg53nkRAA9s48myOvjrytqQAA-kjhukO6_jqqqjdBCAB"
]
def parsed := CompactGeneralOrdinary.decodeData 16 code
def rows := parsed.getD []
theorem format_checked : parsed.isSome = true := by native_decide
theorem length_checked : rows.length = 2 := by native_decide
def lookup (i : Nat) : Option Data := rows[i]?
def data (i : Fin 2) : Data :=
  rows.get ⟨i.val, by simpa only [length_checked] using i.isLt⟩
end DiskCovering.N27.Residual.AdditionalOrdinary.B16Rescue.Sources
