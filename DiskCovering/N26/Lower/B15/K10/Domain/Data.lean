module

public import DiskCovering.N26.Lower.B15.K10.Domain.Blocks.Block001

@[expose] public section

namespace DiskCovering.N26.Lower.B15.K10.Domain.Residual.B15TenDomain
open Blocks.Residual.B15TenDomain (checked0 checked1 checked2 checked3 checked4 data0 data1 data2 data3 data4 openWords)

theorem served (d : Fin 5) : ∃ data,checkGroup d.val openWords data=true := by
  fin_cases d
  · exact ⟨data0,checked0⟩
  · exact ⟨data1,checked1⟩
  · exact ⟨data2,checked2⟩
  · exact ⟨data3,checked3⟩
  · exact ⟨data4,checked4⟩

end DiskCovering.N26.Lower.B15.K10.Domain.Residual.B15TenDomain
