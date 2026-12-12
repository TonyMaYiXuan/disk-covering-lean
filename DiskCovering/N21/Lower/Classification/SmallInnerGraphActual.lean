module

public import DiskCovering.N21.Lower.Classification.SmallInnerGraphActual.Block000
public import DiskCovering.N21.Lower.Classification.SmallInnerGraphActual.Block001
public import DiskCovering.N21.Lower.Classification.SmallInnerGraphActual.Block002
public import DiskCovering.N21.Lower.Classification.SmallInnerGraphActual.Block003
public import DiskCovering.N21.Lower.Classification.SmallInnerGraphActual.Block004

@[expose] public section

namespace DiskCovering.N21.Lower.Classification.SmallInnerGraph
open SmallInnerGraphActual.SmallInnerGraph (check_k6_extra check_k7_extra check_k7_plain check_k8_extra check_k8_plain)

theorem classify_k7_plain (G : Graph 7) (hG : Valid 7 false G) :
    Goal 7 false G :=
  complete Data.k7_plain check_k7_plain G hG

theorem classify_k8_plain (G : Graph 8) (hG : Valid 8 false G) :
    Goal 8 false G :=
  complete Data.k8_plain check_k8_plain G hG

theorem classify_k6_extra (G : Graph 7) (hG : Valid 6 true G) :
    Goal 6 true G :=
  complete Data.k6_extra check_k6_extra G hG

theorem classify_k7_extra (G : Graph 8) (hG : Valid 7 true G) :
    Goal 7 true G :=
  complete Data.k7_extra check_k7_extra G hG

theorem classify_k8_extra (G : Graph 9) (hG : Valid 8 true G) :
    Goal 8 true G :=
  complete Data.k8_extra check_k8_extra G hG

end DiskCovering.N21.Lower.Classification.SmallInnerGraph
