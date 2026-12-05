module

public import DiskCovering.N27.Lower.B14.Area.Block029.Data
meta import DiskCovering.N27.Lower.B14.Area.Block029.Data
public import DiskCovering.N27.Lower.B14.Area.Sound
meta import DiskCovering.N27.Lower.B14.Area.Sound

@[expose] public section

namespace DiskCovering.N27.Area.B14.Block029

theorem accepted : accepts payload keys = true := by native_decide
def certified : Block := checkedBlock payload keys accepted

end DiskCovering.N27.Area.B14.Block029
