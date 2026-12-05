module

public import DiskCovering.N27.Lower.Energy.ConormalLift

@[expose] public section

/-! The source-to-ambient stress lift has only finite-dimensional linear
algebra hypotheses. Keep the N27 compatibility entry point while reusing
that theorem from the common energy layer. The actual root, tangent,
structural matrices and their certified ranks are supplied in
`Upper.StressStationarity`. -/
namespace DiskCovering.N27.Upper.StressLift

export DiskCovering.ConormalLift (conormal_lift stationarity_lift)

end DiskCovering.N27.Upper.StressLift
