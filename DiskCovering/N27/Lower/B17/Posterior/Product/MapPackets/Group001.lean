module

public import DiskCovering.N27.Lower.B17.Posterior.Product.MapInputs
meta import DiskCovering.N27.Lower.B17.Posterior.Product.MapInputs
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.MapPackets.Group001

private theorem part016 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 377 400 :=
  Ranges.ofCheck 377 23 (by native_decide)

private theorem part017 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 400 424 :=
  Ranges.ofCheck 400 24 (by native_decide)

private theorem part018 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 424 447 :=
  Ranges.ofCheck 424 23 (by native_decide)

private theorem part019 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 447 471 :=
  Ranges.ofCheck 447 24 (by native_decide)

private theorem part020 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 471 495 :=
  Ranges.ofCheck 471 24 (by native_decide)

private theorem part021 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 495 518 :=
  Ranges.ofCheck 495 23 (by native_decide)

private theorem part022 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 518 542 :=
  Ranges.ofCheck 518 24 (by native_decide)

private theorem part023 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 542 565 :=
  Ranges.ofCheck 542 23 (by native_decide)

private theorem part024 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 565 589 :=
  Ranges.ofCheck 565 24 (by native_decide)

private theorem part025 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 589 612 :=
  Ranges.ofCheck 589 23 (by native_decide)

private theorem part026 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 612 636 :=
  Ranges.ofCheck 612 24 (by native_decide)

private theorem part027 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 636 660 :=
  Ranges.ofCheck 636 24 (by native_decide)

private theorem part028 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 660 683 :=
  Ranges.ofCheck 660 23 (by native_decide)

private theorem part029 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 683 707 :=
  Ranges.ofCheck 683 24 (by native_decide)

private theorem part030 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 707 730 :=
  Ranges.ofCheck 707 23 (by native_decide)

private theorem part031 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 730 754 :=
  Ranges.ofCheck 730 24 (by native_decide)

theorem valid : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 377 754 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part016 part017) (Ranges.append part018 part019)) (Ranges.append (Ranges.append part020 part021) (Ranges.append part022 part023))) (Ranges.append (Ranges.append (Ranges.append part024 part025) (Ranges.append part026 part027)) (Ranges.append (Ranges.append part028 part029) (Ranges.append part030 part031))))

end DiskCovering.N27.Posterior.Product.MapPackets.Group001
