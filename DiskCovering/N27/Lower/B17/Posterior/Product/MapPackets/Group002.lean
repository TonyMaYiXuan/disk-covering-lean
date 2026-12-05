module

public import DiskCovering.N27.Lower.B17.Posterior.Product.MapInputs
meta import DiskCovering.N27.Lower.B17.Posterior.Product.MapInputs
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.MapPackets.Group002

private theorem part032 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 754 777 :=
  Ranges.ofCheck 754 23 (by native_decide)

private theorem part033 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 777 801 :=
  Ranges.ofCheck 777 24 (by native_decide)

private theorem part034 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 801 825 :=
  Ranges.ofCheck 801 24 (by native_decide)

private theorem part035 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 825 848 :=
  Ranges.ofCheck 825 23 (by native_decide)

private theorem part036 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 848 872 :=
  Ranges.ofCheck 848 24 (by native_decide)

private theorem part037 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 872 895 :=
  Ranges.ofCheck 872 23 (by native_decide)

private theorem part038 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 895 919 :=
  Ranges.ofCheck 895 24 (by native_decide)

private theorem part039 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 919 942 :=
  Ranges.ofCheck 919 23 (by native_decide)

private theorem part040 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 942 966 :=
  Ranges.ofCheck 942 24 (by native_decide)

private theorem part041 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 966 990 :=
  Ranges.ofCheck 966 24 (by native_decide)

private theorem part042 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 990 1013 :=
  Ranges.ofCheck 990 23 (by native_decide)

private theorem part043 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 1013 1037 :=
  Ranges.ofCheck 1013 24 (by native_decide)

private theorem part044 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 1037 1060 :=
  Ranges.ofCheck 1037 23 (by native_decide)

private theorem part045 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 1060 1084 :=
  Ranges.ofCheck 1060 24 (by native_decide)

private theorem part046 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 1084 1107 :=
  Ranges.ofCheck 1084 23 (by native_decide)

private theorem part047 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 1107 1131 :=
  Ranges.ofCheck 1107 24 (by native_decide)

private theorem part048 : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 1131 1155 :=
  Ranges.ofCheck 1131 24 (by native_decide)

theorem valid : Ranges.Valid DiskCovering.N27.Posterior.Product.MapInputs.packetAt 754 1155 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part032 part033) (Ranges.append part034 part035)) (Ranges.append (Ranges.append part036 part037) (Ranges.append part038 part039))) (Ranges.append (Ranges.append (Ranges.append part040 part041) (Ranges.append part042 part043)) (Ranges.append (Ranges.append part044 part045) (Ranges.append part046 (Ranges.append part047 part048)))))

end DiskCovering.N27.Posterior.Product.MapPackets.Group002
