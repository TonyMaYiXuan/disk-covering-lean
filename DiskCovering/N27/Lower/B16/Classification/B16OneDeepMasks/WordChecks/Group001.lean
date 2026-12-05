module

public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.Data
meta import DiskCovering.N27.Lower.B16.Classification.B16OneDeepMasks.Data
public import DiskCovering.N27.Lower.Posterior.Product.Ranges
meta import DiskCovering.N27.Lower.Posterior.Product.Ranges

@[expose] public section

open DiskCovering.N27.Posterior.Product

namespace DiskCovering.N27.Classification.B16OneDeepMasks.WordChecks.Group001

private theorem part021 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 503 527 :=
  Ranges.ofCheck 503 24 (by native_decide)

private theorem part022 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 527 551 :=
  Ranges.ofCheck 527 24 (by native_decide)

private theorem part023 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 551 575 :=
  Ranges.ofCheck 551 24 (by native_decide)

private theorem part024 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 575 598 :=
  Ranges.ofCheck 575 23 (by native_decide)

private theorem part025 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 598 622 :=
  Ranges.ofCheck 598 24 (by native_decide)

private theorem part026 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 622 646 :=
  Ranges.ofCheck 622 24 (by native_decide)

private theorem part027 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 646 670 :=
  Ranges.ofCheck 646 24 (by native_decide)

private theorem part028 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 670 694 :=
  Ranges.ofCheck 670 24 (by native_decide)

private theorem part029 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 694 718 :=
  Ranges.ofCheck 694 24 (by native_decide)

private theorem part030 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 718 742 :=
  Ranges.ofCheck 718 24 (by native_decide)

private theorem part031 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 742 766 :=
  Ranges.ofCheck 742 24 (by native_decide)

private theorem part032 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 766 790 :=
  Ranges.ofCheck 766 24 (by native_decide)

private theorem part033 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 790 814 :=
  Ranges.ofCheck 790 24 (by native_decide)

private theorem part034 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 814 838 :=
  Ranges.ofCheck 814 24 (by native_decide)

private theorem part035 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 838 862 :=
  Ranges.ofCheck 838 24 (by native_decide)

private theorem part036 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 862 886 :=
  Ranges.ofCheck 862 24 (by native_decide)

private theorem part037 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 886 910 :=
  Ranges.ofCheck 886 24 (by native_decide)

private theorem part038 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 910 934 :=
  Ranges.ofCheck 910 24 (by native_decide)

private theorem part039 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 934 958 :=
  Ranges.ofCheck 934 24 (by native_decide)

private theorem part040 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 958 982 :=
  Ranges.ofCheck 958 24 (by native_decide)

private theorem part041 : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 982 1006 :=
  Ranges.ofCheck 982 24 (by native_decide)

theorem valid : Ranges.Valid DiskCovering.N27.Classification.B16OneDeepMasks.actual.gate 503 1006 :=
  (Ranges.append (Ranges.append (Ranges.append (Ranges.append part021 part022) (Ranges.append part023 (Ranges.append part024 part025))) (Ranges.append (Ranges.append part026 part027) (Ranges.append part028 (Ranges.append part029 part030)))) (Ranges.append (Ranges.append (Ranges.append part031 part032) (Ranges.append part033 (Ranges.append part034 part035))) (Ranges.append (Ranges.append part036 (Ranges.append part037 part038)) (Ranges.append part039 (Ranges.append part040 part041)))))

end DiskCovering.N27.Classification.B16OneDeepMasks.WordChecks.Group001
