module

public import DiskCovering.N25.Lower.B16.Plane.Radial.Block000
public import DiskCovering.N25.Lower.B16.Plane.Radial.Block001
public import DiskCovering.N25.Lower.B16.Plane.Radial.Block002
public import DiskCovering.N25.Lower.B16.Plane.Radial.Block003
public import DiskCovering.N25.Lower.B16.Plane.Radial.Block004
public import DiskCovering.N25.Lower.B16.Plane.Radial.Block005
public import DiskCovering.N25.Lower.B16.Plane.Radial.Block006
public import DiskCovering.N25.Lower.B16.Plane.Radial.Block007
public import DiskCovering.N25.Lower.B16.Plane.Radial.Block008
public import DiskCovering.N25.Lower.B16.Plane.Radial.Block009
public import DiskCovering.N25.Lower.B16.Plane.Radial.Block010
public import DiskCovering.N25.Lower.B16.Plane.Radial.Block011
public import DiskCovering.N25.Lower.B16.Plane.Radial.Block012
public import DiskCovering.N25.Lower.B16.Plane.Radial.Block013

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Radial

open DiskCovering.N25.Lower.Classification

theorem checked (k : Fin 112) : DiskCovering.N25.Lower.Energy.RadialPlane.check DiskCovering.N25.Lower.B16.LensEnvelope.U DiskCovering.N25.Lower.B16.LensEnvelope.A DiskCovering.N25.Lower.B16.LensEnvelope.B (entry k)=true := by
  fin_cases k
  · exact List.all_eq_true.mp Block000.actual_check 0 (by decide)
  · exact List.all_eq_true.mp Block000.actual_check 1 (by decide)
  · exact List.all_eq_true.mp Block000.actual_check 2 (by decide)
  · exact List.all_eq_true.mp Block000.actual_check 3 (by decide)
  · exact List.all_eq_true.mp Block000.actual_check 4 (by decide)
  · exact List.all_eq_true.mp Block000.actual_check 5 (by decide)
  · exact List.all_eq_true.mp Block000.actual_check 6 (by decide)
  · exact List.all_eq_true.mp Block000.actual_check 7 (by decide)
  · exact List.all_eq_true.mp Block001.actual_check 8 (by decide)
  · exact List.all_eq_true.mp Block001.actual_check 9 (by decide)
  · exact List.all_eq_true.mp Block001.actual_check 10 (by decide)
  · exact List.all_eq_true.mp Block001.actual_check 11 (by decide)
  · exact List.all_eq_true.mp Block001.actual_check 12 (by decide)
  · exact List.all_eq_true.mp Block001.actual_check 13 (by decide)
  · exact List.all_eq_true.mp Block001.actual_check 14 (by decide)
  · exact List.all_eq_true.mp Block001.actual_check 15 (by decide)
  · exact List.all_eq_true.mp Block002.actual_check 16 (by decide)
  · exact List.all_eq_true.mp Block002.actual_check 17 (by decide)
  · exact List.all_eq_true.mp Block002.actual_check 18 (by decide)
  · exact List.all_eq_true.mp Block002.actual_check 19 (by decide)
  · exact List.all_eq_true.mp Block002.actual_check 20 (by decide)
  · exact List.all_eq_true.mp Block002.actual_check 21 (by decide)
  · exact List.all_eq_true.mp Block002.actual_check 22 (by decide)
  · exact List.all_eq_true.mp Block002.actual_check 23 (by decide)
  · exact List.all_eq_true.mp Block003.actual_check 24 (by decide)
  · exact List.all_eq_true.mp Block003.actual_check 25 (by decide)
  · exact List.all_eq_true.mp Block003.actual_check 26 (by decide)
  · exact List.all_eq_true.mp Block003.actual_check 27 (by decide)
  · exact List.all_eq_true.mp Block003.actual_check 28 (by decide)
  · exact List.all_eq_true.mp Block003.actual_check 29 (by decide)
  · exact List.all_eq_true.mp Block003.actual_check 30 (by decide)
  · exact List.all_eq_true.mp Block003.actual_check 31 (by decide)
  · exact List.all_eq_true.mp Block004.actual_check 32 (by decide)
  · exact List.all_eq_true.mp Block004.actual_check 33 (by decide)
  · exact List.all_eq_true.mp Block004.actual_check 34 (by decide)
  · exact List.all_eq_true.mp Block004.actual_check 35 (by decide)
  · exact List.all_eq_true.mp Block004.actual_check 36 (by decide)
  · exact List.all_eq_true.mp Block004.actual_check 37 (by decide)
  · exact List.all_eq_true.mp Block004.actual_check 38 (by decide)
  · exact List.all_eq_true.mp Block004.actual_check 39 (by decide)
  · exact List.all_eq_true.mp Block005.actual_check 40 (by decide)
  · exact List.all_eq_true.mp Block005.actual_check 41 (by decide)
  · exact List.all_eq_true.mp Block005.actual_check 42 (by decide)
  · exact List.all_eq_true.mp Block005.actual_check 43 (by decide)
  · exact List.all_eq_true.mp Block005.actual_check 44 (by decide)
  · exact List.all_eq_true.mp Block005.actual_check 45 (by decide)
  · exact List.all_eq_true.mp Block005.actual_check 46 (by decide)
  · exact List.all_eq_true.mp Block005.actual_check 47 (by decide)
  · exact List.all_eq_true.mp Block006.actual_check 48 (by decide)
  · exact List.all_eq_true.mp Block006.actual_check 49 (by decide)
  · exact List.all_eq_true.mp Block006.actual_check 50 (by decide)
  · exact List.all_eq_true.mp Block006.actual_check 51 (by decide)
  · exact List.all_eq_true.mp Block006.actual_check 52 (by decide)
  · exact List.all_eq_true.mp Block006.actual_check 53 (by decide)
  · exact List.all_eq_true.mp Block006.actual_check 54 (by decide)
  · exact List.all_eq_true.mp Block006.actual_check 55 (by decide)
  · exact List.all_eq_true.mp Block007.actual_check 56 (by decide)
  · exact List.all_eq_true.mp Block007.actual_check 57 (by decide)
  · exact List.all_eq_true.mp Block007.actual_check 58 (by decide)
  · exact List.all_eq_true.mp Block007.actual_check 59 (by decide)
  · exact List.all_eq_true.mp Block007.actual_check 60 (by decide)
  · exact List.all_eq_true.mp Block007.actual_check 61 (by decide)
  · exact List.all_eq_true.mp Block007.actual_check 62 (by decide)
  · exact List.all_eq_true.mp Block007.actual_check 63 (by decide)
  · exact List.all_eq_true.mp Block008.actual_check 64 (by decide)
  · exact List.all_eq_true.mp Block008.actual_check 65 (by decide)
  · exact List.all_eq_true.mp Block008.actual_check 66 (by decide)
  · exact List.all_eq_true.mp Block008.actual_check 67 (by decide)
  · exact List.all_eq_true.mp Block008.actual_check 68 (by decide)
  · exact List.all_eq_true.mp Block008.actual_check 69 (by decide)
  · exact List.all_eq_true.mp Block008.actual_check 70 (by decide)
  · exact List.all_eq_true.mp Block008.actual_check 71 (by decide)
  · exact List.all_eq_true.mp Block009.actual_check 72 (by decide)
  · exact List.all_eq_true.mp Block009.actual_check 73 (by decide)
  · exact List.all_eq_true.mp Block009.actual_check 74 (by decide)
  · exact List.all_eq_true.mp Block009.actual_check 75 (by decide)
  · exact List.all_eq_true.mp Block009.actual_check 76 (by decide)
  · exact List.all_eq_true.mp Block009.actual_check 77 (by decide)
  · exact List.all_eq_true.mp Block009.actual_check 78 (by decide)
  · exact List.all_eq_true.mp Block009.actual_check 79 (by decide)
  · exact List.all_eq_true.mp Block010.actual_check 80 (by decide)
  · exact List.all_eq_true.mp Block010.actual_check 81 (by decide)
  · exact List.all_eq_true.mp Block010.actual_check 82 (by decide)
  · exact List.all_eq_true.mp Block010.actual_check 83 (by decide)
  · exact List.all_eq_true.mp Block010.actual_check 84 (by decide)
  · exact List.all_eq_true.mp Block010.actual_check 85 (by decide)
  · exact List.all_eq_true.mp Block010.actual_check 86 (by decide)
  · exact List.all_eq_true.mp Block010.actual_check 87 (by decide)
  · exact List.all_eq_true.mp Block011.actual_check 88 (by decide)
  · exact List.all_eq_true.mp Block011.actual_check 89 (by decide)
  · exact List.all_eq_true.mp Block011.actual_check 90 (by decide)
  · exact List.all_eq_true.mp Block011.actual_check 91 (by decide)
  · exact List.all_eq_true.mp Block011.actual_check 92 (by decide)
  · exact List.all_eq_true.mp Block011.actual_check 93 (by decide)
  · exact List.all_eq_true.mp Block011.actual_check 94 (by decide)
  · exact List.all_eq_true.mp Block011.actual_check 95 (by decide)
  · exact List.all_eq_true.mp Block012.actual_check 96 (by decide)
  · exact List.all_eq_true.mp Block012.actual_check 97 (by decide)
  · exact List.all_eq_true.mp Block012.actual_check 98 (by decide)
  · exact List.all_eq_true.mp Block012.actual_check 99 (by decide)
  · exact List.all_eq_true.mp Block012.actual_check 100 (by decide)
  · exact List.all_eq_true.mp Block012.actual_check 101 (by decide)
  · exact List.all_eq_true.mp Block012.actual_check 102 (by decide)
  · exact List.all_eq_true.mp Block012.actual_check 103 (by decide)
  · exact List.all_eq_true.mp Block013.actual_check 104 (by decide)
  · exact List.all_eq_true.mp Block013.actual_check 105 (by decide)
  · exact List.all_eq_true.mp Block013.actual_check 106 (by decide)
  · exact List.all_eq_true.mp Block013.actual_check 107 (by decide)
  · exact List.all_eq_true.mp Block013.actual_check 108 (by decide)
  · exact List.all_eq_true.mp Block013.actual_check 109 (by decide)
  · exact List.all_eq_true.mp Block013.actual_check 110 (by decide)
  · exact List.all_eq_true.mp Block013.actual_check 111 (by decide)

end DiskCovering.N25.Lower.B16.Plane.Radial
