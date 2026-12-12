module

public import DiskCovering.N23.Lower.Geometry.StarPriceCertificate
meta import DiskCovering.N23.Lower.Geometry.StarPriceCertificate

@[expose] public section

namespace DiskCovering.N23.Lower.Geometry.StarPrice

def etaPlusCert : Cert where
  eta := (12 / 25)
  turn := (12407045251 / 62500000000)
  ceiling := (924114289 / 500000000)
  sinLo := ![(948127321243 / 1000000000000), (602801970879 / 1000000000000)]
  sinHi := ![(237031830311 / 250000000000), (1883756159 / 3125000000)]
  cosLo := ![(317890834581 / 1000000000000), (-797890834579 / 1000000000000)]
  cosHi := ![(158945417291 / 500000000000), (-398945417289 / 500000000000)]

theorem etaPlus_checked : etaPlusCert.check=true := by native_decide

def etaMinusCert : Cert where
  eta := (-12 / 25)
  turn := (69128531193 / 500000000000)
  ceiling := (839590857 / 1000000000)
  sinLo := ![(381743310903 / 500000000000), (986155423503 / 1000000000000)]
  sinHi := ![(763486621807 / 1000000000000), (61634713969 / 62500000000)]
  cosLo := ![(645823643359 / 1000000000000), (-33164728671 / 200000000000)]
  cosHi := ![(4036397771 / 6250000000), (-82911821677 / 500000000000)]

theorem etaMinus_checked : etaMinusCert.check=true := by native_decide

def halfPlusCert : Cert where
  eta := (1 / 2)
  turn := (1 / 5)
  ceiling := (936633837 / 500000000)
  sinLo := ![(190211303259 / 200000000000), (146946313073 / 250000000000)]
  sinHi := ![(118882064537 / 125000000000), (587785252293 / 1000000000000)]
  cosLo := ![(154508497187 / 500000000000), (-1294427191 / 1600000000)]
  cosHi := ![(494427191 / 1600000000), (-404508497187 / 500000000000)]

theorem halfPlus_checked : halfPlusCert.check=true := by native_decide

def halfMinusCert : Cert where
  eta := (-1 / 2)
  turn := (1370935573 / 10000000000)
  ceiling := (822290067 / 1000000000)
  sinLo := ![(94843119597 / 125000000000), (988474444939 / 1000000000000)]
  sinHi := ![(758744956777 / 1000000000000), (49423722247 / 50000000000)]
  cosLo := ![(130277563773 / 200000000000), (-151387818869 / 1000000000000)]
  cosHi := ![(325693909433 / 500000000000), (-37846954717 / 250000000000)]

theorem halfMinus_checked : halfMinusCert.check=true := by native_decide

end DiskCovering.N23.Lower.Geometry.StarPrice
