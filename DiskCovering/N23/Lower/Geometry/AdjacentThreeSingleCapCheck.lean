module

public import DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapData
meta import DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapData

@[expose] public section

/-! Rational acceptance gates, independent of continuous single-cap proofs. -/
namespace DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapCheck
open Root (gapCap upperRadiusQ)
open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapData

theorem tallPhase_checked : DiskCovering.N23.Lower.Geometry.TallFanPhaseCertificate.check tallPhase=true := by
  native_decide

theorem tip_checked : Energy.SupportCapacity.TangentCertificate.checkSinPi (390896963 / 2500000000) tipSin=true := by
  native_decide

theorem tip_comparison : (25/53 : ℚ)≤tipSin.lo := by
  norm_num [tipSin]

theorem sevenShort0D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sevenShort0D=true := by
  native_decide

theorem sevenShort0E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenShort0E=true := by
  native_decide

theorem sevenShort1D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sevenShort1D=true := by
  native_decide

theorem sevenShort1E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenShort1E=true := by
  native_decide

theorem sevenShort2Omega_checked : DiskCovering.N23.Lower.Geometry.AdjacentFanTangent.check sevenShort2Omega=true := by
  native_decide

theorem sevenShort2E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenShort2E=true := by
  native_decide

theorem sevenShort3E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenShort3E=true := by
  native_decide

theorem sevenShort4E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenShort4E=true := by
  native_decide

theorem sevenShort5E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenShort5E=true := by
  native_decide

theorem sevenShort_budget : ((18859639 / 100000000)+(16322849 / 100000000)+(15303499 / 100000000)+(7130509 / 50000000)+(4475687 / 25000000)+2*(4475687 / 25000000)+(-46264070528359 / 250000000000000) : ℚ)<(2499 / 2500) := by
  norm_num

theorem sevenLong0D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sevenLong0D=true := by
  native_decide

theorem sevenLong0E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenLong0E=true := by
  native_decide

theorem sevenLong1D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sevenLong1D=true := by
  native_decide

theorem sevenLong1E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenLong1E=true := by
  native_decide

theorem sevenLong2Omega_checked : DiskCovering.N23.Lower.Geometry.AdjacentFanTangent.check sevenLong2Omega=true := by
  native_decide

theorem sevenLong2E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenLong2E=true := by
  native_decide

theorem sevenLong3E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenLong3E=true := by
  native_decide

theorem sevenLong4E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenLong4E=true := by
  native_decide

theorem sevenLong5E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sevenLong5E=true := by
  native_decide

theorem sevenLong_budget : ((2306823 / 12500000)+(319767 / 2000000)+(349693 / 2500000)+(13860687 / 100000000)+(17441209 / 100000000)+2*(17441209 / 100000000)+(-146382995715217 / 1000000000000000) : ℚ)<(19997 / 20000) := by
  norm_num

theorem sixCap0D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixCap0D=true := by
  native_decide

theorem sixCap0F_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixCap0F=true := by
  native_decide

theorem sixCap0C_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixCap0C=true := by
  native_decide

theorem sixCap1D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixCap1D=true := by
  native_decide

theorem sixCap1F_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixCap1F=true := by
  native_decide

theorem sixCap1C_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixCap1C=true := by
  native_decide

theorem sixCap2Omega_checked : DiskCovering.N23.Lower.Geometry.AdjacentFanTangent.check sixCap2Omega=true := by
  native_decide

theorem sixCap2E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixCap2E=true := by
  native_decide

theorem sixCap3E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixCap3E=true := by
  native_decide

theorem sixCap4E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixCap4E=true := by
  native_decide

theorem sixCap5E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixCap5E=true := by
  native_decide

theorem sixCap_budget : ((1323781 / 6250000)+(20047387 / 100000000)+(20839889 / 50000000)+(16518377 / 100000000)+(636273 / 3125000)+2*(636273 / 3125000)+(-909430054295491 / 1500000000000000) : ℚ)<(999 / 1000) := by
  norm_num

theorem sixOutside0D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixOutside0D=true := by
  native_decide

theorem sixOutside0F_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixOutside0F=true := by
  native_decide

theorem sixOutside0C_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixOutside0C=true := by
  native_decide

theorem sixOutside1D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixOutside1D=true := by
  native_decide

theorem sixOutside1E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixOutside1E=true := by
  native_decide

theorem sixOutside2Omega_checked : DiskCovering.N23.Lower.Geometry.AdjacentFanTangent.check sixOutside2Omega=true := by
  native_decide

theorem sixOutside2E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixOutside2E=true := by
  native_decide

theorem sixOutside3E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixOutside3E=true := by
  native_decide

theorem sixOutside4F_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixOutside4F=true := by
  native_decide

theorem sixOutside4C_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixOutside4C=true := by
  native_decide

theorem sixOutside5E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixOutside5E=true := by
  native_decide

theorem sixOutside_budget : ((10407041 / 50000000)+(1150229 / 6250000)+(5380013 / 12500000)+(16338129 / 100000000)+(3955211 / 20000000)+2*(20283589 / 100000000)+(-19448112563564401 / 32000000000000000) : ℚ)<(491 / 500) := by
  norm_num

theorem sixTipDeficit0D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixTipDeficit0D=true := by
  native_decide

theorem sixTipDeficit0E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixTipDeficit0E=true := by
  native_decide

theorem sixTipDeficit1D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixTipDeficit1D=true := by
  native_decide

theorem sixTipDeficit1F_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixTipDeficit1F=true := by
  native_decide

theorem sixTipDeficit1C_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixTipDeficit1C=true := by
  native_decide

theorem sixTipDeficit2Omega_checked : DiskCovering.N23.Lower.Geometry.AdjacentFanTangent.check sixTipDeficit2Omega=true := by
  native_decide

theorem sixTipDeficit2F_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixTipDeficit2F=true := by
  native_decide

theorem sixTipDeficit2C_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixTipDeficit2C=true := by
  native_decide

theorem sixTipDeficit3E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixTipDeficit3E=true := by
  native_decide

theorem sixTipDeficit4E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixTipDeficit4E=true := by
  native_decide

theorem sixTipDeficit5E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixTipDeficit5E=true := by
  native_decide

theorem sixTipDeficit_budget : ((21448819 / 100000000)+(5254791 / 25000000)+(6676611 / 20000000)+(174099 / 1000000)+(9976661 / 50000000)+2*(9976661 / 50000000)+(-317601299998111 / 600000000000000) : ℚ)<(50097 / 50000) := by
  norm_num

theorem sixTipTall0D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixTipTall0D=true := by
  native_decide

theorem sixTipTall0E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixTipTall0E=true := by
  native_decide

theorem sixTipTall1D_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixTipTall1D=true := by
  native_decide

theorem sixTipTall1C_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixTipTall1C=true := by
  native_decide

theorem sixTipTall2Omega_checked : DiskCovering.N23.Lower.Geometry.AdjacentFanTangent.check sixTipTall2Omega=true := by
  native_decide

theorem sixTipTall2C_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap sixTipTall2C=true := by
  native_decide

theorem sixTipTall3E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixTipTall3E=true := by
  native_decide

theorem sixTipTall4E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixTipTall4E=true := by
  native_decide

theorem sixTipTall5E_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check sixTipTall5E=true := by
  native_decide

theorem sixTipTall_budget : ((5377419 / 25000000)+(20808863 / 100000000)+(18144593 / 50000000)+(17008637 / 100000000)+(10004299 / 50000000)+2*(10004299 / 50000000)+(-836665472650507 / 1500000000000000) : ℚ)<(2497 / 2500) := by
  norm_num

end DiskCovering.N23.Lower.Geometry.AdjacentThreeSingleCapCheck
