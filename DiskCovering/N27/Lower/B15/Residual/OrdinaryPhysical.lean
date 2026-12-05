module

public import DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical

@[expose] public section

/-! Compatibility specialization of the common closed-gap network theorem
at fifteen owners. The original 574 source IDs, pure inputs, check values,
and public interfaces are unchanged. -/
namespace DiskCovering.N27.Residual.OrdinaryPhysical

abbrev cap := GeneralOrdinaryPhysical.cap
abbrev massBounds := GeneralOrdinaryPhysical.massBounds 15
abbrev system := GeneralOrdinaryPhysical.system 15
abbrev «prefix» := @GeneralOrdinaryPhysical.prefix 15
abbrev frequency := @GeneralOrdinaryPhysical.frequency 15
abbrev constant := @GeneralOrdinaryPhysical.constant 15
noncomputable abbrev angles := @GeneralOrdinaryPhysical.angles 15
noncomputable abbrev framedAngle := GeneralOrdinaryPhysical.framedAngle
abbrev Deficits := @GeneralOrdinaryPhysical.Deficits 15
abbrev deficits_holds := @GeneralOrdinaryPhysical.deficits_holds 15
abbrev phase_identity := @GeneralOrdinaryPhysical.phase_identity 15
abbrev price := @GeneralOrdinaryPhysical.price 15
abbrev Certificate (free rods pairs : ℕ) := GeneralOrdinaryPhysical.Certificate 15 free rods pairs

namespace Certificate
abbrev check := @GeneralOrdinaryPhysical.Certificate.check 15
abbrev sound := @GeneralOrdinaryPhysical.Certificate.sound 15
abbrev sound_framed := @GeneralOrdinaryPhysical.Certificate.sound_framed 15
end Certificate

abbrev Entry := GeneralOrdinaryPhysical.Entry 15
namespace Entry
abbrev check := @GeneralOrdinaryPhysical.Entry.check 15
end Entry


end DiskCovering.N27.Residual.OrdinaryPhysical
