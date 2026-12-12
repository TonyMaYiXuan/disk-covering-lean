module

public import DiskCovering.N30.Lower.Classification.EighteenEar.Footprint
public import DiskCovering.N30.Lower.Classification.TwoFanRoleData

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenEar

open TwoFan.Prices.Radial
open scoped BigOperators Classical
noncomputable section

/-- The folded three-step gap and the other six actual gaps. The only extra
branches distinguish which of two real radial lengths the shared owner pays. -/
structure Domain (r : Fin 10) where
  a : Fin 9→ℝ
  g : Fin 9→ℝ
  closing : ℝ
  aperture : ∀ i,0≤a i ∧ a i≤0.219806
  same : ∀ i j,group r i=group r j → a i=a j
  funds : ∀ {m : ℕ} (e : Fin m→Fin 9),Function.Injective (fun i=>group r (e i)) →
    Real.pi-(18-(m:ℝ))*0.219806≤∑ i,a (e i)
  turn : 2*Real.pi≤g 1+g 2+g 3+g 4+g 5+g 6+closing
  short : ∀ i,g i≤halfChord 1 1 (a i)+halfChord 1 1 (a (next i))
  repeated_gap : r≠0 → g (repeated r)≤2*halfChord 0 1 (a (repeated r))
  «seal» : closing≤halfChord 1 2 (a 7)+halfChord 1 2 (a 1)
  tip_cap : closing≤halfChord 1 1 (a 7)+halfChord 1 1 (a 1)+halfChord 2 1 (a 8)+halfChord 2 1 (a 0)
  left : r=1 →
    (g 1≤halfChord 0.98 1 (a 1)+halfChord 1 1 (a 2) ∧ closing≤halfChord 1 2 (a 7)+halfChord 0.98 2 (a 1)) ∨
    closing≤halfChord 1 1 (a 7)+halfChord 1 1 (a 8)+halfChord 1 1.5 (a 8)+halfChord 0 1.5 (a 1)+0.066
  right : r=8 →
    (g 6≤halfChord 0.98 1 (a 7)+halfChord 1 1 (a 6) ∧ closing≤halfChord 1 2 (a 1)+halfChord 0.98 2 (a 7)) ∨
    closing≤halfChord 1 1 (a 1)+halfChord 1 1 (a 0)+halfChord 1 1.5 (a 0)+halfChord 0 1.5 (a 7)+0.066
  ear_owner : r≠9

end
end DiskCovering.N30.Lower.Classification.EighteenEar
