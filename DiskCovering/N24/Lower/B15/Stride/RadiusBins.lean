module

public import DiskCovering.N24.Lower.B15.Stride.RadiusData
public import DiskCovering.N24.Lower.B15.Circle.SixGuardRadius
meta import DiskCovering.N24.Lower.B15.Stride.RadiusData

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Stride.RadialCost
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.N24.Lower.B15.Stride.RadialCost.RadiusData DiskCovering.N24.Lower.B15.Circle Circle.SixGuardRadius Radial.DirectPrice DiskCovering.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators

abbrev Bin := Fin nbin
def rawR (k : Bin) := data.1.getD k.val 0
def rawY (k : Bin) : Int := if k.val+1<nbin then ((k.val+1)*20:ℕ) else 78888
def floorR (k : Bin) : ℚ := rawR k/10^7
def shareHi (k : Bin) : ℚ := rawY k/10^6
def shareLo (k : Bin) : ℚ := (k.val:ℚ)*20/10^6
def sr (k : Bin) := if k.val=0 then 0 else (DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds (shareLo k/2)).1
def cr (k : Bin) := if k.val=0 then 1 else (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds (shareLo k/2)).1

def fit (k : Bin) := let b:=cr k-comparisonQ*floorR k
  decide (0≤shareLo k/2 ∧ shareLo k/2≤1 ∧ 0≤sr k ∧ 0≤b ∧ comparisonQ^2-(sr k)^2≤b^2 ∧
    0≤floorR k ∧ (comparisonQ*floorR k)^2≤1-comparisonQ^2)
set_option maxRecDepth 8192 in
theorem fitted : ∀ k : Bin,fit k=true := by native_decide

open scoped Classical

private theorem eligible {a : ℝ} (dom : a∈physicalDomain comparisonRadius) :
    ∃ k : Bin,(shareLo k:ℝ)≤a ∧ a≤(shareHi k:ℝ) := by
  let q:=a*(10^6/20)
  have pos : 0≤q := mul_nonneg dom.1 (by norm_num)
  let j:=⌊q⌋₊
  let k : Bin := ⟨min j (nbin - 1), (min_le_right _ _).trans_lt (by decide)⟩
  have l:=(Nat.floor_le pos)
  have u:=Nat.lt_floor_add_one q
  refine ⟨k,?_,?_⟩
  · have e : (k.val:ℝ)≤(j:ℝ) := by exact_mod_cast (min_le_left j (nbin-1))
    change (j : ℝ) ≤ a * (10 ^ 6 / 20) at l
    unfold shareLo
    push_cast
    linarith only [l, e]
  · by_cases last : k.val+1<nbin
    · have lt : j < nbin - 1 := by
        by_contra! h
        have atEnd : k.val = nbin - 1 := min_eq_right h
        rw [atEnd] at last
        exact (by decide : ¬ (nbin - 1) + 1 < nbin) last
      have eq : k.val = j := min_eq_left lt.le
      unfold shareHi rawY
      rw [ite_eq_left last, eq]
      push_cast
      change a * (10 ^ 6 / 20) < (j : ℝ) + 1 at u
      linarith only [u]
    · have hi := dom.2.trans DiskCovering.N24.Lower.B15.Radial.arc_cap
      have eq : shareHi k=Radial.SevenGapData.cap := by norm_num [shareHi,rawY,last,Radial.SevenGapData.cap]
      rw [eq];exact hi

noncomputable section
theorem clippedTop (p : Point) : Circle.SixGuardRadius.normRadius p≤(RadiusData.top:ℝ) := by
  have u : 0<comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
  have bound : Circle.SixGuardRadius.cut≤comparisonRadius*(RadiusData.top:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num [comparisonRadius,comparisonQ,RadiusData.top]
  apply (div_le_iff₀ u).mpr
  exact (min_le_right _ _).trans (by simpa only [mul_comm] using bound)

/-- The priced angular responsibility and the radius lower bound use the same
physical quantity throughout the selected real bin. -/
theorem of_share {a r : ℝ} (dom : a∈physicalDomain comparisonRadius)
    (low : radialT comparisonRadius a≤r) :
    ∃ k : Bin,(floorR k:ℝ)≤r ∧ a≤(shareHi k:ℝ) := by
  let u:=comparisonRadius
  have up : 0<u := by norm_num [u,comparisonRadius,comparisonQ]
  have third : u<1/3 := by norm_num [u,comparisonRadius,comparisonQ]
  obtain ⟨k,lo,hi⟩:=eligible dom
  let l:ℝ:=shareLo k
  obtain ⟨l0,l1,s0,br,root,gn,under⟩:=of_decide_eq_true (fitted k)
  have belongs : l∈physicalDomain u := ⟨by have := (by exact_mod_cast l0 : 0≤(shareLo k:ℝ)/2);dsimp [l];linarith,lo.trans dom.2⟩
  have sinBound : (sr k:ℝ)≤Real.sin (Real.pi*l) ∧ (cr k:ℝ)≤Real.cos (Real.pi*l) := by
    by_cases zero : k.val=0
    · simp [sr,cr,zero,l,shareLo]
    · have S:=(DiskCovering.Exact.Interval.RationalTrig.sinTurn_enclosed (shareLo k/2) ⟨l0,l1⟩).1
      have T:=(DiskCovering.Exact.Interval.RationalTrig.cosTurn_enclosed (shareLo k/2) ⟨l0,l1⟩).1
      simp only [sr,cr,zero,ite_false];push_cast at S T
      simpa only [l,show 2*Real.pi*((shareLo k:ℝ)/2)=Real.pi*(shareLo k:ℝ) by ring] using And.intro S T
  have sn : 0≤(sr k:ℝ) := by exact_mod_cast s0
  have b0 : 0 ≤ (cr k : ℝ) - u * (floorR k : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr br
    push_cast at h
    exact h
  have rr : u ^ 2 - (sr k : ℝ) ^ 2 ≤ ((cr k : ℝ) - u * (floorR k : ℝ)) ^ 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr root
    push_cast at h
    exact h
  have sq := pow_le_pow_left₀ sn sinBound.1 2
  have rad : radialRoot u l ≤ (cr k:ℝ)-u*(floorR k:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨b0,by linarith only [rr,sq]⟩
  have floorAt : (floorR k:ℝ)≤radialT u l := by
    apply (le_div_iff₀ up).mpr;unfold outerRadius;linarith only [sinBound.2,rad,mul_comm u (floorR k:ℝ)]
  have monotone:=(DiskCovering.Energy.SupportCapacity.ThirdRadius.radial_properties up third).2.monotoneOn belongs dom lo
  exact ⟨k,floorAt.trans (monotone.trans low),hi⟩
end
end DiskCovering.N24.Lower.B15.Stride.RadialCost
