module

public import DiskCovering.N29.Lower.B15.K12.LensPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Sharp
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab (enclosures flux kappa lowerProduct product_bound q roof roof_bound unitWave upperVariance variance_bound xi xi_bound)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep (StripAt fee)
open Exact.Interval Geometry.Circle.HarmonicCapTree B16.Ear.Classification.SixteenSingleEar.Ten.Quiet

def stop (T F : Bounds) : Bool :=decide (
  |midpoint T|≤7 ∧ |midpoint F|≤7 ∧ |midpoint (addBounds T F)|≤7 ∧
  (upperVariance T F<0 ∨ (
    0≤kappa T F ∧ upperVariance T F≤(kappa T F)^2*(4*lowerProduct T F+upperVariance T F) ∧
    -(38961/10000)<flux T F-roof (77/100) F ∧
    -(38362/10000)<flux T F+(7/20)*xi T F-DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Lens.reduced F)))

def search (T F : Bounds) : ℕ→Bool
  | 0=>stop T F
  | k+1=>stop T F || (if 3*(T.hi-T.lo)≥F.hi-F.lo then
        search (leftHalf T) F k && search (rightHalf T) F k
      else search T (leftHalf F) k && search T (rightHalf F) k)

noncomputable section

def Paid (t _φ P V L : ℝ) : Prop :=
  -(38961/10000)<P*Real.sin t/2-(99/8)*t-apexCap L (77/100) ∧
  -(38362/10000)<P*Real.sin t/2-(99/8)*t+(7/20)*max 0 ((Real.pi-t)/2-DiskCovering.N29.Lower.Classification.TriangleRadialAngles.imbalance P V t)-DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Lens.price L

theorem stop_sound {T F : Bounds} {t φ P V L : ℝ} (H : StripAt q t φ P V L) (dp : 0<L)
    (st : Contains T t) (sf : Contains F φ) (ok : stop T F=true) : Paid t φ P V L := by
  obtain ⟨ta,fa,ba,how⟩:=of_decide_eq_true ok
  have E:=enclosures H st sf ta fa ba
  rcases how with out|⟨pre,cert,ordinary,adjusted⟩
  · have hi : (upperVariance T F:ℝ)<0:=by exact_mod_cast out
    exact ((H.variance.trans (variance_bound H E)).not_gt hi).elim
  have x:=xi_bound H E st pre cert
  have bare:=roof_bound (77/100) (by norm_num) H.phase.1 H.phase.2 sf E.sf E.cf H.chord
  have fee:=DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Lens.ceiling H sf E dp
  have p:=product_bound H E
  have n : 0≤(unitWave false T).lo:=le_max_left _ _
  have v:=mul_le_mul p.1 E.st.1 (by exact_mod_cast n) (by linarith only [H.inner])
  have real : (flux T F:ℝ)≤P*Real.sin t/2-(99/8)*t :=by unfold flux;push_cast;linarith only [v,st.2]
  have first := (Rat.cast_lt (K:=ℝ)).mpr ordinary
  have second := (Rat.cast_lt (K:=ℝ)).mpr adjusted
  push_cast at first second
  push_cast at bare
  exact ⟨by linarith only [real,first,bare],by linarith only [real,second,fee,x]⟩

theorem search_sound {T F : Bounds} {t φ P V L : ℝ} (H : StripAt q t φ P V L) (dp : 0<L)
    (st : Contains T t) (sf : Contains F φ) (k : ℕ) (checked : search T F k=true) : Paid t φ P V L := by
  induction k generalizing T F with
  | zero=>exact stop_sound H dp st sf checked
  | succ k ih=>
    rw [search,Bool.or_eq_true_iff] at checked
    rcases checked with paid|pair
    · exact stop_sound H dp st sf paid
    · split at pair
      · obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp pair
        exact (midpoint_cases st).elim (fun b=>ih b sf l) (fun b=>ih b sf r)
      · obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp pair
        exact (midpoint_cases sf).elim (fun b=>ih st b l) (fun b=>ih st b r)

end
end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Sharp
