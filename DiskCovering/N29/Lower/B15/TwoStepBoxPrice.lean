module

public import DiskCovering.N29.Lower.B15.TwoStepBoxGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
open Exact.Interval Geometry.Circle.HarmonicCapTree B16.Ear.Classification.SixteenSingleEar.Ten.Quiet
noncomputable section

theorem roof_bound {F : Bounds} {φ L : ℝ} (t : ℚ) (tn : 0≤t) (p0 : 0≤φ) (p1 : φ≤Real.pi/2)
    (sf : Contains F φ) (waveS : Contains (unitWave false F) (Real.sin φ)) (waveC : Contains (unitWave true F) (Real.cos φ))
    (chord : L=2*Real.sin φ) : apexCap L (t:ℝ)≤(roof t F:ℝ) := by
  have inv : Real.arcsin (L/2)=φ:=by rw [chord,show 2*Real.sin φ/2=Real.sin φ by ring,
    Real.arcsin_sin (by linarith only [p0,Real.pi_pos]) p1]
  have sn:=Real.sin_nonneg_of_nonneg_of_le_pi p0 (by linarith only [p1,Real.pi_pos])
  have cn:=Real.cos_nonneg_of_mem_Icc (show φ∈Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith only [p0,Real.pi_pos],p1⟩)
  have p : 0≤(t:ℝ):=by exact_mod_cast tn
  have upper:=mul_le_mul waveS.2 (add_le_add_left waveC.2 1) (by linarith only [cn]) (sn.trans waveS.2)
  have lower:=mul_le_mul waveS.2 (sub_le_sub_left waveC.1 1) (sub_nonneg.mpr (Real.cos_le_one φ)) (sn.trans waveS.2)
  have b:=mul_le_mul_of_nonneg_left sf.2 p
  have a:=mul_le_mul_of_nonneg_left (sub_le_sub Real.pi_lt_d6.le sf.1) p
  unfold apexCap roof;rw [inv,chord];push_cast
  exact max_le_max (by linarith only [upper,b]) (by linarith only [lower,a])

theorem marked_bound {T F : Bounds} {t φ P V L : ℝ} (H : StripAt q t φ P V L) (sf : Contains F φ) (E : Encloses T F t φ)
    (dp : 0<L) : markedRoof L≤(marked F:ℝ) := by
  have a:=roof_bound (77/100) (by norm_num) H.phase.1 H.phase.2 sf E.sf E.cf H.chord
  have b:=roof_bound (77/100-7/40) (by norm_num) H.phase.1 H.phase.2 sf E.sf E.cf H.chord
  have sl : 0≤(unitWave false F).lo:=le_max_left _ _
  have ln : (0:ℝ)≤(unitWave false F).lo:=by exact_mod_cast sl
  have floor : ((4*((unitWave false F).lo)^2:ℚ):ℝ)≤L^2:=by
    push_cast;rw [H.chord];nlinarith only [pow_le_pow_left₀ ln E.sf.1 2]
  have rest:=B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid.loss_sound (h:=7/20) dp floor
  unfold markedRoof marked
  push_cast at a b rest ⊢
  exact min_le_min (by linarith only [a,Real.pi_lt_d6]) (by linarith only [b,Real.pi_lt_d6,rest])

def Paid (t _φ P V L : ℝ) : Prop :=
  -(38967/10000)<P*Real.sin t/2-(99/8)*t-apexCap L (77/100) ∧
  -(3843/1000)<P*Real.sin t/2-(99/8)*t+(7/20)*max 0 ((Real.pi-t)/2-DiskCovering.N29.Lower.Classification.TriangleRadialAngles.imbalance P V t)-markedRoof L

theorem stop_sound {T F : Bounds} {t φ P V L : ℝ} (H : StripAt q t φ P V L) (dp : 0<L)
    (st : Contains T t) (sf : Contains F φ) (ok : stop T F=true) : Paid t φ P V L := by
  obtain ⟨ta,fa,ba,how⟩:=of_decide_eq_true ok
  have E:=enclosures H st sf ta fa ba
  rcases how with out|⟨pre,cert,ordinary,adjusted⟩
  · have hi : (upperVariance T F:ℝ)<0:=by exact_mod_cast out
    exact ((H.variance.trans (variance_bound H E)).not_gt hi).elim
  have x:=xi_bound H E st pre cert
  have bare:=roof_bound (77/100) (by norm_num) H.phase.1 H.phase.2 sf E.sf E.cf H.chord
  have fee:=marked_bound H sf E dp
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
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
