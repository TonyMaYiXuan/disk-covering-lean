module

public import DiskCovering.N25.Lower.Residual.CentralSevenCapacity
public import DiskCovering.Energy.SupportCapacity.SupportCapacityPointCertificate
public import DiskCovering.Energy.Analytic.RadialEndpointCapacity
public import DiskCovering.Exact.Root.RationalCover

@[expose] public section

/-! A short shell endpoint and the free endpoint of the same actual edge share
the same original face witness. Every real owner arc lies in the checked closed
interval chain. The radius of the witness is bounded before capping either angle. -/

namespace DiskCovering.N25.Lower.Classification.B14Clipped
open Geometry.Basic (length)

open DiskCovering.N25.Lower.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity.ScalarPointCertificate
abbrev R : ℚ := DiskCovering.N25.Lower.Classification.AngularCaps.upper
abbrev short : ℚ := 515289/1000000
abbrev d : ℚ := short/R
abbrev q : ℚ := 56491/50000
abbrev p : ℚ := 2003/10000

structure Row where
  interval : Exact.Root.RationalCover.Interval
  sinLo : ℚ
  cosLo : ℚ
  u : ℚ
  free : ℚ
  clipped : ℚ

def ratio (s : Row) : ℚ := (s.u^2+d^2-1)/(2*d*s.u)

def clipCheck (s : Row) : Bool :=
  if s.u^2≤d^2+1 then decide (s.free≤s.clipped)
  else Exact.Interval.RationalTrig.checkCosTurn (s.clipped/2) (-2) (ratio s)

def check (s : Row) : Bool :=
  decide (0≤s.interval.lower ∧ 1<s.u ∧ 0≤s.free ∧ s.free≤1/2 ∧
    0≤s.clipped ∧ s.clipped≤1 ∧ R*(s.u+1)≤s.cosLo ∧
    R^2-(max 0 s.sinLo)^2≤(s.cosLo-R*(s.u+1))^2 ∧
    (s.free+s.clipped)/2+q*s.interval.upper≤p) &&
  Exact.Interval.RationalTrig.checkSinTurn (s.interval.lower/2) s.sinLo 2 &&
  Exact.Interval.RationalTrig.checkCosTurn (s.interval.lower/2) s.cosLo 2 &&
  Exact.Interval.RationalTrig.checkSinTurn (s.free/2) (1/s.u) 2 && clipCheck s

def checkCover (rows : List Row) : Bool :=
  Exact.Root.RationalCover.chainCheck Row.interval 0 Residual.CapacityWheel.arcCap rows && rows.all check

noncomputable section
private theorem ratio_cast (s : Row) :
    ((ratio s : ℚ):ℝ) = DiskCovering.Energy.Analytic.TriangleCapacity.cosine (s.u:ℝ) (d:ℝ) := by
  simp only [ratio,DiskCovering.Energy.Analytic.TriangleCapacity.cosine,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,
    Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat]

private theorem large_profile {u z : ℝ} (hu : 1<u) :
    DiskCovering.Energy.Analytic.RadialEndpointCapacity.profile u (max u z) = DiskCovering.Energy.Analytic.TriangleCapacity.cap u := by
  have hl := le_max_left u z
  have hsq := mul_self_le_mul_self (by linarith : 0≤u) hl
  rw [DiskCovering.Energy.Analytic.RadialEndpointCapacity.profile,ite_eq_left (by nlinarith only [hsq] : u^2 ≤ (max u z)^2+1)]

private theorem pair_bound {r u D A B : ℝ} {w x y : Point}
    (hr : 0<r) (hu : 1<u) (hD : 0<D) (hw : r*u≤length w)
    (hx : sqDist x w≤r^2) (hy : sqDist y w≤r^2)
    (hs : length x≤r*D ∨ length y≤r*D)
    (hA : DiskCovering.Energy.Analytic.TriangleCapacity.cap u≤A) (hB : DiskCovering.Energy.Analytic.RadialEndpointCapacity.profile u D≤B) :
    Geometry.Basic.SignedAngle.turn x y ≤ (A+B)/2 := by
  have wr : r < length w := by nlinarith
  have xx := Geometry.Rod.AngularWitness.endpoint_length_pos hr.le wr hx
  have yy := Geometry.Rod.AngularWitness.endpoint_length_pos hr.le wr hy
  rw [Geometry.Basic.SignedAngle.turn,DiskCovering.Energy.SupportCapacity.AngleIncrement.signed_value_eq_increment xx yy]
  have lim (z : Point) : length z ≤ r*max u (length z/r) := by
    have he := (div_le_iff₀ hr).mp (le_max_right u (length z/r))
    linarith only [he]
  have pos (z : Point) : 0<max u (length z/r) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  rcases hs with hx' | hy'
  · have hh := DiskCovering.Energy.Analytic.RadialEndpointCapacity.pair hr hu hD (pos y) hw hx' (lim y) hx hy
    rw [large_profile hu] at hh
    linarith only [hh,hA,hB]
  · have hh := DiskCovering.Energy.Analytic.RadialEndpointCapacity.pair hr hu (pos x) hD hw (lim x) hy' hx hy
    rw [large_profile hu] at hh
    linarith only [hh,hA,hB]

theorem row_sound (s : Row) (hs : check s=true) {a : ℝ} (hdomain : a∈physicalDomain Residual.Capacity.upper)
    (ha : s.interval.Contains a) {w x y : Point}
    (hw : outerRadius Residual.Capacity.upper a-Residual.Capacity.upper≤length w)
    (hx : sqDist x w≤Residual.Capacity.upper^2) (hy : sqDist y w≤Residual.Capacity.upper^2)
    (hshort : length x≤(short:ℝ) ∨ length y≤(short:ℝ)) :
    Geometry.Basic.SignedAngle.turn x y+(q:ℝ)*a ≤ (p:ℝ) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hs
  obtain ⟨hlo,hu,hf0,hf1,hc0,hc1,hcosLo,hsq,hprice,hsin,hcos,hfree,hclip⟩ := hs
  have hr : 0<Residual.Capacity.upper := Residual.Capacity.upper_pos
  have hD : (0:ℝ)<d := by norm_num [d,short,R,DiskCovering.N25.Lower.Classification.AngularCaps.upper]
  have huR : (1:ℝ)<s.u := by exact_mod_cast hu
  have hf0R : (0:ℝ)≤s.free := by exact_mod_cast hf0
  have hf1R : (s.free:ℝ)≤1/2 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hf1
  have hc0R : (0:ℝ)≤s.clipped := by exact_mod_cast hc0
  have hc1R : (s.clipped:ℝ)≤1 := by exact_mod_cast hc1
  have hdlo : (s.interval.lower:ℝ)∈physicalDomain Residual.Capacity.upper :=
    ⟨by exact_mod_cast hlo,ha.1.trans hdomain.2⟩
  have hsin' := (sin_pi_contains s.interval.lower ⟨s.sinLo,2⟩ hsin).1
  have hcos' := (cos_pi_contains s.interval.lower ⟨s.cosLo,2⟩ hcos).1
  have hsin0 := (trig_bounds hr Residual.Capacity.upper_sq hdlo).1
  have hsL : (↑(max 0 s.sinLo):ℝ)≤Real.sin (Real.pi*(s.interval.lower:ℝ)) := by
    simpa using max_le hsin0 hsin'
  have hm0 : (0:ℝ) ≤ (↑(max 0 s.sinLo):ℝ) := by exact_mod_cast (le_max_left (0:ℚ) s.sinLo)
  have hsq' : Residual.Capacity.upper^2-(↑(max 0 s.sinLo):ℝ)^2≤
      ((s.cosLo:ℝ)-Residual.Capacity.upper*((s.u:ℝ)+1))^2 := by
    simpa only [Residual.Capacity.upper, Rat.cast_sub, Rat.cast_pow, Rat.cast_mul, Rat.cast_add,
      Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hsq
  have hcosLo' : Residual.Capacity.upper*((s.u:ℝ)+1)≤(s.cosLo:ℝ) := by
    simpa only [Residual.Capacity.upper, Rat.cast_mul, Rat.cast_add, Rat.cast_one]
      using (Rat.cast_le (K := ℝ)).mpr hcosLo
  have hroot := root_bounds hr Residual.Capacity.upper_sq hdlo
  have hrootle : radialRoot Residual.Capacity.upper (s.interval.lower:ℝ)≤
      (s.cosLo:ℝ)-Residual.Capacity.upper*((s.u:ℝ)+1) := by
    have hs2 := mul_self_le_mul_self hm0 hsL
    apply nonneg_le_of_sq_le hroot.1 (sub_nonneg.mpr hcosLo')
    nlinarith only [hs2,hsq',hroot.2.2]
  have low : (s.u:ℝ)+1≤radialT Residual.Capacity.upper (s.interval.lower:ℝ) := by
    apply (le_div_iff₀ hr).mpr
    change _≤Real.cos (Real.pi*(s.interval.lower:ℝ))-radialRoot Residual.Capacity.upper (s.interval.lower:ℝ)
    linarith only [hrootle,hcos']
  have mono := (radialT_monotoneOn hr Residual.Capacity.upper_sq) hdlo hdomain ha.1
  have hw' : Residual.Capacity.upper*(s.u:ℝ)≤length w := by
    have hb : (s.u:ℝ)+1 ≤ outerRadius Residual.Capacity.upper a/Residual.Capacity.upper := low.trans mono
    have hh := (le_div_iff₀ hr).mp hb
    linarith only [hh,hw]
  have hA : DiskCovering.Energy.Analytic.TriangleCapacity.cap (s.u:ℝ)≤s.free := by
    have hh := (sin_pi_contains s.free ⟨1/s.u,2⟩ hfree).1
    have hf : 1/(s.u:ℝ)≤Real.sin (Real.pi*(s.free:ℝ)) := by simpa using hh
    apply arc_cap_of_sin _ hf0R hf1R hf
    constructor
    · have hz : (0:ℝ)≤1/(s.u:ℝ) := by positivity
      linarith
    · exact (div_le_one (by linarith)).mpr huR.le
  have hB : DiskCovering.Energy.Analytic.RadialEndpointCapacity.profile (s.u:ℝ) (d:ℝ)≤(s.clipped:ℝ) := by
    by_cases hb : s.u^2≤d^2+1
    · have hb' : (s.u:ℝ)^2≤(d:ℝ)^2+1 := by exact_mod_cast hb
      rw [DiskCovering.Energy.Analytic.RadialEndpointCapacity.profile,ite_eq_left hb']
      rw [clipCheck,ite_eq_left hb,decide_eq_true_eq] at hclip
      exact hA.trans (by exact_mod_cast hclip)
    · have hb' : ¬(s.u:ℝ)^2≤(d:ℝ)^2+1 := by exact_mod_cast hb
      rw [DiskCovering.Energy.Analytic.RadialEndpointCapacity.profile,ite_eq_right hb']
      rw [clipCheck,ite_eq_right hb] at hclip
      have hc := (cos_pi_contains s.clipped ⟨-2,ratio s⟩ hclip).2
      change Real.cos (Real.pi*(s.clipped:ℝ))≤(ratio s:ℝ) at hc
      rw [ratio_cast] at hc
      have hh := Real.antitone_arccos hc
      rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le hc0R)
        (by nlinarith only [mul_le_mul_of_nonneg_left hc1R Real.pi_pos.le] :
          Real.pi*(s.clipped:ℝ)≤Real.pi)] at hh
      apply (div_le_iff₀ Real.pi_pos).mpr
      linarith only [hh]
  have he : Residual.Capacity.upper*(d:ℝ)=(short:ℝ) := by norm_num [d,short,Residual.Capacity.upper,R,DiskCovering.N25.Lower.Classification.AngularCaps.upper]
  have hs' : length x≤Residual.Capacity.upper*(d:ℝ) ∨ length y≤Residual.Capacity.upper*(d:ℝ) := by rwa [he]
  have hpair := pair_bound hr huR hD hw' hx hy hs' hA hB
  have hp : ((s.free:ℝ)+(s.clipped:ℝ))/2+(q:ℝ)*(s.interval.upper:ℝ)≤(p:ℝ) := by exact_mod_cast hprice
  have hax := mul_le_mul_of_nonneg_left ha.2 (show (0:ℝ)≤(q:ℝ) by norm_num [q])
  exact (add_le_add hpair hax).trans hp

theorem sound {rows : List Row} (h : checkCover rows=true) {a : ℝ}
    (ha : a∈physicalDomain Residual.Capacity.upper) {w x y : Point}
    (hw : outerRadius Residual.Capacity.upper a-Residual.Capacity.upper≤length w)
    (hx : sqDist x w≤Residual.Capacity.upper^2) (hy : sqDist y w≤Residual.Capacity.upper^2)
    (hs : length x≤(short:ℝ) ∨ length y≤(short:ℝ)) :
    Geometry.Basic.SignedAngle.turn x y+(q:ℝ)*a≤(p:ℝ) := by
  have hc := Bool.and_eq_true_iff.mp h
  obtain ⟨s,hm,hcell⟩ := Exact.Root.RationalCover.chain_sound Row.interval rows 0 Residual.CapacityWheel.arcCap hc.1
    ⟨by simpa using ha.1,ha.2.trans Residual.CentralSevenCapacity.maxArc_le⟩
  exact row_sound s (List.all_eq_true.mp hc.2 s hm) ha hcell hw hx hy hs

end
end DiskCovering.N25.Lower.Classification.B14Clipped
