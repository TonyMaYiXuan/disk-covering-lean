module

public import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Capped.Decomposition
meta import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Capped.Decomposition

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Capped.SixteenProfile.Net
open DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net (axis baseTurn coeff coeff_total dev drift offset slotDiff)
open Geometry.Basic (dot)
open Geometry.UnitDiskVoronoi
open scoped BigOperators

def column (i : I) (e : Edge) : Fin 46 :=
  ⟨2*(slotDiff i e.1).val+(slotDiff i e.2).val,by have a:=(slotDiff i e.1).isLt; have b:=(slotDiff i e.2).isLt;omega⟩
def tilt (d : Fin 46) (b : Bool) : ℚ := (3/400)*((d.val:ℚ)/3-15/2)-offset b
def costs : Fin 46→ℤ := (fun _vidx : Fin 46 => (#[39258, 54949, 70625, 86285, 101923, 117536, 133120, 148671, 164185, 179659, 195089, 210470, 225800, 241074, 256288, 271439, 286523, 301536, 316475, 331336, 346116, 360809, 375414, 389926, 404342, 418658, 432871, 446977, 460973, 474855, 488620, 502264, 515784, 529178, 542440, 555569, 568560, 581412, 594120, 606681, 619092, 631351, 643454, 655399, 667181, 678799]).getD _vidx.val 0)
def floor (d : Fin 46) (b : Bool) : ℤ := if b then costs d else costs (Fin.rev d)
def bill (i : I) (e : Edge) (b : Bool) := floor (column i e) b

private theorem checked : ∀ d : Fin 46,Exact.Interval.RationalTrig.checkCosTurn |tilt d true| ((costs d:ℚ)/1000000) 2=true := by native_decide

private theorem orient (d : Fin 46) (b : Bool) : Exact.Interval.RationalTrig.checkCosTurn |tilt d b| ((floor d b:ℚ)/1000000) 2=true := by
  cases b
  · have mirror : ∀ i : Fin 46,tilt i false= -(tilt (Fin.rev i) true):=by decide +kernel
    simpa only [floor,Bool.false_eq_true,ite_false,mirror d,abs_neg] using checked (Fin.rev d)
  · exact checked d

noncomputable def theta (i : I) (b : Bool) (j : I) : ℝ := 2*Real.pi*((drift i j:ℝ)-(offset b:ℝ))

private theorem pair_angle (i : I) (e : Edge) (b : Bool) :
    atPair (theta i b) e=2*Real.pi*(tilt (column i e) b:ℝ) := by
  have id : ((2*drift i e.1+drift i e.2)/3-offset b)=tilt (column i e) b:=by
    unfold tilt column drift slotDiff
    push_cast
    ring
  have eq : (2*(drift i e.1:ℝ)+(drift i e.2:ℝ))/3-(offset b:ℝ)=(tilt (column i e) b:ℝ):=by exact_mod_cast id
  unfold atPair theta
  rw [←eq]; ring

private theorem cos_lower (i : I) (e : Edge) (b : Bool) :
    (bill i e b:ℝ)≤1000000*Real.cos (atPair (theta i b) e) := by
  let q:=tilt (column i e) b
  have h:=(Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ (orient (column i e) b)).1
  change (((bill i e b:ℚ)/1000000:ℚ):ℝ)≤Real.cos (2*Real.pi*((|q|:ℚ):ℝ)) at h
  push_cast at h
  rw [←abs_of_pos (show 0<2*Real.pi by positivity),←abs_mul,Real.cos_abs] at h
  rw [pair_angle]; linarith only [h]

theorem angular {p : I→ℝ} (D : Distribution (coeff p)) (i : I) (b : Bool) :
    (∑ e,D.weight e*(bill i e b:ℝ))≤1000000*dot (boundaryPoint (baseTurn i+dev p i)) (axis i b) := by
  have domain (e : Edge) : atPair (theta i b) e∈Set.Icc (-(Real.pi/2)) (Real.pi/2):=by
    rw [pair_angle]
    have grid : ∀ d : Fin 46,∀ side : Bool,-(1/4:ℚ)≤tilt d side ∧ tilt d side≤1/4:=by decide +kernel
    obtain ⟨a,c⟩:=grid (column i e) b
    have lo : ((-(1/4 : ℚ) : ℚ) : ℝ) ≤ (tilt (column i e) b : ℝ) :=
      Rat.cast_le.mpr a
    have hi : (tilt (column i e) b : ℝ) ≤ ((1/4 : ℚ) : ℝ) :=
      Rat.cast_le.mpr c
    norm_num at lo hi
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left lo Real.pi_pos.le],
      by linarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le]⟩
  have J:=strictConcaveOn_cos_Icc.concaveOn.le_map_sum (t:=Finset.univ)
    (fun e _=>D.positive e) D.mass (fun e _=>domain e)
  simp only [smul_eq_mul] at J
  rw [D.moment] at J
  have mean : (∑ j,coeff p j*theta i b j)=2*Real.pi*(dev p i-(offset b:ℝ)):=by
    simp_rw [theta,show ∀ w u v : ℝ,w*(2*Real.pi*(u-v))=2*Real.pi*(w*u-w*v) by intros; ring]
    rw [←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.sum_mul,coeff_total]
    simp [dev]
  rw [mean] at J
  rw [axis,boundaryPoint_dot,show baseTurn i+dev p i-(baseTurn i+(offset b:ℝ))=dev p i-(offset b:ℝ) by ring]
  calc
    _ ≤ ∑ e,D.weight e*(1000000*Real.cos (atPair (theta i b) e)):=
      Finset.sum_le_sum (fun e _=>mul_le_mul_of_nonneg_left (cos_lower i e b) (D.positive e))
    _ = 1000000*(∑ e,D.weight e*Real.cos (atPair (theta i b) e)):=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro e _;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left J (by norm_num)

end DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Capped.SixteenProfile.Net
