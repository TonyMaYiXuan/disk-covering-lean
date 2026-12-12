module

public import DiskCovering.N28.Lower.B16.StarArea
public import DiskCovering.N28.Lower.B17.DeepDegree
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N28.Lower.B16.StarArea
meta import DiskCovering.N28.Lower.B17.DeepDegree
meta import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar

@[expose] public section

namespace DiskCovering.N28.Lower.B17.StarLoss
open Root (upperRadius)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiStarArea Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators

/-- Frozen price coefficients, in units of one ten-thousandth of the square radius. -/
def units : Nat → Nat
  | 4 => 11960
  | 5 => 2704
  | 7 => 2081
  | 8 => 7354
  | 9 => 14746
  | _ => 0

private def lower : ℚ := 129903810567/10^11
private def scalar (k : Nat) : Bool :=
  decide ((units k:ℚ)/10000 ≤ k*(lower-(Exact.Interval.RationalTrig.sinTurnBounds (1/k)).2*
    (1+(Exact.Interval.RationalTrig.cosTurnBounds (1/k)).2)))

private theorem seven_check : scalar 7=true := by native_decide
private theorem nine_check : scalar 9=true := by native_decide

noncomputable section

private theorem lower_le : (lower:ℝ)≤Geometry.UnitDiskVoronoi.VoronoiStarArea.A := by
  have lo : 173205080756/10^11≤Real.sqrt 3 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [lower,Geometry.UnitDiskVoronoi.VoronoiStarArea.A] at *
  linarith only [lo]

private theorem tangent {n k : ℕ} {c : Fin n → Point} {r : ℝ} (hn : NormalizedCover c r)
    {z : Fin n} (hz : z∉unitBoundaryCells c) (hk : k=7 ∨ k=9)
    (hd : (neighbors c z).card=k) :
    (units k:ℝ)/10000*r^2≤∑ f : IncidentFace c z,(Geometry.UnitDiskVoronoi.VoronoiStarArea.A*r^2-area f.val) := by
  let a := 2*Real.pi/k
  have ha : a∈Set.Icc (0:ℝ) (Real.pi/3) := by
    rcases hk with rfl|rfl <;> constructor <;> dsimp [a] <;> linarith only [Real.pi_pos]
  have cn : 0<(k:ℝ) := by rcases hk with rfl|rfl <;> norm_num
  have phase : 0≤(1/k:ℚ) ∧ (1/k:ℚ)≤1 := by rcases hk with rfl|rfl <;> norm_num
  have s := (Exact.Interval.RationalTrig.sinTurn_enclosed _ phase).2
  have c' := (Exact.Interval.RationalTrig.cosTurn_enclosed _ phase).2
  have ea : 2*Real.pi*((1/k:ℚ):ℝ)=a := by push_cast; dsimp [a]; ring
  rw [ea] at s c'
  have sine : 0≤Real.sin a := Real.sin_nonneg_of_mem_Icc ⟨ha.1,ha.2.trans (by linarith only [Real.pi_pos])⟩
  have prod := mul_le_mul s (add_le_add_left c' 1) (by linarith only [Real.neg_one_le_cos a]) (sine.trans s)
  have test : scalar k=true := by rcases hk with rfl|rfl; exact seven_check; exact nine_check
  have raw := of_decide_eq_true (p:=(units k:ℚ)/10000 ≤ k*(lower-(Exact.Interval.RationalTrig.sinTurnBounds (1/k)).2*
    (1+(Exact.Interval.RationalTrig.cosTurnBounds (1/k)).2))) test
  have bound : (units k:ℝ)/10000 ≤ (k:ℝ)*((lower:ℝ)-
      ((Exact.Interval.RationalTrig.sinTurnBounds (1/k)).2:ℝ)*(1+((Exact.Interval.RationalTrig.cosTurnBounds (1/k)).2:ℝ))) := by
    have h := (Rat.cast_le (K := ℝ)).2 raw
    push_cast at h
    exact h
  have cap : (units k:ℝ)/10000 ≤ (k:ℝ)*(Geometry.UnitDiskVoronoi.VoronoiStarArea.A-height a) := by
    unfold height
    have p : Real.sin a * (1 + Real.cos a) ≤
        ((Exact.Interval.RationalTrig.sinTurnBounds (1/k)).2:ℝ)*(1+((Exact.Interval.RationalTrig.cosTurnBounds (1/k)).2:ℝ)) := by
      simpa only [add_comm (1 : ℝ)] using prod
    exact bound.trans (mul_le_mul_of_nonneg_left (sub_le_sub lower_le p) cn.le)
  have total := sum_affine hn hz (slope a) (height a-slope a*a) (fun t ht => by
    linarith only [supporting ha ht])
  rw [hd] at total
  have turn : (k:ℝ)*a=2*Real.pi := by dsimp [a]; field_simp [cn.ne']
  have eq : (k:ℝ)*(Geometry.UnitDiskVoronoi.VoronoiStarArea.A-(height a-slope a*a))-slope a*(2*Real.pi)=
      k*(Geometry.UnitDiskVoronoi.VoronoiStarArea.A-height a) := by rw [←turn]; ring
  rw [eq] at total
  exact (mul_le_mul_of_nonneg_right cap (sq_nonneg r)).trans total

private theorem four {n : ℕ} {d : Fin n→Point} {r : ℝ} (hn : NormalizedCover d r)
    {z : Fin n} (hz : z∉unitBoundaryCells d) (hd : (neighbors d z).card=4) :
    (11960/10000:ℝ)*r^2≤∑ f : IncidentFace d z,(Geometry.UnitDiskVoronoi.VoronoiStarArea.A*r^2-area f.val) := by
  obtain ⟨v,lengths,polygon⟩ := Geometry.UnitDiskVoronoi.VoronoiFullStar.link_area hn hz hd
  have next (i : Fin 4) : finRotate 4 i=i+1 := finRotate_apply i
  have n1 : (1:Fin 4)+1=2 := rfl
  have n2 : (2:Fin 4)+1=3 := rfl
  have n3 : (3:Fin 4)+1=0 := rfl
  simp only [next,Fin.sum_univ_four,zero_add,n1,n2,n3] at polygon

  have e0 := lengths 0
  have e1 := lengths 1
  have e2 := lengths 2
  have e3 := lengths 3
  simp only [next,zero_add,n1,n2,n3] at e0 e1 e2 e3
  have quad (a b c e : Point) : 2*(cross a b+cross b c+cross c e+cross e a) ≤
      sqDist a b+sqDist b c+sqDist c e+sqDist e a := by
    unfold sqDist cross
    nlinarith only [sq_nonneg (a.1-c.1-(b.2-e.2)),sq_nonneg (a.2-c.2+(b.1-e.1)),
      sq_nonneg (a.1+c.1-b.1-e.1),sq_nonneg (a.2+c.2-b.2-e.2)]
  have hh : (∑ f : IncidentFace d z,area f.val)≤4*r^2 := by
    rw [polygon]
    linarith only [quad (d (v 0)) (d (v 1)) (d (v 2)) (d (v 3)),e0,e1,e2,e3]
  have cap : (11960/10000:ℝ)≤4*Geometry.UnitDiskVoronoi.VoronoiStarArea.A-4 := by
    have h := lower_le
    norm_num [lower] at h
    linarith only [h]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,incident_card_eq_neighbor_card hn hz,
    hd,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [hh,mul_le_mul_of_nonneg_right cap (sq_nonneg r)]

private theorem five {n : ℕ} {d : Fin n→Point} {r : ℝ} (hn : NormalizedCover d r)
    {z : Fin n} (hz : z∉unitBoundaryCells d) (hd : (neighbors d z).card=5) :
    (2704/10000:ℝ)*r^2≤∑ f : IncidentFace d z,(Geometry.UnitDiskVoronoi.VoronoiStarArea.A*r^2-area f.val) := by
  have h := sum_affine hn hz (-1/2) (187327/100000) (fun t ht => by
    unfold height
    linarith only [B16.StarArea.angular_bound ht])
  rw [hd] at h
  have scalar : (2704/10000:ℝ) ≤ 5*(Geometry.UnitDiskVoronoi.VoronoiStarArea.A-187327/100000)-(-1/2)*(2*Real.pi) := by
    have ha := lower_le
    norm_num [lower] at ha
    linarith only [ha,Real.pi_gt_d6]
  exact (mul_le_mul_of_nonneg_right scalar (sq_nonneg r)).trans (by simpa using h)

theorem physical {n : ℕ} {d : Fin n→Point} {r : ℝ} (hn : NormalizedCover d r)
    {z : Fin n} (hz : z∉unitBoundaryCells d) (lo : 4≤(neighbors d z).card) (hi : (neighbors d z).card≤9) :
    (units (neighbors d z).card:ℝ)/10000*r^2≤
      ∑ f : IncidentFace d z,(Geometry.UnitDiskVoronoi.VoronoiStarArea.A*r^2-area f.val) := by
  generalize he : (neighbors d z).card=k at lo hi ⊢
  interval_cases k
  · exact four hn hz he
  · exact five hn hz he
  · simp only [units,Nat.cast_zero,zero_div,zero_mul]
    apply Finset.sum_nonneg
    intro f _
    have h := Classification.FaceBudget.face_bound hn f.val
    dsimp only [Geometry.UnitDiskVoronoi.VoronoiStarArea.A,area]
    linarith only [h]
  · exact tangent hn hz (Or.inl rfl) he
  · exact eight_le_loss hn hz (by omega)
  · exact tangent hn hz (Or.inr rfl) he

/-- The same star loss can be applied to both central and owner polygon
multipliers. Its center need only be a deep vertex of this original patch. -/
theorem patch {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (F : Frame d σ C)
    (hb : C.count=17) (full : originalBlock F.root=interiorSites d)
    (hn : NormalizedCover d upperRadius) {z : Fin 28} (hz : z∈deepSites d)
    (lo : 4≤(neighbors d z).card) (hi : (neighbors d z).card≤9) :
    (units (neighbors d z).card:ℝ)/10000*upperRadius^2≤DiskCovering.N28.Lower.B17.AnnularDeficit.deficit F :=
  (physical hn (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1) lo hi).trans
    (DiskCovering.N28.Lower.B17.DeepDegree.star_inside F hb full hn hz)

end
end DiskCovering.N28.Lower.B17.StarLoss
