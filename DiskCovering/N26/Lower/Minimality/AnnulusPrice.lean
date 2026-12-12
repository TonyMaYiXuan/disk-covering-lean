module

public import DiskCovering.N26.Lower.Minimality.OriginalAreaLedger
meta import DiskCovering.N26.Lower.Minimality.OriginalAreaLedger

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.AnnulusPrice
open DiskCovering.N26.Lower.Exact (workingUpper_lt_half workingUpper_pos workingUpper)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea DiskCovering.Geometry.Basic.VectorAngle DiskCovering.N26.Lower.Minimality.EndpointPrices DiskCovering.N26.Lower.Minimality.EarRows
open scoped Classical BigOperators
noncomputable section

abbrev price : ℚ := 49/5
abbrev tangent : ℚ := 1148/10000
abbrev intercept : ℚ := 9893/10000
abbrev ordinaryFloor : ℚ := -2578/1000

def slopeCell (tangent intercept l h : ℚ) := decide (|mid l h|≤7 ∧
  sinHi l h*(1+cosHi l h)-4*tangent*(max 0 (sinLo l h))^2 ≤ intercept)

theorem slopeCell_sound {tangent intercept l h : ℚ} (ht : 0≤tangent) (checked : slopeCell tangent intercept l h=true) {x : ℝ}
    (inner : (l:ℝ)≤x ∧ x≤(h:ℝ)) (domain : x∈Set.Icc (0:ℝ) Real.pi) :
    height x-4*(tangent:ℝ)*(Real.sin x)^2≤(intercept:ℝ) := by
  obtain ⟨midBound,safe⟩ := of_decide_eq_true checked
  obtain ⟨s,c⟩ := cell_contains midBound inner
  have pos := Real.sin_nonneg_of_nonneg_of_le_pi domain.1 domain.2
  have sq := mul_self_le_mul_self (le_max_left 0 (sinLo l h:ℝ)) (max_le pos s.1)
  have upper := mul_le_mul s.2 (add_le_add (le_refl (1:ℝ)) c.2)
    (by linarith [Real.neg_one_le_cos x] : 0≤1+Real.cos x) (pos.trans s.2)
  have bound : (sinHi l h:ℝ)*(1+(cosHi l h:ℝ))-4*(tangent:ℝ)*(max 0 (sinLo l h:ℝ))^2≤(intercept:ℝ) := by
    exact_mod_cast safe
  have mult := mul_le_mul_of_nonneg_left sq (show (0:ℝ)≤(tangent:ℝ) by exact_mod_cast ht)
  dsimp [height]
  nlinarith only [bound,mult,upper]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checks :
    tree (phiCell price (661/5000) 0 (-52845/100000)) 17 0 (3/2)=true ∧
    tree (sumCell (661/5000) 0 (2*tangent) (5314/10000)) 17 0 3=true ∧
    tree (slopeCell tangent intercept) 17 0 (22/7)=true := by native_decide

theorem slope_apex {tangent intercept : ℚ} (ht : 0≤tangent) (hi : 0 ≤ intercept)
    (checked : tree (slopeCell tangent intercept) 17 0 (22/7)=true) {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (h : NormalizedCover c ρ)
    (hρ : ρ≤workingUpper) {a : Fin n} (f : IncidentFace c a) :
    area f.val/workingUpper^2 ≤ (intercept:ℝ)+(tangent:ℝ)*(oppositeLength f)^2/workingUpper^2 := by
  let x := faceAngle f
  let radius := faceRadius f
  have angle := angle_pos_lt_pi_of_cross_ne (face_cross_ne h f)
  have dom : x∈Set.Icc (0:ℝ) Real.pi := ⟨angle.1.le,angle.2.le⟩
  have v := tree_sound (P:=fun s => s∈Set.Icc (0:ℝ) Real.pi →
      height s-4*(tangent:ℝ)*(Real.sin s)^2≤(intercept:ℝ))
    (fun _ _ checked s inner domain => slopeCell_sound ht checked inner domain) checked
    (x:=x) (by push_cast; exact ⟨dom.1,dom.2.trans (by linarith [Real.pi_lt_d20])⟩) dom
  have h0 := triangle_own_radius h f
  have r := radius_bound h f
  have sq := mul_self_le_mul_self r.1 (r.2.trans hρ)
  have geom := mul_le_mul_of_nonneg_left v (sq_nonneg radius)
  have cost : area f.val≤(intercept:ℝ)*workingUpper^2+(tangent:ℝ)*(oppositeLength f)^2 := by
    rw [opposite_sine h f]
    change area f.val≤radius^2*height x at h0
    change _≤(intercept:ℝ)*workingUpper^2+(tangent:ℝ)*(2*radius*Real.sin x)^2
    change radius*radius≤workingUpper*workingUpper at sq
    have offset := mul_le_mul_of_nonneg_left sq (show (0:ℝ)≤(intercept:ℝ) by exact_mod_cast hi)
    nlinarith only [h0,geom,offset]
  calc
    _ ≤ ((intercept:ℝ)*workingUpper^2+(tangent:ℝ)*(oppositeLength f)^2)/workingUpper^2 :=
          div_le_div_of_nonneg_right cost (sq_nonneg _)
    _ = _ := by field_simp [workingUpper_pos.ne']

theorem apex {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (h : NormalizedCover c ρ)
    (hρ : ρ≤workingUpper) {a : Fin n} (f : IncidentFace c a) :
    area f.val/workingUpper^2 ≤ (intercept:ℝ)+(tangent:ℝ)*(oppositeLength f)^2/workingUpper^2 :=
  slope_apex (by norm_num [tangent]) (by norm_num [intercept]) checks.2.2 h hρ f

private theorem regular {y z : ℝ} (hy : y∈Set.Icc (0:ℝ) (3/2)) (hz : z∈Set.Icc (0:ℝ) (3/2)) :
    ((ordinaryFloor+intercept:ℚ):ℝ)≤phiAt price y+phiAt price z-Real.sin (y+z)/2-
      2*(tangent:ℝ)*(1-Real.cos (y+z)) := by
  have cast (x : ℝ) (hx : x∈Set.Icc (0:ℝ) (3/2)) :
      x∈Set.Icc (0:ℝ) (((3/2 : ℚ)):ℝ) := by
    push_cast
    exact hx
  have pair := combined_on_domain (by norm_num : 2*(3/2:ℚ)≤3) checks.1 checks.2.1
    (cast y hy) (cast z hz)
  norm_num [tangent,intercept,ordinaryFloor] at pair ⊢
  linarith

/-- The true face sharing this original outer edge pays its own area.
Both the original face and the two radial footprint parameters refer to
the same two endpoints and the same working radius. -/
theorem ordinary {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (C : BoundaryCycle c) (h : NormalizedCover c ρ)
    (hρ : ρ≤workingUpper) (i : Fin C.count) (f : VoronoiFace c) (a : Fin n) (af : a∈f.val)
    (different : a≠C.owner i) (different' : a≠C.owner (C.next i))
    (shape : f.val={a,C.owner i,C.owner (C.next i)}) :
    (ordinaryFloor:ℝ)+(price:ℝ)*θ C i ≤ W C i-area f/workingUpper^2 := by
  have edge := DiskCovering.N26.Lower.Minimality.RawRows.edge_price C h hρ i (price:=price) (L:=ordinaryFloor+intercept) (b:=(tangent:ℝ))
    (by norm_num [tangent]) (by norm_num [ordinaryFloor,intercept,tangent]) regular
  let inc : IncidentFace c a := ⟨f,af⟩
  have side := apex h hρ inc
  rw [opposite_sq_of_labels inc different.symm different'.symm
    (C.neighbor_labels_ne (by have := C.seven_le_count h (hρ.trans_lt workingUpper_lt_half); omega) i) shape] at side
  change area f/workingUpper^2≤_ at side
  push_cast at edge
  linarith only [edge,side]

end
end DiskCovering.N26.Lower.Minimality.AnnulusPrice
