module

public import DiskCovering.N26.Lower.B16.Ring.AttachmentCircles
meta import DiskCovering.N26.Lower.B16.Ring.AttachmentCircles

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.AttachmentDomain
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N26.Lower.Residual.Sources DiskCovering.N26.Lower.Residual.Star DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi
open Classification.ActualCentral
open scoped BigOperators

structure Prices where
  outer : Nat
  star : Nat
  mix : Nat
  linear : ℚ
  quadratic : ℚ
  circles : List (Nat × Nat)

def readCircle : Tree → Option (Nat × Nat)
  | .array [.integer (.ofNat r),.integer (.ofNat w)] => some (r,w)
  | _ => none

def prices (row : Tree) : Option Prices := do
  match fields row with
  | [_,_,.integer (.ofNat p),.integer (.ofNat m),.integer (.ofNat mix),_,_,_,.integer b,.integer (.ofNat db),
      .integer c,.integer (.ofNat dc),.array ms] =>
    guard (0<db ∧ 0<dc)
    return ⟨p,m,mix,(b:ℚ)/db,(c:ℚ)/dc,← ms.mapM readCircle⟩
  | _ => none

private def unitU : ℚ := 234700091/1000000000
private def edge : ℚ := 5-1/unitU

private def rowOK (row : Tree) : Bool :=
  match bounds row,prices row with
  | some (_,h),some p =>
    let xh := edge*h/8192
    decide (0<p.quadratic ∧ 0≤1-p.quadratic*xh^2-p.linear^2/(8*p.quadratic)) &&
      p.circles.all (fun q => decide (40<q.1 ∧ unitU*q.1/40≤1))
  | _,_ => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_prices : rows.all rowOK=true := by native_decide

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)

def circleSum (r : ℝ) : ℝ :=
  let f := fun i => testAperture r (length (scaledSite D.center i))
  (∑ i∈originalBlock A.root,f i)+(∑ i∈unitBoundaryCells D.center,f i)+
    (if 1/workingUpper-2<r then Real.arcsin (1/r) else 0)

def weighted (p : Prices) : Prop :=
  Real.pi*((p.outer:ℝ)+(p.star:ℝ)+(p.circles.map (fun q => (q.2:ℝ))).sum)≤
    (p.outer:ℝ)*(∑ i∈unitBoundaryCells D.center,testAperture (1/workingUpper) (length (scaledSite D.center i)))+
    (p.star:ℝ)*(∑ j : Fin A.rim.size,shellMass D A p.linear p.quadratic j)+
    (p.circles.map (fun q => (q.2:ℝ)*circleSum D A ((q.1:ℝ)/40))).sum

private theorem add_circles {u : Fin D.m} (extra : interiorSites D.center\originalBlock A.root={u})
    (cap : R≤workingUpper) (cs : List (Nat × Nat))
    (admissible : ∀q∈cs, 40<q.1 ∧ unitU*q.1/40≤1) :
    Real.pi*(cs.map (fun q => (q.2:ℝ))).sum ≤
      (cs.map (fun q => (q.2:ℝ)*circleSum D A ((q.1:ℝ)/40))).sum := by
  induction cs with
  | nil => simp
  | cons q rest ih =>
    have h := admissible q List.mem_cons_self
    have h1 : (40:ℝ)<q.1 := by exact_mod_cast h.1
    have hx : unitU*(q.1:ℚ)/40≤1 := h.2
    have hu : (unitU:ℝ)=workingUpper := by norm_num [unitU,workingUpper]
    have sc : workingUpper*(q.1/40:ℝ)≤1 := by
      have hReal := (Rat.cast_le (K:=ℝ)).mpr hx
      simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one,hu,
        mul_div_assoc] using hReal
    have unit := attached_circle D A extra cap (r:=(q.1:ℝ)/40) (by linarith only [h1]) sc
    change Real.pi≤circleSum D A ((q.1:ℝ)/40) at unit
    have left := mul_le_mul_of_nonneg_left unit (Nat.cast_nonneg q.2 : (0:ℝ)≤q.2)
    have tail := ih (fun j hj => admissible j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,List.sum_cons,mul_add]
    linarith only [left,tail,mul_comm Real.pi (q.2:ℝ)]

/-- The angular integral and all 214 sampled-circle terms of the source rows
are evaluated at the same actual cover. The eccentricity selects the row. -/
theorem actual_weighted {u : Fin D.m} (extra : interiorSites D.center\originalBlock A.root={u})
    (cap : R≤workingUpper) (single : deepSites D.center={A.root.val}) :
    ∃ row∈rows, located row (length (D.center A.root.val)/workingUpper) ∧
      ∃ p,prices row=some p ∧ weighted D A p := by
  obtain ⟨row,mem,loc⟩ := actual_slice D cap single
  refine ⟨row,mem,loc,?_⟩
  obtain ⟨a,b,ab,_,hi⟩ := loc
  have ok := List.all_eq_true.mp all_prices row mem
  cases read : prices row with
  | none => simp [rowOK,ab,read] at ok
  | some p =>
    refine ⟨p,rfl,?_⟩
    let h := edge*(b:ℚ)/8192
    have chk : (decide (0<p.quadratic ∧ 0≤1-p.quadratic*h^2-p.linear^2/(8*p.quadratic)) &&
        p.circles.all (fun q => decide (40<q.1 ∧ unitU*q.1/40≤1)))=true := by
      simpa only [rowOK,ab,read,h] using ok
    obtain ⟨sane,good⟩ := Bool.and_eq_true_iff.mp chk
    obtain ⟨positive,density⟩ := of_decide_eq_true sane
    have e : (edge:ℝ)=5-1/workingUpper := by norm_num [edge,unitU,workingUpper]
    have upper : length (scaledSite D.center A.root.val)≤(h:ℝ) := by
      rw [scaled_length]
      simpa [h,e] using hi.le
    have st := attached_star D A cap single (b:=(p.linear:ℝ)) (c:=(p.quadratic:ℝ)) (by exact_mod_cast positive)
      ((length_nonneg _).trans upper) upper (by exact_mod_cast density)
    have ow := owner_test_circle D cap
    have all := add_circles D A extra cap p.circles (fun q hq => of_decide_eq_true (List.all_eq_true.mp good q hq))
    have one := mul_le_mul_of_nonneg_left ow (Nat.cast_nonneg p.outer : (0:ℝ)≤p.outer)
    have two := mul_le_mul_of_nonneg_left st (Nat.cast_nonneg p.star : (0:ℝ)≤p.star)
    unfold weighted
    rw [mul_add,mul_add]
    linarith only [one,two,all,mul_comm Real.pi (p.outer:ℝ),mul_comm Real.pi (p.star:ℝ)]

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.AttachmentDomain
