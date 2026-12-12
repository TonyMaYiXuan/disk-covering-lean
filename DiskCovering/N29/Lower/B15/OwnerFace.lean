module

public import DiskCovering.N29.Lower.B15.OwnerSides
public import DiskCovering.Geometry.Radial.BoundaryTurn

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenOwner
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm vsmul vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.Wheel.PolarChordDistance Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.Circle.CircleDiskCapacity Geometry.FiniteComplex.FiniteCircularCaps Geometry.CentralPatch.DiskRayCone Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

/-- Work with a real lift of this same unit point in the witness cone.
The integer used to cross the turn seam is returned by its actual cap. -/
private theorem relative_angle {w : Point} {s u : ℝ} (pos : 0<length w)
    (near : sqDist (boundaryPoint u) w≤s^2) :
    let γ := Real.arccos ((length w^2+1-s^2)/(2*length w))
    ∃ h : ℝ, |h|≤γ ∧ boundaryPoint u=polarPoint 1 (phase w+h) := by
  have arc := Geometry.Circle.CircleDiskCapacity.disk_footprint (q:=1) (R:=s) (t:=u) (by norm_num) pos
    (by simpa [vsmul] using near)
  obtain ⟨k,win⟩ := arc
  let p := 2*Real.pi
  let h := p*(u-center w-(k:ℝ))
  have pp : 0<p := by dsimp [p]; positivity
  refine ⟨h,?_,?_⟩
  · have bound := mul_le_mul_of_nonneg_left win pp.le
    dsimp only [h]
    rw [abs_mul,abs_of_pos pp]
    have cap : p*(Geometry.Circle.CircleDiskCapacity.width 1 s (length w)/2) =
        Real.arccos ((length w^2+1-s^2)/(2*length w)) := by
      simp only [p, Geometry.Circle.CircleDiskCapacity.width, one_pow, mul_one]
      field_simp [Real.pi_ne_zero]
    rwa [cap] at bound
  · have phaseEq : phase w+h=p*(u+((-k:ℤ):ℝ)) := by
      dsimp [p,h,center]; push_cast; field_simp [Real.pi_ne_zero]; ring
    rw [phaseEq,←Geometry.Radial.UnitDiskVoronoi.boundaryPoint_int_shift u (-k)]
    simp [boundaryPoint,polarPoint,p]

private theorem one_side_cap {a γ h u : ℝ} (s : Bool) (q : boundaryPoint u=polarPoint 1 (a+h))
    (span : |h|≤γ) (side : if s then -(cut:ℝ)≤h else h≤cut) :
    PeriodicCap ((a+(if s then (γ-cut)/2 else (cut-γ)/2))/(2*Real.pi))
      ((γ+cut)/(2*Real.pi)) u := by
  apply periodicCap_of_phase (p:=boundaryPoint u) (φ:=a+h) (scale:=1)
    (by simpa [length,boundaryPoint_sqNorm] using q) (by simp [vsmul]) (by norm_num)
  obtain ⟨l,r⟩ := abs_le.mp span
  have factor : Real.pi*((γ+(cut:ℝ))/(2*Real.pi))=(γ+cut)/2 := by field_simp [Real.pi_ne_zero]
  rw [factor,abs_le]
  cases s <;> simp at side ⊢ <;> constructor <;> linarith

/-- Two of three real owner labels have their transverse projections on the
same side. Their two physical disks then spend only one truncated cap. -/
theorem no_owner_face {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d)
    (hu : r≤(Root.cap:ℝ)) (B : (positiveOwners d).card=15) {F : Finset (Fin n)}
    (hf : F∈D.labels.1) : ¬ F⊆positiveOwners d := by
  classical
  intro sub
  have three := (D.incidences.faces F hf).1
  obtain ⟨i,j,k,ij,ik,jk,eq⟩ := Finset.card_eq_three.mp three
  have first : i∈F := by rw [eq]; simp
  obtain ⟨w,_,rods⟩ := D.face_rods M.covering hf
  let R := length (vsub (d i) w)
  have R0 : 0≤R := length_nonneg _
  have Rr : R≤r := length_le_radius_of_sqDist_le M.covering.1 (rods i first).1
  have circle (l : Fin n) (hl : l∈F) : sqDist (d l) w=R^2 := by
    calc
      _ = sqDist w (d l) := sqDist_swap _ _
      _ = sqDist w (d i) := le_antisymm ((rods l hl).2 i) ((rods i first).2 l)
      _ = sqDist (d i) w := sqDist_swap _ _
      _ = R^2 := by
        change sqNorm (vsub (d i) w) = length (vsub (d i) w)^2
        exact (length_sq _).symm
  let t := length w
  let γ := Real.arccos ((t^2+1-(R+r)^2)/(2*t))
  obtain ⟨tl,th,rl,rr,gl,gh⟩ := circle_window M hu B three sub w R R0 Rr circle
  change (theta:ℝ)<γ at gl
  change γ≤(gammaMax:ℝ) at gh
  have pos : 0<t := by change 889/1000<t at tl; linarith
  let X := fun l => (frame (phase w) (d l)).1
  let Y := fun l => (frame (phase w) (d l)).2
  have loc (l : Fin n) (hl : l∈F) : 0<X l ∧ 9/100 < |Y l| ∧ 4748/100000≤(X l-1)^2+Y l^2 := by
    have norm : X l^2+Y l^2=sqNorm (d l) := frame_sq _ _
    have rod := (frame_dist (phase w) (d l) w).trans (circle l hl)
    rw [frame_axis w pos] at rod
    have loc : (X l-t)^2+Y l^2=R^2 := by simpa [sqDist,X,Y,t] using rod
    have small : 1-r≥1-(Root.cap:ℝ) := by linarith
    have dl := (owner_far M (sub hl)).trans' small
    have low := pow_le_pow_left₀ (by norm_num [Root.cap] : 0≤1-(Root.cap:ℝ)) dl 2
    rw [length_sq] at low
    have hi := M.radial_wall l
    have bound := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2216/10000) rr.le 2
    exact separation tl th rl (Rr.trans hu) (by norm_num [Root.cap] at low; linarith)
      (by linarith only [norm,hi,bound]) loc
  have pair : ∃ a∈F,∃ b∈F,a≠b ∧ (0<Y a ↔ 0<Y b) := by
    have second : j∈F := by rw [eq]; simp
    have third : k∈F := by rw [eq]; simp
    by_cases h : 0<Y i ↔ 0<Y j
    · exact ⟨i,first,j,second,ij,h⟩
    by_cases g : 0<Y i ↔ 0<Y k
    · exact ⟨i,first,k,third,ik,g⟩
    exact ⟨j,second,k,third,jk,by tauto⟩
  obtain ⟨a,ha,b,hb,ab,side⟩ := pair
  let sign := decide (0<Y a)
  let ctr := (phase w+(if sign then (γ-cut)/2 else (cut-γ)/2))/(2*Real.pi)
  let width := (γ+cut)/(2*Real.pi)
  have wOk : width∈Set.Icc (0:ℝ) 1 := by
    dsimp only [width]
    have gpos : 0≤γ := Real.arccos_nonneg _
    constructor
    · exact div_nonneg (by norm_num [cut]; linarith) (by positivity)
    · apply (div_le_one (by positivity : 0<2*Real.pi)).mpr
      norm_num [cut,gammaMax] at gh ⊢; linarith [Real.pi_gt_three]
  have sub2 : ({a,b}:Finset (Fin n))⊆positiveOwners d :=
    Finset.insert_subset_iff.mpr ⟨sub ha, Finset.singleton_subset_iff.mpr (sub hb)⟩
  have bound := merged M hu sub2 ctr width wOk (by
    intro l hl u hrod
    have inPair : l=a ∨ l=b := by simpa using hl
    have inF : l∈F := by rcases inPair with rfl|rfl <;> assumption
    have same : 0<Y a ↔ 0<Y l := inPair.elim (fun h => by rw [h]) (fun h => by rwa [h])
    have A := length_le_radius_of_sqDist_le M.covering.1 hrod
    have E : length (vsub (d l) w)=R := by
      apply (sq_eq_sq₀ (length_nonneg _) R0).mp
      rw [length_sq]
      exact circle l inF
    have tri := length_vsub_triangle (boundaryPoint u) (d l) w
    rw [E] at tri
    have total : length (vsub (boundaryPoint u) w)≤R+r := by linarith only [A,tri]
    have dist := pow_le_pow_left₀ (length_nonneg _) total 2
    rw [length_sq] at dist
    obtain ⟨z,zg,zp⟩ := relative_angle (s:=R+r) pos dist
    change |z|≤γ at zg
    have fp := congrArg (frame (phase w)) zp
    rw [frame_polar] at fp
    have near := (frame_dist (phase w) (d l) (boundaryPoint u)).trans_le
      ((sqDist_swap (d l) (boundaryPoint u)).trans_le hrod)
    rw [fp] at near
    obtain ⟨xp,yf,dx⟩ := loc l inF
    have miss := no_opposite xp yf dx (zg.trans gh) (by
      apply le_trans _ (pow_le_pow_left₀ M.covering.1 hu 2)
      simpa [X,Y,polarPoint,sqDist] using near)
    apply one_side_cap sign zp zg
    by_cases positive : 0<Y a
    · simpa [sign,positive] using miss.1 (same.mp positive)
    · simpa [sign,positive] using miss.2 (le_of_not_gt (positive ∘ same.mpr)))
  rw [B,Finset.card_pair ab] at bound
  have cancel : width*Real.pi=(γ+cut)/2 := by dsimp [width]; field_simp [Real.pi_ne_zero]
  rw [cancel] at bound
  norm_num [cut,alpha,gammaMax] at bound gh
  linarith only [bound,gh,Real.pi_gt_d6]

end
end DiskCovering.N29.Lower.B15.Classification.FifteenOwner
