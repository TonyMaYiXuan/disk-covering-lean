module

public import DiskCovering.N26.Lower.B15.Priced.Decode
public import DiskCovering.N26.Lower.Residual.StarCapPrice

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N26.Lower.Candidate Macro.Residual.B15Macro DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Minimality DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open Energy.Schur.Exact.HermitianSchur
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {s : Pattern} (T : Realization D s)

def points (ref : Point) (v : V) : Point :=
  if h : v.val=0 then ref else placement T ⟨v.val-1,by omega⟩

theorem mapped_pin (ref : Point) (i : Pin) : points T ref (pin i)=pinPoint T i := by
  have id : pin i=⟨1+(pinIx i).val,by have := (pinIx i).isLt; omega⟩ := by
    apply Fin.ext
    dsimp [pin,addr,pinIx]
    omega
  rw [id]; simpa [points] using at_pin T i

theorem mapped_site (ref : Point) (v : Center) : points T ref (site v)=D.center (T.label v) := by
  have id : site v=⟨1+(siteIx v).val,by have := (siteIx v).isLt; omega⟩ := by
    apply Fin.ext
    dsimp [site,addr,siteIx]
    omega
  rw [id]; simpa [points] using at_site T v

theorem mapped_witness (ref : Point) (i : Macro.Residual.B15Macro.Slot) : points T ref (witness i)=posFace T i := by
  have id : witness i=⟨1+(faceIx i).val,by have := (faceIx i).isLt; omega⟩ := by
    apply Fin.ext
    dsimp [witness,addr,faceIx]
    omega
  rw [id]; simpa [points] using at_face T i

theorem edge_bound (ref : Point) (i : Pin) (b : Bool) :
    sqDist (points T ref (pin i)) (points T ref (site (rightSite i b)))≤D.rho^2 := by
  rw [mapped_pin,mapped_site]
  have h := D.boundary.switch_cells (T.arc i)
  cases b <;> simp only [rightSite,Bool.false_eq_true,↓reduceIte,T.outer,T.forward,pinPoint]
  · exact cell_distance_le D.covering h.1
  · exact cell_distance_le D.covering h.2

theorem corner_bound (ref : Point) (j : Macro.Residual.B15Macro.Slot) (v : Center) (mem : possible s (.corner j v)=true) :
    sqDist (points T ref (witness j)) (points T ref (site v))≤D.rho^2 := by
  have hv : v∈s.faces.getD j.val ∅ := of_decide_eq_true mem
  have hf : s.faces.getD j.val ∅∈s.faces := by
    by_cases hi : j.val<s.faces.length
    · simp [List.getD,hi]
    · simp [List.getD,hi] at hv
  rw [mapped_witness,mapped_site,posFace,dite_eq_left hf]
  exact D.witness_rods _ ((T.faces _ hf).choose_spec v hv)

theorem actual_radius (cap : R≤workingUpper) (hb : D.B=15) :
    (1:ℝ)/26≤D.rho^2 ∧ D.rho^2≤((DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u^2:ℚ):ℝ) := by
  have e := Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin D.B) _ =>
    D.boundary.halfArc_le_arcsin D.normalizedCover D.rho_half i)
  rw [D.boundary.halfArc_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hb] at e
  have lo : (1:ℝ)/5 < D.rho := by
    by_contra! h
    have q : DiskCovering.Exact.Interval.InverseTrigUpper.asinCheck (1/5) (202/1000)=true := by decide +kernel
    have hRat : D.rho≤((1/5:ℚ):ℝ) := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h
    have near := DiskCovering.Exact.Interval.InverseTrigUpper.asin_sound q hRat
    norm_num at near e
    linarith only [Real.pi_gt_d20,near,e]
  constructor
  · nlinarith only [lo,sq_nonneg (D.rho-1/5)]
  · have hi := mul_self_le_mul_self D.radius_nonneg (D.rho_lt.trans_le cap).le
    simpa [sq,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper] using hi

theorem circle_value (ref : Point) (vs : List V) :
    eval (points T ref) (formArea vs)=DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area (points T ref) (forwardEdges vs) :=
  DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.cycle_sound _ _

theorem edges_of_fn {k : Nat} (f : Fin k → V) :
    forwardEdges (List.ofFn f)=List.ofFn (fun i => (f i,f (finRotate k i))) := by
  apply List.ext_getElem
  · simp [forwardEdges]
  · intro i h₁ h₂
    simp only [forwardEdges,List.getElem_zip,List.getElem_rotate,List.getElem_ofFn,List.length_ofFn]
    congr 1
    apply congrArg f
    apply Fin.ext
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]

theorem lower_goal (ref : Point) (cap : R≤workingUpper) (hb : D.B=15) :
    (priceFloor:ℝ)≤eval (points T ref) goal := by
  change _≤eval _ (formArea pinList++DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.chordTerms (forwardEdges pinList))
  rw [DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,circle_value,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.chord_sound]
  have edge : forwardEdges pinList=List.ofFn (fun i : Pin => (pin i,pin (finRotate 15 i))) := by
    simpa only [pinList,←List.ofFn_eq_map] using edges_of_fn pin
  rw [edge]
  simp only [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.chordSum,List.map_ofFn,List.sum_ofFn,Function.comp_apply,mapped_pin]
  rw [pin_sum T (fun a b => cross a b/2),pin_sum T (fun a b => sqDist a b/4)]
  have bound := DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.priced_lower (D:=D) cap hb 1 (by norm_num)
  have floor_eq : (priceFloor:ℝ)=(15/2)*(406736643075/10^12+(1-913545457643/10^12)) := by
    norm_num [priceFloor]
  rw [floor_eq]
  simpa only [one_mul] using bound

end
end DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
