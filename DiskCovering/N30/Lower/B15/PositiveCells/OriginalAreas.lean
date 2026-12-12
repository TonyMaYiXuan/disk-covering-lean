module

public import DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows
meta import DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows
open DiskCovering.Geometry.Basic (cross length sqNorm sqNorm_nonneg vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance
open B16.Individual.Hermitian DiskCovering.N30.Lower.B15.Annulus
open scoped BigOperators

abbrev Tri := Site×Site×Site
def boundary (t : Tri) : List DiskCovering.N30.Lower.B15.Annulus.Edge := [(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]

def band (w : List ℕ) : List Tri :=
  (List.range w.length).flatMap fun i=>
    let b:=countBefore w i
    let m:=(w[i]?).getD 0
    let fans:=(List.range m).map (fun j=>(owner (b+j),owner (b+j+1),shell i))
    fans++(if full w || decide (i+1<w.length) then [(shell i,owner (b+m),shell ((i+1)%w.length))] else [])

def inside (fs : List (List ℕ)) : List Tri :=
  let atSite := fun v=>DiskCovering.N30.Lower.B15.Annulus.site (if v<11 then 30+v else 52+(v-11))
  fs.map fun t=>(atSite ((t[0]?).getD 0),atSite ((t[1]?).getD 0),atSite ((t[2]?).getD 0))

def cancels (edges : List DiskCovering.N30.Lower.B15.Annulus.Edge) (fs : List Tri) : Bool :=
  let diff:=edges++(fs.flatMap boundary).map Prod.swap
  decide (diff.Perm (diff.map Prod.swap))

/-- Check the oriented boundary coefficients of the two patches on the
original labels. This involves integer labels only. -/
theorem high_patches : ∀ i : Fin 99,
    let r:=(DiskCovering.N30.Lower.B15.HighDeep.entry i).physical
    let core:=inside r.faces
    let all:=band r.word++core
    cancels outerCycle all=true ∧ cancels (cutCycle r.word) core=true ∧
    all.length=43 ∧ core.length=DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.remaining r.word := by
  native_decide

noncomputable section

theorem area_add (a b : List DiskCovering.N30.Lower.B15.Annulus.Edge) (z : Site→Point) :
    area (a++b) z=area a z+area b z := by simp [area]; ring

theorem area_swap (a : List DiskCovering.N30.Lower.B15.Annulus.Edge) (z : Site→Point) :
    area (a.map Prod.swap) z= -area a z := by
  induction a with
  | nil => simp [area]
  | cons e a ih =>
    simp only [area,List.map_cons,List.sum_cons] at ih ⊢
    have h : cross (z e.2) (z e.1) = -cross (z e.1) (z e.2) := by dsimp [cross];ring
    change (cross (z e.2) (z e.1)+_)/2= -((cross (z e.1) (z e.2)+_)/2)
    linarith only [h,ih]

theorem cancellation {es : List DiskCovering.N30.Lower.B15.Annulus.Edge} {fs : List Tri} (ok : cancels es fs=true)
    (z : Site→Point) : area es z=area (fs.flatMap boundary) z := by
  let d:=es++(fs.flatMap boundary).map Prod.swap
  have hp : d.Perm (d.map Prod.swap):=of_decide_eq_true ok
  have eqn := (hp.map (fun e=>cross (z e.1) (z e.2))).sum_eq
  have a : area d z=area (d.map Prod.swap) z := congrArg (fun x : ℝ=>x/2) eqn
  rw [area_swap] at a
  dsimp only [d] at a
  rw [area_add,area_swap] at a
  linarith only [a]

variable {ρ : ℝ} (M : StrictModel ρ)

/-- Three table labels name centers in one original face. They may appear
in either orientation, since the bound uses its enclosed disk. -/
def OriginalTriangle (I : Site→N M) (t : Tri) : Prop :=
  ∃ (f : (original M).val.Face) (a b c : Vertex f),I t.1=.site a.val ∧
    I t.2.1=.site b.val ∧ I t.2.2=.site c.val

/-- Determinant of three points from the same disk. The rational scale
lies below sqrt 3; the leftover diagonal in the quadratic bound is
nonnegative. The estimate allows a slack or a negatively oriented face. -/
theorem triangle_charge_precise (a b c w : Point) (r : ℝ)
    (ha : sqDist w a≤r^2) (hb : sqDist w b≤r^2) (hc : sqDist w c≤r^2) :
    orient a b c≤2*(DiskCovering.N30.Lower.B15.Annulus.tri:ℝ)*r^2 := by
  let d:=(1732050807567/10^12:ℝ)
  let u:=vsub a b
  let v:Point:=(a.1+b.1-2*c.1,a.2+b.2-2*c.2)
  have ar : cross u v=2*orient a b c := by dsimp [u,v,cross,orient,vsub];ring
  have cap : 3*sqNorm u+sqNorm v≤6*(sqDist w a+sqDist w b+sqDist w c) := by
    dsimp [u,v,sqNorm,vsub,sqDist]
    nlinarith only [sq_nonneg (a.1+b.1+c.1-3*w.1),sq_nonneg (a.2+b.2+c.2-3*w.2)]
  have dd : 0≤3-d^2:=by norm_num [d]
  have rem:=mul_nonneg dd (sqNorm_nonneg u)
  have cs : 2*d*cross u v≤3*sqNorm u+sqNorm v := by
    dsimp only [sqNorm,cross] at rem ⊢
    nlinarith only [rem,sq_nonneg (d*u.1-v.2),sq_nonneg (d*u.2+v.1)]
  rw [ar] at cs
  norm_num only [d,DiskCovering.N30.Lower.B15.Annulus.tri,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] at cs ⊢
  linarith only [cs,cap,ha,hb,hc,sq_nonneg r]

theorem triangle_charge (a b c w : Point) (r : ℝ)
    (ha : sqDist w a≤r^2) (hb : sqDist w b≤r^2) (hc : sqDist w c≤r^2) :
    orient a b c≤2*(DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.triangleLimit:ℝ)*r^2 := by
  have k : (DiskCovering.N30.Lower.B15.Annulus.tri:ℝ)≤(DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.triangleLimit:ℝ):=by norm_num [DiskCovering.N30.Lower.B15.Annulus.tri,DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.triangleLimit]
  exact (triangle_charge_precise a b c w r ha hb hc).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left k (by norm_num)) (sq_nonneg _))

theorem triangle_bound (rev : Bool) (I : Site→N M) (t : Tri) (h : OriginalTriangle M I t) :
    area (boundary t) (Z M rev I) ≤ (DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.triangleLimit : ℝ)*(optimalRadius M.count)^2 := by
  obtain ⟨f,a,b,c,ha,hb,hc⟩:=h
  let z:=Z M rev I
  let P:=reflect rev (originalWitness M f)
  have dist (i : Site) (v : Vertex f) (hv : I i=.site v.val) : sqDist P (z i)≤(optimalRadius M.count)^2 := by
    change sqDist (reflect rev (originalWitness M f)) (reflect rev (position M (I i)))≤_
    rw [dist_reflect,hv]; exact physical_face_rod M f v
  have cost:=triangle_charge _ _ _ P _ (dist _ a ha) (dist _ b hb) (dist _ c hc)
  have id : 2*area (boundary t) z=orient (z t.1) (z t.2.1) (z t.2.2) := by
    simp [area,boundary,orient,cross,vsub]; ring
  linarith only [id,cost]

theorem patch_bound (rev : Bool) (I : Site→N M) (fs : List Tri)
    (hits : ∀ f∈fs,OriginalTriangle M I f) :
    area (fs.flatMap boundary) (Z M rev I)≤(fs.length:ℝ)*(DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.triangleLimit:ℝ)*(optimalRadius M.count)^2 := by
  induction fs with
  | nil => simp [area]
  | cons t fs ih =>
    have a:=triangle_bound M rev I t (hits t List.mem_cons_self)
    have b:=ih (fun f hf=>hits f (List.mem_cons_of_mem _ hf))
    rw [List.flatMap_cons,area_add,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [a,b]

/-- A combinatorial filling of an arbitrary strip cycle by original faces.
The cancellation test removes internal directed edges on both sides. -/
structure Filling (I : Site→N M) (es : List DiskCovering.N30.Lower.B15.Annulus.Edge) (n : ℕ) where
  faces : List Tri
  fits : faces.length≤n
  labels : ∀ f∈faces,OriginalTriangle M I f
  boundary_eq : cancels es faces=true

theorem filling_bound (rev : Bool) {I : Site→N M} {es : List DiskCovering.N30.Lower.B15.Annulus.Edge} {k : ℕ}
    (F : Filling M I es k) : area es (Z M rev I)≤(k:ℝ)*(DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.triangleLimit:ℝ)*(radiusCap:ℝ)^2 := by
  rw [cancellation F.boundary_eq]
  have hr : (optimalRadius M.count)^2≤(radiusCap:ℝ)^2:=
    sq_le_sq' (by have h : optimalRadius M.count<(radiusCap:ℝ):=radius_bound M;linarith [M.above_fifth])
      (radius_bound M).le
  have hlen : (F.faces.length:ℝ)≤k:=by exact_mod_cast F.fits
  exact (patch_bound M rev I F.faces F.labels).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right hlen (by norm_num [DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.triangleLimit])) hr (sq_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (by norm_num [DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.triangleLimit])))

end
end DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows
