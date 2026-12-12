module

public import DiskCovering.N29.Lower.B15.Four.Port

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement Site centers inside outside)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (S hit)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (O)
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle vsub)
open Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical Fin.NatCast
noncomputable section

/-- Both the boundary handover and the SOO witness lie in the same
intersection of radius-r disks about A and B. -/
theorem lens {A B H W S : Point} {r : ℝ} (hr : 0≤r)
    (a : sqDist A H≤r^2) (b : sqDist B H≤r^2)
    (c : sqDist A W≤r^2) (d : sqDist B W≤r^2) (e : sqDist S W≤r^2) :
    let q:=r^2-sqDist A B/4
    0≤q ∧ length (vsub H S)≤r+2*Real.sqrt q := by
  let X : Point:=((A.1+B.1)/2,(A.2+B.2)/2)
  let q:=r^2-sqDist A B/4
  have average (p : Point) : sqDist p X+sqDist A B/4=(sqDist A p+sqDist B p)/2 := by
    dsimp [sqDist,X];ring
  have h : sqDist H X≤q := by dsimp [q];linarith only [average H,a,b]
  have w : sqDist W X≤q := by dsimp [q];linarith only [average W,c,d]
  have positive : 0≤q := (show 0≤sqDist H X by dsimp [sqDist];positivity).trans h
  have cr := Real.sq_sqrt positive
  have hx:=length_le_radius_of_sqDist_le (Real.sqrt_nonneg q) (h.trans_eq cr.symm)
  have wx:=length_le_radius_of_sqDist_le (Real.sqrt_nonneg q) (w.trans_eq cr.symm)
  have se:=length_le_radius_of_sqDist_le hr e
  have t:=length_vsub_triangle H X W
  have z:=length_vsub_triangle H W S
  rw [length_vsub_swap X W] at t
  rw [length_vsub_swap W S] at z
  exact ⟨positive,by linarith only [hx,wx,se,t,z]⟩

theorem tariff {A B H W S : Point} {r : ℝ} (hr : 0≤r)
    (a : sqDist A H≤r^2) (b : sqDist B H≤r^2) (c : sqDist A W≤r^2)
    (d : sqDist B W≤r^2) (e : sqDist S W≤r^2) (h : ℝ) (hp : 0<h) :
    sqDist H S+(1+1/(2*h))*sqDist A B≤(5+2*h+2/h)*r^2 := by
  let q:=r^2-sqDist A B/4
  let u:=Real.sqrt q
  obtain ⟨q0,diameter⟩:=lens hr a b c d e
  have sq:=pow_le_pow_left₀ (length_nonneg _) diameter 2
  have leg : length (vsub H S)^2=sqDist H S:=length_sq _
  have us : u^2=q:=Real.sq_sqrt q0
  change length (vsub H S)^2≤(r+2*u)^2 at sq
  have multiple:=mul_le_mul_of_nonneg_left sq hp.le
  have um:=congrArg (fun v : ℝ=>h*v) us
  dsimp [q] at um us
  have id₁ : h*(sqDist H S+(1+1/(2*h))*sqDist A B)=h*sqDist H S+(h+1/2)*sqDist A B := by
    field_simp [hp.ne']
  have id₂ : h*((5+2*h+2/h)*r^2)=(5*h+2*h^2+2)*r^2 := by field_simp [hp.ne']
  have hleg:=congrArg (fun v : ℝ=>h*v) leg
  refine le_of_mul_le_mul_left ?_ hp
  rw [id₁,id₂]
  nlinarith only [multiple,hleg,us,um,sq_nonneg (h*r-u)]

theorem actual {g : S→ℕ} {r : ℝ} (U : Placement g r) (hr : 0≤r) (j : S) (t : ℕ) (live : t<g j) :
    let i:=((DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.startAt g j.val+t:ℕ):O)
    let H:=U.anchor i
    let S0:=U.center (inside j)
    let A:=U.center (outside i)
    let B:=U.center (outside (i+1))
    (0≤r^2-sqDist A B/4 ∧ length (vsub H S0)≤r+2*Real.sqrt (r^2-sqDist A B/4)) ∧
    ∀ h : ℝ,0<h → sqDist H S0+(1+1/(2*h))*sqDist A B≤(5+2*h+2/h)*r^2 := by
  let i:=((DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.startAt g j.val+t:ℕ):O)
  let F : Finset K10.Classification.OwnerAnnulus.Fifteen.Ten.Site:={inside j,outside i,outside (i+1)}
  have real : F∈centers g := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
    Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr live,rfl⟩⟩)
  obtain ⟨w,hit⟩:=U.face _ real
  have a:=hit (outside i) (by simp [F])
  have b:=hit (outside (i+1)) (by simp [F])
  have s:=hit (inside j) (by simp [F])
  exact ⟨lens hr (U.seam i).1 (U.seam i).2 a b s,tariff hr (U.seam i).1 (U.seam i).2 a b s⟩

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed
