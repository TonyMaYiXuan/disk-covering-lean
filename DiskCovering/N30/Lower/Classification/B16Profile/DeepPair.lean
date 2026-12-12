module

public import DiskCovering.N30.Lower.Classification.B16Profile.Annulus
public import DiskCovering.N30.Lower.Classification.B17Profile.InnerEdge

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile
open DiskCovering.Geometry.Basic (length length_nonneg length_sq sqNorm unitDisk_iff vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Rod (orient orient_reverse)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.TwoFiveStars B17Profile.SeventeenProfile
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem short_face (f : D.Face) {a b : Fin D.m} (ab : a≠b) (ha : a∈f.val) (hb : b∈f.val)
    (short : sqDist (D.center a) (D.center b)≤2*D.rho^2) : area f D.rho≤121/100 := by
  obtain ⟨k,hk,ka,kb⟩:=face_exists_third_label f a b
  have cap {x y : Fin D.m} (hx : x∈f.val) (hy : y∈f.val)
      (s : sqDist (D.center x) (D.center y)≤2*D.rho^2) :
      orient (D.center x) (D.center y) (D.center k) ≤ 2*D.rho^2*(121/100) := by
    have h:=DiskCovering.N30.Lower.Classification.BoundaryFacePrices.cap (D.witness f) _ _ _ (s:=7/5) (u:=1) (by norm_num) (by norm_num)
      (D.witness_rods f hx) (D.witness_rods f hy) (D.witness_rods f hk)
    norm_num [DiskCovering.N30.Lower.Classification.BoundaryFacePrices.coefficient,DiskCovering.N30.Lower.Classification.BoundaryFacePrices.intercept] at h
    linarith only [h,s,sq_nonneg D.rho]
  rw [named_area ha hb hk ab ka.symm kb.symm]
  apply (div_le_iff₀ (show 0<2*D.rho^2 by have := DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D; positivity)).mpr
  apply abs_le.mpr
  constructor
  · have h:=cap hb ha (by rwa [sqDist_swap]); rw [orient_reverse] at h; linarith
  · linarith only [cap ha hb short]

theorem neighbor_long {z : Fin D.m} (hz : z∈deepSites D.center) (small : B17Profile.Outer.SeventeenProfile.coreTax D<0.17)
    {w : Fin D.m} (h : VoronoiAdjacent D.center z w) :
    2*D.rho^2<sqDist (D.center z) (D.center w) := by
  by_contra! short
  have hi:=mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1
  obtain ⟨f,zf,wf⟩:=neighbor_has_face D.normalizedCover hi (mem_neighbors.mpr h)
  obtain ⟨g,ne,zg,wg⟩:=interior_edge_second_face D.normalizedCover hi f zf wf h.1
  have F:=short_face D f h.1 zf wf short
  have G:=short_face D g h.1 zg wg short
  have sub : ({g,f}:Finset D.Face)⊆layer D (interiorSites D.center) 3 :=
    Finset.insert_subset (at_deep D hz zg) (Finset.singleton_subset_iff.mpr (at_deep D hz zf))
  have fees:=Finset.sum_le_sum_of_subset_of_nonneg sub (fun t _ _=>
    tax_nonneg D.normalizedCover (DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D) t)
  change (∑ t∈({g,f}:Finset _),tax D.rho t)≤B17Profile.Outer.SeventeenProfile.coreTax D at fees
  rw [Finset.sum_pair ne] at fees
  unfold tax at fees
  linarith only [F,G,small,fees,maximum_lower]

def mid (A B : Point) : Point:=((A.1+B.1)/2,(A.2+B.2)/2)

private theorem midpoint_identity (A B T : Point) :
    2*(sqDist (mid A B) T-sqDist (mid A B) A)=sqDist A T+sqDist B T-sqDist A B := by
  dsimp [mid,sqDist]; ring

private theorem mid_disk (x y : Fin D.m) : inUnitDisk (mid (D.center x) (D.center y)) := by
  rw [unitDisk_iff]
  have a:=D.radial_wall x; have b:=D.radial_wall y
  dsimp [mid,sqNorm] at a b ⊢
  nlinarith only [a,b,sq_nonneg D.rho,sq_nonneg ((D.center x).1-(D.center y).1),
    sq_nonneg ((D.center x).2-(D.center y).2)]

private theorem same (A B : Point) : sqDist (mid A B) A=sqDist (mid A B) B := by
  dsimp [mid,sqDist]; ring

/-- A nearest distinct original site shares the Voronoi cell at its midpoint.
Two short, distinct original faces therefore forbid every short distance from z. -/
theorem site_long {z w : Fin D.m} (hz : z∈deepSites D.center) (small : B17Profile.Outer.SeventeenProfile.coreTax D<0.17) (ne : z≠w) :
    2*D.rho^2<sqDist (D.center z) (D.center w) := by
  let S:=(Finset.univ : Finset (Fin D.m)).erase z
  have wm : w∈S:=Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩
  obtain ⟨b,bS,bmin⟩:=Finset.exists_min_image S (fun j=>sqDist (D.center z) (D.center j)) ⟨w,wm⟩
  let p:=mid (D.center z) (D.center b)
  have min (j : Fin D.m) : sqDist p (D.center z)≤sqDist p (D.center j) := by
    by_cases eq : j=z
    · rw [eq]
    have bound:=bmin j (Finset.mem_erase.mpr ⟨eq,Finset.mem_univ _⟩)
    have pos : 0≤sqDist (D.center b) (D.center j):=by dsimp [sqDist]; positivity
    linarith only [midpoint_identity (D.center z) (D.center b) (D.center j),pos,bound]
  have adj : VoronoiAdjacent D.center z b:=
    ⟨(Finset.mem_erase.mp bS).1.symm,p,⟨mid_disk D z b,min⟩,mid_disk D z b,
      fun j=> (same (D.center z) (D.center b)).symm.le.trans (min j)⟩
  exact (neighbor_long D hz small adj).trans_le (bmin w wm)

theorem adjacent_on_overlap {x y : Fin D.m} (dx : x∈deepSites D.center) (dy : y∈deepSites D.center)
    (xy : x≠y) (small : B17Profile.Outer.SeventeenProfile.coreTax D<0.17) (meet : length (vsub (D.center x) (D.center y))≤2*D.rho) :
    VoronoiAdjacent D.center x y := by
  let A:=D.center x; let B:=D.center y; let p:=mid A B
  have square:=pow_le_pow_left₀ (length_nonneg _) meet 2
  rw [length_sq] at square
  change sqDist A B≤(2*D.rho)^2 at square
  have min (j : Fin D.m) : sqDist p A≤sqDist p (D.center j) := by
    by_cases jx : j=x
    · rw [jx]
    by_cases jy : j=y
    · rw [jy]; exact (same A B).le
    have hx:=site_long D dx small (Ne.symm jx)
    have hy:=site_long D dy small (Ne.symm jy)
    change 2*D.rho^2<sqDist A (D.center j) at hx
    change 2*D.rho^2<sqDist B (D.center j) at hy
    linarith only [midpoint_identity A B (D.center j),square,hx,hy]
  exact ⟨xy,p,⟨mid_disk D x y,min⟩,mid_disk D x y,fun j=>(same A B).symm.le.trans (min j)⟩

variable {ρ : ℝ} (M : StrictModel ρ)

/-- The eleven-shell option forces exactly three original all-shell faces,
two intersecting six-valent deep sites and their actual common Delaunay edge. -/
theorem eleven (hn : M.diagram.m=29) (hb : M.diagram.B=16) :
    ∀ P : Data M.diagram.center (originalBlock M.root),P.size=11 →
    ∃ x y : Fin M.diagram.m,x≠y ∧ deepSites M.diagram.center={x,y} ∧
      VoronoiAdjacent M.diagram.center x y ∧
      2*M.diagram.rho^2<sqDist (M.diagram.center x) (M.diagram.center y) ∧
      length (vsub (M.diagram.center x) (M.diagram.center y))≤2*M.diagram.rho ∧
      (shellTriangles M.diagram).card=3 := by
  intro P k
  obtain ⟨T,S,all,ten|⟨eleven,two,small,six⟩⟩:=classified M hn hb
  · have eq:=P.size_eq_shell_card.trans T.size_eq_shell_card.symm
    have kt:=ten.1; omega
  obtain ⟨x,y,xy,deep⟩:=Finset.card_eq_two.mp two
  have dx : x∈deepSites M.diagram.center:=by rw [deep]; simp
  have dy : y∈deepSites M.diagram.center:=by rw [deep]; simp
  have meet:=two_disks_meet_at M hn (Or.inl hb) all xy deep
  have adj:=adjacent_on_overlap M.diagram dx dy xy small meet
  have total:=owner_partition M.diagram
  change M.diagram.B+(B17Profile.Outer.SeventeenProfile.Q M.diagram).card=M.diagram.m at total
  rw [←all] at total
  have faces:=S.faces
  have count : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).card=13:=by omega
  exact ⟨x,y,xy,deep,adj,site_long M.diagram dx small xy,meet,shell_faces_at M P all count six xy deep adj⟩

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile
