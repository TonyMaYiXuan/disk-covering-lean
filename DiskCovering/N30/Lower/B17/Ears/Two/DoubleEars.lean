module

public import DiskCovering.N30.Lower.B17.Mothers.DoubleEarPrice
public import DiskCovering.N30.Lower.Classification.OriginalMarks
public import DiskCovering.N30.Lower.Classification.OriginalEarPrice

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Ears.Two.DoubleEars
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B16.StarFaceGeometry B16.TwoFiveStars
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=M.diagram.interiorSites)

include whole in
theorem original_two_tax (hm : M.diagram.m=30) (hb : M.diagram.B=17) (two : ears M.diagram=2) :
    let D:=M.diagram
    coreTax D+22.821+Real.pi ≤ ((layer D (Q D) 3).card:ℝ)*1.2990382+(P.size:ℝ)*0.8224:=by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have pay:=Mothers.DoubleEarPrice.boundary D hU M.root hb two (mixed_span_seventeen D hb hm.le hU)
  have ann:=annulus M (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius) hU.le P whole
  dsimp only at ann
  have hl1 : layer M.diagram (originalBlock M.root) 1 = layer D (Q D) 1 := by rw [whole]; rfl
  have hl2 : layer M.diagram (originalBlock M.root) 2 = layer D (Q D) 2 := by rw [whole]; rfl
  have hnc : ∀ f, normalizedChord M.diagram upperRadius (originalBlock M.root) f = normalizedChord D upperRadius (Q D) f :=
    fun f => by rw [whole]; rfl
  simp only [hl1,hl2,hnc] at ann
  change (∑f∈layer D (Q D) 1,area f upperRadius)+(∑f∈layer D (Q D) 2,area f upperRadius)≤
    (∑f∈layer D (Q D) 1,H D f)+(P.size:ℝ)*(8224/10000)-Real.pi at ann
  dsimp only
  linarith only [pay,ann,tax_area D hU,layers D (fun f=>area f upperRadius)]

include whole in
/-- The two matched SOO faces, eleven ordinary sides and eleven SSO faces
already spend more than the thirteen remaining triangles can supply. -/
theorem eleven_no_two (hm : M.diagram.m=30) (hb : M.diagram.B=17) (hk : P.size=11)
    (shape : Classification.OriginalShape.Shape M P) : ears M.diagram≤1:=by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have cap:=Classification.OriginalEarPrice.seventeen_at_most_two D M.root hm.le hb hU
  by_contra! many
  have two : ears D=2:=by dsimp only [D] at cap ⊢; omega
  have total:=original_two_tax M P whole hm hb two
  have count:=owner_partition M.diagram
  have block : (originalBlock M.root).card=13:=by
    rw [whole]
    change (interiorSites M.diagram.center).card=13
    omega
  have h:=shape.faces
  have fc : (layer D (Q D) 3).card=13:=by
    dsimp only [D]
    rw [core_card,show Q M.diagram=originalBlock M.root from whole.symm]
    omega
  dsimp only at total
  rw [fc,hk] at total
  norm_num at total
  linarith only [total,tax_nonnegative D,Real.pi_gt_d6]

structure TenDoubleEar {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Prop where
  budget : coreTax D<0.448
  degrees : ∀z∈deepSites D.center,5≤(neighbors D.center z).card ∧ (neighbors D.center z).card≤7
  five : ((deepSites D.center).filter fun z=>(neighbors D.center z).card=5).card≤1
  polarized : ∀x∈deepSites D.center,∀y∈deepSites D.center,
    (neighbors D.center x).card=5 → (neighbors D.center y).card=7 → VoronoiAdjacent D.center x y

include whole in
theorem ten_two (hm : M.diagram.m=30) (hb : M.diagram.B=17) (hk : P.size=10)
    (shape : Classification.OriginalShape.Shape M P) (two : ears M.diagram=2) : TenDoubleEar M.diagram:=by
  let D:=M.diagram
  have total:=original_two_tax M P whole hm hb two
  have count:=owner_partition M.diagram
  have block : (originalBlock M.root).card=13:=by
    rw [whole]
    change (interiorSites M.diagram.center).card=13
    omega
  have h:=shape.faces
  have fc : (layer D (Q D) 3).card=14:=by
    dsimp only [D]
    rw [core_card,show Q M.diagram=originalBlock M.root from whole.symm]
    omega
  dsimp only at total
  rw [fc,hk] at total
  norm_num at total
  have budget : coreTax D<0.448:=by linarith only [total,Real.pi_gt_d6]
  let F:=layer D (Q D) 3
  have sub (z : Fin D.m) (hz : z∈deepSites D.center) : B16.StarFaceGeometry.star D.center z⊆F:=
    fun f hf=>at_deep D hz ((mem_star f z).mp hf)
  have inside (z : Fin D.m) (hz : z∈deepSites D.center) := mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1
  have hr:=Classification.OwnerAreaBudget.positive_radius D
  refine ⟨budget,?_,?_,?_⟩
  · intro z vz
    let k:=(neighbors D.center z).card
    have lo : 4≤k:=interior_degree_at_least_four D.normalizedCover D.prepared.private_points z (inside z vz)
    have p:=star_le_core D vz
    change (Classification.B16.Individual.StarPayments.credit k:ℝ)/1000≤coreTax D at p
    have hi : k<10:=by
      by_contra! big
      have eq : Classification.B16.Individual.StarPayments.credit k=2356:=by
        obtain ⟨m, hkm⟩ := Nat.exists_eq_add_of_le' big
        rw [hkm]
        dsimp [Classification.B16.Individual.StarPayments.credit]
        exact ite_eq_left (Nat.le_add_left 10 m)
      rw [eq] at p;norm_num at p;linarith only [budget,p]
    change 5≤k ∧ k≤7
    interval_cases k
    · norm_num [Classification.B16.Individual.StarPayments.credit] at p; linarith only [budget,p]
    · decide
    · decide
    · decide
    · norm_num [Classification.B16.Individual.StarPayments.credit] at p; linarith only [budget,p]
    · norm_num [Classification.B16.Individual.StarPayments.credit] at p; linarith only [budget,p]
  · apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨xd,vx⟩:=Finset.mem_filter.mp hx
    obtain ⟨yd,vy⟩:=Finset.mem_filter.mp hy
    have paid:=same_region_tax D.normalizedCover hr (inside _ xd) (inside _ yd) ne vx vy F (sub _ xd) (sub _ yd)
    change 54/100<coreTax D at paid
    linarith only [paid,budget]
  · intro x xd y yd vx vy
    by_contra no
    have xy : x≠y:=by intro e;rw [e,vy] at vx;contradiction
    have dis : Disjoint (B16.StarFaceGeometry.star D.center x) (B16.StarFaceGeometry.star D.center y):=by
      apply Finset.disjoint_left.mpr
      intro f fx fy
      exact no (Classification.NineShellEars.face_adjacent D f xy ((mem_star f x).mp fx) ((mem_star f y).mp fy))
    have all:=Finset.sum_le_sum_of_subset_of_nonneg (f:=tax D.rho)
      (Finset.union_subset (sub _ xd) (sub _ yd)) (fun f _ _=>tax_nonneg D.normalizedCover hr f)
    rw [Finset.sum_union dis] at all
    have X:=Classification.B16.Individual.StarPayments.star_credit D (inside _ xd)
    have Y:=Classification.B16.Individual.StarPayments.star_credit D (inside _ yd)
    rw [vx] at X
    rw [vy] at Y
    norm_num [Classification.B16.Individual.StarPayments.credit] at X Y
    change _≤coreTax D at all
    linarith only [X,Y,all,budget]

end
end DiskCovering.N30.Lower.B17.Ears.Two.DoubleEars
