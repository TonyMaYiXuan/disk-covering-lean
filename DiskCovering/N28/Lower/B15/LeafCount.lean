module

public import DiskCovering.N28.Lower.B15.LeafGeometry

@[expose] public section

namespace DiskCovering.N28.Lower.B15.LeafCount
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Classification.ActualCentral B16.Classification.ActualCentral
open DiskCovering.N28.Lower.B15.CapSeparation DiskCovering.N28.Lower.B15.CapFaces DiskCovering.N28.Lower.B15.CapContour DiskCovering.N28.Lower.B15.LeafGeometry Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {h15 : C.count=15}

private theorem cap_area {x p : Fin 28} (L : LeafPatch h15 x p) (hn : NormalizedCover d upperRadius)
    (xi : x∉unitBoundaryCells d) : (∑ f∈L.faces,value f)<357/100 := by
  let a := L.a
  let o := ow h15 a
  let v (q : Fin 28×Fin 28) := cross (point (d q.1)) (point (d q.2))/2
  have sum := sum_faces_eq_boundary L.faces sides v (fun f _ g _ e hf hg => directed_edge_unique hn f g e hf hg)
    (fun e _ => by dsimp [v,cross]; ring)
  have inner (f : VoronoiFace d) : (∑ e∈sides f,v e)=value f := by
    simp only [v,scale_cross,value,area2,←Finset.sum_div,←Finset.mul_sum]; ring
  simp_rw [inner] at sum
  rw [sum,L.boundary_eq]
  have ox (i : Fin 15) : o i≠x := fun h => xi (h ▸ C.owner_boundary ((DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map i))
  have o01 : o 0≠o 1 := o.injective.ne (by decide)
  have o02 : o 0≠o 2 := o.injective.ne (by decide)
  have o12 : o 1≠o 2 := o.injective.ne (by decide)
  let u := pa h15 a
  let w := point (d x)
  have left : sqDist (u 0) w≤4 := Minimality.ThreeChain.scaled_adjacent hn L.left
  obtain h|h := (show L.r=0 ∨ L.r=1 by apply (show ∀ z : DiskCovering.N28.Lower.B15.CapPrices.Row,z.val<2 → z=0 ∨ z=1 by decide); exact L.restricted)
  · have sec : sector (width (0:DiskCovering.N28.Lower.B15.CapPrices.Row))={(0:Fin 15)} := by decide
    have right : sqDist w (u 1)≤4 := by
      have := Minimality.ThreeChain.scaled_adjacent hn L.right
      rw [h] at this; exact this
    have est := two_piece 0 left right
    have paid : faceArea (u 1) w (u 0)≤2 := by norm_num at est; exact est
    have edges : boundary h15 L.a L.r x x={(o 0,o 1),(o 1,x),(x,o 0)} := by
      rw [h,boundary,sec]
      ext e
      simp [back,rim,o,a,width,endIndex,DiskCovering.N28.Lower.B15.CapPrices.m,Minimality.ThreeChain.count]; tauto
    rw [edges]
    simp [v,ox 0,ox 1,o01,Prod.ext_iff];
      dsimp [u,DiskCovering.N28.Lower.B15.CapContour.pa,w,o,a,faceArea] at paid ⊢; linarith only [paid]
  · have sec : sector (width (1:DiskCovering.N28.Lower.B15.CapPrices.Row))={(0:Fin 15),1} := by decide
    have right : sqDist w (u 2)≤4 := by
      have := Minimality.ThreeChain.scaled_adjacent hn L.right
      rw [h] at this; exact this
    have paid := chart (h15:=h15) hn a w left right
    have edges : boundary h15 L.a L.r x x={(o 0,o 1),(o 1,o 2),(o 2,x),(x,o 0)} := by
      rw [h,boundary,sec]; ext e
      simp [back,rim,o,a,width,endIndex,DiskCovering.N28.Lower.B15.CapPrices.m,Minimality.ThreeChain.count]; tauto
    rw [edges]
    simp [v,ox 0,ox 1,ox 2,o01,o02,o12,Prod.ext_iff];
      dsimp [DiskCovering.N28.Lower.B15.CapContour.pa,w,o,a] at paid ⊢; linarith only [paid]

def star (d : Fin 28→Point) (p : Fin 28) := Finset.univ.filter (fun f : VoronoiFace d => p∈f.val)
def loss (f : VoronoiFace d) := Minimality.OwnerEdgeTax.A-value f

private theorem total_loss (h15 : C.count=15) (hn : NormalizedCover d upperRadius) :
    (∑ f : VoronoiFace d,loss f)<81/25 := by
  have each (j : Fin C.count) : (139286/10000:ℝ)*delta C j≤267285/100000+ownerCost C j := by
    simpa [Minimality.FiveStar.Secant.row,point,ownerCost] using price_row 0 C hn j
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    total C hn] at all
  have scalar : C.count • (267285/100000:ℝ) = (15:ℕ) • (267285/100000:ℝ) := congrArg (fun n : Nat => n • (267285/100000:ℝ)) h15
  rw [scalar,nsmul_eq_mul] at all
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have wr := Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one C hn hh
  have angles : (∑ j,delta C j)=2*Real.pi := by
    simp only [delta,←Finset.mul_sum]
    change 2 * Real.pi * (∑ j, Geometry.Basic.SignedAngle.turn (d (C.owner j)) (d (C.owner (C.next j)))) = _
    rw [wr,mul_one]
  rw [angles] at all
  have fc := Geometry.Radial.BoundaryFaceOrientation.face_count C hn hh
  have cmp : Fintype.card (VoronoiFace d)=39 := by rw [Fintype.card_coe]; omega
  have sq : Real.sqrt 3≤17320509/10000000 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  simp only [loss,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,cmp,nsmul_eq_mul,Minimality.OwnerEdgeTax.A]
  norm_num at all ⊢
  linarith only [sq,all,Real.pi_gt_d6]

theorem leaf_loss {x p : Fin 28} (L : LeafPatch h15 x p) (hn : NormalizedCover d upperRadius)
    (hs : NormalizedCover d σ) (hp : PrivateWitnesses d σ) (xi : x∉unitBoundaryCells d) :
    81/50 < ∑ f∈star d p,loss f := by
  have sub : star d p⊆L.faces := fun f hf => L.incident hn _ (Finset.mem_filter.mp hf).2
  have positive (f : VoronoiFace d) : 0≤value f :=
    mul_nonneg (sq_nonneg _) (div_nonneg (directed_area_positive hn f).le (by norm_num))
  have mass := Finset.sum_le_sum_of_subset_of_nonneg (f:=value) sub (fun f _ _ => positive f)
  have bound := mass.trans_lt (cap_area L hn xi)
  have deg := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four hs hp p L.inner
  rw [←Geometry.UnitDiskVoronoi.VoronoiStarBudget.incident_card_eq_neighbor_card hs L.inner,Fintype.card_subtype] at deg
  change 4≤(star d p).card at deg
  have degR : (4:ℝ)≤(star d p).card := by exact_mod_cast deg
  have sum := mul_le_mul_of_nonneg_right degR (by dsimp [Minimality.OwnerEdgeTax.A]; positivity : 0≤Minimality.OwnerEdgeTax.A)
  have sq : 17320508/10000000≤Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  simp only [loss,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  dsimp [Minimality.OwnerEdgeTax.A] at sum
  dsimp [Minimality.OwnerEdgeTax.A]
  linarith only [sum,sq,bound]

/-- The cost of the original leaf star is deducted from the full polygon of
boundary owners. Every face outside this star still has nonnegative loss. -/
theorem owner_area {x p : Fin 28} (L : LeafPatch h15 x p) (hn : NormalizedCover d upperRadius)
    (hs : NormalizedCover d σ) (hp : PrivateWitnesses d σ) (xi : x∉unitBoundaryCells d) :
    (∑ i,cross (d (C.owner i)) (d (C.owner (C.next i))))/2≤
    (39*(B16.LowDegree.ElevenShell.StarExclusion.triangleCap:ℝ)-81/50)*upperRadius^2 := by
  have tax := leaf_loss L hn hs hp xi
  have extend := Finset.sum_le_sum_of_subset_of_nonneg (f:=loss) (Finset.subset_univ (star d p))
    (fun f _ _ => sub_nonneg.mpr (face_max hn f))
  have totalTax := tax.trans_le extend
  have fc := Geometry.Radial.BoundaryFaceOrientation.face_count C hn (by norm_num [upperRadius,upperRadiusQ])
  have card : Fintype.card (VoronoiFace d)=39 := by rw [Fintype.card_coe]; omega
  simp only [loss,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul] at totalTax
  rw [←total C hn] at totalTax
  simp only [ownerCost,scale_cross,←Finset.sum_div,←Finset.mul_sum] at totalTax
  have bounded : upperRadius⁻¹^2*((∑ i,cross (d (C.owner i)) (d (C.owner (C.next i))))/2) ≤
      39*(B16.LowDegree.ElevenShell.StarExclusion.triangleCap:ℝ)-81/50 := by
    have cap : Minimality.OwnerEdgeTax.A ≤ (B16.LowDegree.ElevenShell.StarExclusion.triangleCap:ℝ) :=
      B16.LowDegree.ElevenShell.StarExclusion.sharp_le_triangleCap
    rw [mul_div_assoc] at totalTax
    norm_num only [Nat.cast_ofNat] at totalTax
    exact ((le_sub_comm.mp totalTax.le).trans
      (sub_le_sub_right (mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℝ) ≤ 39)) _))
  have pos : upperRadius≠0 := by norm_num [upperRadius,upperRadiusQ]
  have scaled := mul_le_mul_of_nonneg_right bounded (sq_nonneg upperRadius)
  convert scaled using 1; field_simp [pos]

/-- The two putative exterior sites have disjoint original stars because an
edge between them would be a second interior neighbor of either leaf. -/
theorem at_most_one (A : Frame d σ C) (h15 : C.count=15) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) (free : DiskCovering.N28.Lower.B15.OwnerChords.Free C h15) :
    (interiorSites d \ originalBlock A.root).card≤1 := by
  apply Finset.card_le_one.mpr
  intro p ph q qh
  by_contra different
  obtain ⟨pi,po⟩ := Finset.mem_sdiff.mp ph
  obtain ⟨qi,qo⟩ := Finset.mem_sdiff.mp qh
  obtain ⟨x,xQ,xp,only⟩ := DiskCovering.N28.Lower.B15.ExteriorLeaves.original A h15 hn free p pi po
  obtain ⟨y,yQ,yq,_⟩ := DiskCovering.N28.Lower.B15.ExteriorLeaves.original A h15 hn free q qi qo
  obtain ⟨P⟩ := attached_patch A h15 hn xQ po (mem_interiorSites.mp pi) xp
  obtain ⟨Q⟩ := attached_patch A h15 hn yQ qo (mem_interiorSites.mp qi) yq
  have separate : Disjoint (star d p) (star d q) := by
    apply Finset.disjoint_left.mpr
    intro f pf qf
    have pq : VoronoiAdjacent d p q := ⟨different,f.witness,
      f.witness_mem hn.no_three_collinear _ (Finset.mem_filter.mp pf).2,
      f.witness_mem hn.no_three_collinear _ (Finset.mem_filter.mp qf).2⟩
    exact qo ((only q qi pq).symm ▸ xQ)
  have px := leaf_loss P hn A.diagram.normalized hp (mem_interiorSites.mp (originalBlock_subset A.root xQ))
  have qx := leaf_loss Q hn A.diagram.normalized hp (mem_interiorSites.mp (originalBlock_subset A.root yQ))
  have all := Finset.sum_le_sum_of_subset_of_nonneg (f:=loss) (Finset.subset_univ (star d p∪star d q))
    (fun f _ _ => sub_nonneg.mpr (face_max hn f))
  rw [Finset.sum_union separate] at all
  linarith only [total_loss h15 hn,px,qx,all]

theorem counts (A : Frame d σ C) (h15 : C.count=15) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) (free : DiskCovering.N28.Lower.B15.OwnerChords.Free C h15) :
    (originalBlock A.root=interiorSites d ∨
      (interiorSites d \ originalBlock A.root).card=1 ∧ (originalBlock A.root).card=12) :=
  by
    have lim := at_most_one A h15 hn hp free
    have sub := originalBlock_subset A.root
    have total := boundary_card_add_interior_card d
    rw [←C.count_eq_boundary_card,h15] at total
    have eq := Finset.card_sdiff_of_subset sub
    by_cases sat : originalBlock A.root=interiorSites d
    · exact Or.inl sat
    · have less : (originalBlock A.root).card<(interiorSites d).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,sat⟩)
      exact Or.inr ⟨by omega,by omega⟩

end
end DiskCovering.N28.Lower.B15.LeafCount
