module

public import DiskCovering.N26.Lower.B16.Caps.Pocket
public import DiskCovering.N26.Lower.Minimality.BoundaryCaps

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Caps.Residual.B16Caps
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.N26.Lower.Residual (price)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)

open DiskCovering.N26.Lower.Minimality Minimality.EndpointPrices Minimality.EarRows DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open DiskCovering.Geometry.Wheel.PolarChordDistance Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.Wheel.WheelTriangleGeometry DiskCovering.Geometry.Radial.RadialNormalization
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (cap : R≤workingUpper)

include cap in
private theorem ordinary16 (i : Fin D.B) : -4+16*θ D.boundary i≤W D.boundary i := by
  have h := Minimality.RawRows.edge_price D.boundary D.normalizedCover (D.rho_lt.trans_le cap).le i
    (price:=16) (L:=-4) (b:=0) (by norm_num) (by norm_num)
    (fun hy hz => by simpa using (extended_raw_prices hy hz).1)
  simpa only [Rat.cast_neg,Rat.cast_ofNat,zero_mul,zero_div,sub_zero] using h

include cap in
private theorem positive (i : Fin D.B) : 0<length (D.center (D.boundary.owner i)) :=
  lt_of_lt_of_le (by norm_num [workingUpper]) (owner_bounds_at_cap D.boundary D.normalizedCover
    (D.rho_lt.trans_le cap).le i).1

private theorem initial {n : Nat} (hb : n=16) (i : Fin n) :
    segment i 3={i,finRotate n i,finRotate n (finRotate n i)} ∧
    i≠finRotate n i ∧ i≠finRotate n (finRotate n i) ∧ finRotate n i≠finRotate n (finRotate n i) := by
  subst n; revert i; decide +kernel

include cap in
private theorem cross_chain (i : Fin D.B) {k : Nat} (hk : k≤D.B) :
    cross (D.center (D.boundary.owner i)) (D.center (D.boundary.owner (shift i k)))/(2*workingUpper^2)=
      r D.boundary i*r D.boundary (shift i k)*Real.sin (∑ j∈segment i k,θ D.boundary j)/2 := by
  let p := fun t => D.center (D.boundary.owner (shift i t))
  let L := DiskCovering.Geometry.Basic.PrincipalAngleLift.actual (n:=k) p (fun t _ => positive D cap (shift i t))
  have phase : 2*Real.pi*(L.angle k-L.angle 0)=∑ j∈segment i k,θ D.boundary j := by
    rw [L.total,segment_sum _ _ _ hk]
    unfold DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix»
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [p,DiskCovering.Geometry.Basic.SignedAngle.turn,θ]
    rw [shift_succ D.boundary]
    field_simp [Real.pi_ne_zero]
  have polar (u v s t : ℝ) :
      cross (polarPoint u s) (polarPoint v t)=u*v*Real.sin (t-s) := by
    dsimp [polarPoint,cross]; rw [Real.sin_sub]; ring
  have ident : cross (p 0) (p k)=length (p 0)*length (p k)*Real.sin (∑ j∈segment i k,θ D.boundary j) := by
    conv_lhs => rw [L.polar 0 (Nat.zero_le _),L.polar k le_rfl,polar,←mul_sub,phase]
  change cross (p 0) (p k)/(2*workingUpper^2)=
    (length (p 0)/workingUpper)*(length (p k)/workingUpper)*Real.sin _/2
  rw [ident]
  ring

include cap in
private theorem angles_small (hm : D.m=26) (hb : D.B=16) (S : Finset (Fin D.B))
    (sh : (∑ i∈S,θ D.boundary i)≤63/100) : S.card≤3 := by
  by_contra! many
  let T := Finset.univ \ S
  have rho := (D.rho_lt.trans_le cap).le
  have term (i) (hi : i∈S) := (Finset.single_le_sum
    (fun j (_ : j∈S) => Minimality.RawRows.nonnegative_angle D.boundary D.normalizedCover rho j) hi).trans sh
  have small := Finset.sum_le_sum (s:=S) (fun i hi => Minimality.RawRows.short_area D.boundary D.normalizedCover rho i (term i hi))
  have normal := Finset.sum_le_sum (s:=T) (fun i _ => ordinary16 D cap i)
  rw [←Finset.mul_sum] at small
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at normal
  have angles := (Finset.sum_sdiff (f:=θ D.boundary) (Finset.subset_univ S)).trans
    (Minimality.RawRows.angle_total D.boundary D.normalizedCover rho)
  have costs := (Finset.sum_sdiff (f:=W D.boundary) (Finset.subset_univ S)).trans_le
    (Minimality.RawRows.total_cost D.boundary D.normalizedCover rho)
  have total := Minimality.RawRows.count_faces D.boundary D.normalizedCover rho
  change Fintype.card D.Face+D.B+2=2*D.m at total
  have fc : (Fintype.card D.Face:ℝ)=34 := by exact_mod_cast (show Fintype.card D.Face=34 by omega)
  have tc : (T.card:ℝ)≤12 := by
    dsimp [T]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin]
    exact_mod_cast (show D.B-S.card≤12 by omega)
  change (∑ i∈T,θ D.boundary i)+_=_ at angles
  change (∑ i∈T,W D.boundary i)+_≤_ at costs
  rw [fc] at costs
  nlinarith only [angles,costs,sh,small,normal,tc,area_bounds.2,Real.pi_gt_d20]

include cap in
private theorem no_short_triple (hm : D.m=26) (hb : D.B=16) (i : Fin D.B)
    (adj : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner (shift i 3)))
    (sh : (∑ j∈segment i 3,θ D.boundary j)≤63/100) : False := by
  let b := D.boundary
  let S := segment i 3
  let T := Finset.univ \ S
  let delta := ∑ j∈S,θ b j
  have rho := (D.rho_lt.trans_le cap).le
  have three : shift i 3=b.next (b.next (b.next i)) := by
    rw [show shift i 3=b.next (shift i 2) from shift_succ b i 2,
      show shift i 2=b.next (shift i 1) from shift_succ b i 1,
      show shift i 1=b.next (shift i 0) from shift_succ b i 0]
    rfl
  have zero : 0≤delta := Finset.sum_nonneg (fun j _ => Minimality.RawRows.nonnegative_angle b D.normalizedCover rho j)
  have hlow := short_sector (Minimality.RawRows.radii b D.normalizedCover rho i).1
    (Minimality.RawRows.radii b D.normalizedCover rho (shift i 3)).1 ⟨zero,sh⟩
  let chord := cross (D.center (b.owner i)) (D.center (b.owner (shift i 3)))/(2*workingUpper^2)
  have floor : 495/100*delta≤chord := by exact hlow.trans_eq (cross_chain D cap i (by omega)).symm
  obtain ⟨P,two,patch⟩ := pocket D hb i (three ▸ adj)
  let areaU := fun f : D.Face => area f/workingUpper^2
  have cut : (∑ j∈S,W b j)-(∑ f∈P,areaU f)=chord := by
    obtain ⟨split,h₀,h₁,h₂⟩ := initial hb i
    have step (j : Fin D.B) : finRotate D.B j=b.next j := ((DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate b) j).symm
    change S={i,finRotate D.B i,finRotate D.B (finRotate D.B i)} at split
    simp only [step] at split h₀ h₁ h₂
    dsimp only [areaU]
    rw [split,←Finset.sum_div,patch]
    simp [W,chord,three,h₀,h₁,h₂]
    ring
  have angles := (Finset.sum_sdiff (f:=θ b) (Finset.subset_univ S)).trans (Minimality.RawRows.angle_total b D.normalizedCover rho)
  have costs := (Finset.sum_sdiff (f:=W b) (Finset.subset_univ S)).trans (Minimality.RawRows.shoelace b D.normalizedCover rho)
  have split := Finset.sum_sdiff (f:=areaU) (Finset.subset_univ P)
  have normal := Finset.sum_le_sum (s:=T) (fun j _ => ordinary16 D cap j)
  have max := Finset.sum_le_sum (s:=Finset.univ \ P) (fun f _ => Minimality.RawRows.face_cost D.normalizedCover rho f)
  have full := Minimality.RawRows.count_faces b D.normalizedCover rho
  change Fintype.card D.Face+D.B+2=2*D.m at full
  have nt : T.card=13 := by
    dsimp only [T,S]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      segment_card i 3 (by omega),hb]
  have np : (((Finset.univ \ P).card):ℝ)≤32 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ P),Finset.card_univ]
    exact_mod_cast (show Fintype.card D.Face-P.card≤32 by omega)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,nt] at normal
  rw [Finset.sum_const,nsmul_eq_mul] at max
  change (∑ j∈T,θ b j)+delta=2*Real.pi at angles
  change (∑ j∈T,W b j)+(∑ j∈S,W b j)=∑ f,areaU f at costs
  change (∑ f∈Finset.univ\P,areaU f)≤_ at max
  change delta≤63/100 at sh
  norm_num only [Nat.cast_ofNat] at normal
  nlinarith only [sh,angles,costs,cut,split,normal,floor,max,mul_le_mul_of_nonneg_right np area_bounds.1,
    area_bounds.2,Real.pi_gt_d20]

private def width {n : Nat} (a b : Fin n) := (b.val+n-a.val)%n

private theorem offsets {n : Nat} (h : n=16) (a b : Fin n) (ne : a≠b) :
    shift a (width a b)=b ∧ width b a=n-width a b ∧
    segment b (width b a)=Finset.univ\segment a (width a b) := by
  subst n; revert a b; decide +kernel

include cap in
/-- Every real owner chord advances by at most two original boundary labels
in one of its two directions, including chords bordering multi-face pockets. -/
theorem span (hm : D.m=26) (hb : D.B=16) {i j : Fin D.B}
    (adj : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner j)) : inTwo i j := by
  have ne : i≠j := fun h => adj.1 (congrArg D.boundary.owner h)
  obtain ⟨ij,ji,back⟩ := offsets hb i j ne
  have rho := (D.rho_lt.trans_le cap).le
  let δ := ∑ k∈segment i (width i j),θ D.boundary k
  let η := ∑ k∈segment j (width j i),θ D.boundary k
  have one : η+δ=2*Real.pi := by
    dsimp [η,δ]; rw [back]
    exact (Finset.sum_sdiff (Finset.subset_univ _)).trans (Minimality.RawRows.angle_total D.boundary D.normalizedCover rho)
  have short {a b : Fin D.B} (link : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner b))
      (t : (∑ k∈segment a (width a b),θ D.boundary k)≤Real.pi) : width a b≤2 := by
    have hpos := D.boundary.count_pos
    have wb : width a b≤D.B := (Nat.mod_lt _ hpos).le
    have eq := (offsets hb a b (fun h => link.1 (congrArg D.boundary.owner h))).1
    obtain ⟨w,hw,hv⟩ := link.2
    have d := edgeLength_le_of_common_disk workingUpper_pos.le
      (cell_distance_le (covers_mono_radius D.covering rho) hw) (cell_distance_le (covers_mono_radius D.covering rho) hv)
    have q := normalized_chord_from_positive D.boundary (positive D cap) a wb
    rw [eq] at q
    have bound : (r D.boundary a)^2+(r D.boundary b)^2-
        2*r D.boundary a*r D.boundary b*Real.cos (∑ k∈segment a (width a b),θ D.boundary k)≤4 := by
      rw [←q]
      apply (div_le_iff₀ (sq_pos_of_pos workingUpper_pos)).mpr
      have hsq := mul_self_le_mul_self (length_nonneg _) d
      have id : (edgeLength (D.center (D.boundary.owner a)) (D.center (D.boundary.owner b)))^2=
          sqDist (D.center (D.boundary.owner a)) (D.center (D.boundary.owner b)) := length_sq _
      change edgeLength (D.center (D.boundary.owner a)) (D.center (D.boundary.owner b))*
        edgeLength (D.center (D.boundary.owner a)) (D.center (D.boundary.owner b))≤_ at hsq
      nlinarith only [hsq,id]
    have small := chord_short_span (Minimality.RawRows.radii D.boundary D.normalizedCover rho a).1
      (Minimality.RawRows.radii D.boundary D.normalizedCover rho b).1
      ⟨Finset.sum_nonneg (fun k _ => Minimality.RawRows.nonnegative_angle D.boundary D.normalizedCover rho k),t⟩ bound
    have three := angles_small D cap hm hb _ small
    rw [segment_card a _ wb] at three
    by_contra! big
    have exactly : width a b=3 := by omega
    rw [exactly] at eq small
    exact no_short_triple D cap hm hb a (eq.symm ▸ link) small
  by_cases lo : δ≤Real.pi
  · exact Or.inl (short adj lo)
  · exact Or.inr (ji ▸ short adj.symm (by linarith only [lo,one]))

include cap in
theorem shape (hm : D.m=26) (hb : D.B=16) (f : D.Face) (all : f.val⊆unitBoundaryCells D.center) :
    ∃i,f.val={D.boundary.owner i,D.boundary.owner (D.boundary.next i),D.boundary.owner (D.boundary.next (D.boundary.next i))} := by
  apply owner_face_is_single_ear_of_span D.boundary (Or.inr (Or.inr hb)) f all
  intro i j hi hj
  by_cases same : i=j
  · subst j; left; rw [show i.val+D.B-i.val=D.B by omega,Nat.mod_self]; decide
  · exact span D cap hm hb ⟨D.boundary.owner_injective.ne same,f.witness,
      f.witness_mem D.normalizedCover.no_three_collinear _ hi,
      f.witness_mem D.normalizedCover.no_three_collinear _ hj⟩

end
end DiskCovering.N26.Lower.B16.Caps.Residual.B16Caps
