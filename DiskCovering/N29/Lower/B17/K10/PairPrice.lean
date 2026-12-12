module

public import DiskCovering.N29.Lower.B17.K10.PairedStar
public import DiskCovering.N29.Lower.Classification.FivePhysicalPrice
public import DiskCovering.N29.Lower.Classification.OriginalFourArea

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Basic (cross)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FivePrice Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- A rational quadratic majorant of the trigonometric edge expression.
The bound is uniform on the entire original angle interval. -/
theorem four_edge_scalar (θ : ℝ) : (Real.sin θ)^2+DiskCovering.N29.Lower.Classification.FivePrice.f θ≤3003287/1396560 := by
  let s := Real.sin θ
  let c := Real.cos θ
  have unit : s^2+c^2=1 := Real.sin_sq_add_cos_sq θ
  have relation : (s*c)^2=s^2-s^4 := by
    have h := congrArg (fun z : ℝ => s^2*z) unit
    nlinarith only [h]
  unfold DiskCovering.N29.Lower.Classification.FivePrice.f;rw [Real.sin_two_mul]
  change s^2+(s+(2*s*c)/2)≤_
  nlinarith only [relation,sq_nonneg (s-23/24),sq_nonneg (s*c-11/40),sq_nonneg (s^2-169/184)]

theorem apex_four_edge {θ A z : ℝ} (h : Apex θ A z) : z/4+A<(4301/2000:ℝ) := by
  obtain ⟨angle,R,lo,hi,edge,price⟩ := h
  have non := add_nonneg (sq_nonneg (Real.sin θ)) (f_nonneg angle)
  have scale := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lo hi 2) non
  have cap := four_edge_scalar θ
  nlinarith only [scale,edge,price,cap]

/-- Same original opposite triangle, with the length of its own true
shared edge, for every original central star face. -/
theorem PairedStar.edge_price {x : Fin n} (S : PairedStar D x) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (f : ↥(StarSet D x)) {j k : Fin n}
    (edge : f.val.erase x={j,k}) (jk : j≠k) :
    sqDist (p d j) (p d k)/4+area T d (S.opposite f)<(4301/2000:ℝ) := by
  let g := S.opposite f
  have actual : g∈D.labels.1 := S.actual f
  have sub : ({j,k}:Finset (Fin n))⊆g := edge ▸ S.shared f
  have outside : ¬g⊆({j,k}:Finset (Fin n)) := by
    intro h
    have count := Finset.card_le_card h
    rw [(D.incidences.faces _ actual).1,Finset.card_pair jk] at count
    omega
  obtain ⟨i,im,notEdge⟩ := Finset.not_subset.mp outside
  have dif : i≠j ∧ i≠k := by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using notEdge
  exact apex_four_edge (DiskCovering.N29.Lower.Classification.FiveLink.corner_data M cap T pos actual im (sub (by simp)) (sub (by simp)) dif.1 dif.2 jk)

/-- The exact area-price sum of the eight distinct original triangles.
Each of the four opposite-face charges uses the identical link-edge
squared length that the actual signed four-star quadrilateral paid. -/
theorem PairedStar.four_area {x : Fin n} (S : PairedStar D x) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (no : x∉positiveOwners d) (degree : (neighbors D.labels.1 x).card=4)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    (∑ f∈StarSet D x ∪ Finset.univ.image S.opposite,area T d f)<4301/500 := by
  let F := StarSet D x
  obtain ⟨J⟩ := DiskCovering.N29.Lower.Classification.FourLink.ordered D no degree
  let h : Fin 4 → ↥F := fun i => ⟨DiskCovering.N29.Lower.Classification.FourLink.faceAt J i,Finset.mem_filter.mpr ⟨J.face i,by simp [DiskCovering.N29.Lower.Classification.FourLink.faceAt]⟩⟩
  have table := DiskCovering.N29.Lower.Classification.FourLink.ordered_faces D no degree J
  have inj : Function.Injective h := fun i j same => table.1 (congrArg Subtype.val same)
  have onto : Finset.univ.image h=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Finset.card_univ,Fintype.card_fin,Fintype.card_coe]
    exact (S.degree.trans degree).le
  let z := fun i : Fin 4 => sqDist (p d (J.label i)) (p d (J.label (i+1)))
  have star : (∑ f∈F,area T d f)≤(∑ i,z i)/4 := DiskCovering.N29.Lower.Classification.FourLink.star_links D T (p d) no degree J
  have own (i : Fin 4) : x≠J.label i := fun eq => not_self _ x (eq.symm ▸ J.adjacent i)
  have price (i : Fin 4) : z i/4+area T d (S.opposite (h i))<4301/2000 := by
    apply S.edge_price M cap T pos
    · have out : x∉({J.label i,J.label (i+1)}:Finset (Fin n)) := by
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
        exact ⟨own i,own (i+1)⟩
      change (insert x ({J.label i,J.label (i+1)}:Finset (Fin n))).erase x=_
      exact Finset.erase_insert out
    · exact J.label.injective.ne ((by decide : ∀ j : Fin 4,j≠j+1) i)
  have sum := Finset.sum_lt_sum (s:=Finset.univ) (fun i _ => (price i).le) ⟨0,Finset.mem_univ _,price 0⟩
  simp only [Finset.sum_add_distrib,←Finset.sum_div,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have reindex : (∑ i : ↥F,area T d (S.opposite i))=∑ j : Fin 4,area T d (S.opposite (h j)) := by
    rw [←onto,Finset.sum_image inj.injOn]
  rw [Finset.sum_union S.disjoint,Finset.sum_image S.opposite.injective.injOn]
  change (∑ f∈F,area T d f)+(∑ i : ↥F,area T d (S.opposite i))<_
  rw [reindex]
  linarith only [star,sum]

theorem PairedStar.four_owner {x : Fin n} (S : PairedStar D x)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (n29 : n=29)
    (owners : (positiveOwners d).card=17) (no : x∉positiveOwners d) (degree : (neighbors D.labels.1 x).card=4) :
    (∑ e∈D.labels.2,cross (p d e.1) (p d e.2)/2)<24451/500 := by
  obtain ⟨T,pos⟩ := D.incidences.recurs.original_orientation M
  let U := StarSet D x ∪ Finset.univ.image S.opposite
  have sub : U⊆D.labels.1 := by
    intro f h
    rcases Finset.mem_union.mp h with a|b
    · exact (Finset.mem_filter.mp a).1
    · obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp b;exact S.actual g
  have eight : U.card=8 := by
    change (StarSet D x ∪ Finset.univ.image S.opposite).card=8
    rw [S.card_union,degree]
  have whole := D.incidences.face_count
  change D.labels.1.card+(positiveOwners d).card+2=2*n at whole
  have remaining := Finset.card_sdiff_add_card_eq_card sub
  have size : (D.labels.1\U).card=31 := by omega
  have upper := Finset.sum_le_sum (s:=D.labels.1\U) (fun f h => DiskCovering.N29.Lower.Classification.OriginalArea.absolute_cap T pos M cap (Finset.mem_sdiff.mp h).1)
  simp only [Finset.sum_const,size,nsmul_eq_mul] at upper
  have patches := S.four_area M cap no degree T pos
  have sum := Finset.sum_sdiff (f:=area T d) sub
  rw [stokes] at sum
  change (∑ f∈U,area T d f)<_ at patches
  linarith only [sum,patches,upper]

/-- Both deep centers are indexed by the same radius order and same
original 39-face diagram. Every ordered full star transports all its
opposite triangles to this diagram. -/
def CompleteStars (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x y : Fin n) : Prop :=
  StarWalk D Q x y ∧ StarWalk D Q y x ∧ ∀ z∈({x,y}:Finset (Fin n)),
    ∃ S : PairedStar D z,(StarSet D z ∪ Finset.univ.image S.opposite).card=2*(neighbors D.labels.1 z).card ∧
      ((neighbors D.labels.1 z).card=4 →
          (∀ T : Orientation D.labels,(∀ f,0<tripleArea d (T.val f)) →
            (∑ f∈StarSet D z ∪ Finset.univ.image S.opposite,area T d f)<4301/500) ∧
          (∑ e∈D.labels.2,cross (p d e.1) (p d e.2)/2)<24451/500)

theorem complete_stars {x y : Fin n} (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (cap : r≤(Root.cap:ℝ)) (n29 : n=29) (owners : (positiveOwners d).card=17)
    (full : Q=Finset.univ \ positiveOwners d) (pair : Q \ shell Q (positiveOwners d) D.labels.1={x,y})
    (adj : y∈neighbors D.labels.1 x) : CompleteStars D Q x y := by
  refine ⟨star_walk A full pair adj,star_walk A full (by simpa only [Finset.pair_comm y x] using pair) (neighbor_symm adj),?_⟩
  intro z label
  have deep := pair.symm ▸ label
  obtain ⟨S⟩ := paired_star M A deep
  have no := Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp deep).1
  exact ⟨S,S.card_union,fun h => ⟨fun T pos => S.four_area M cap no h T pos,S.four_owner M cap n29 owners no h⟩⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
