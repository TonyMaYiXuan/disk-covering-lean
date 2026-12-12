module

public import DiskCovering.N29.Lower.Classification.AnnularRimFaces

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.AnnularPrice
open Geometry.Basic (cross vsmul)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.OriginalAngles DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter Geometry.Basic.VectorAngle
open B17Unit22.OrdinaryFoot
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- Price every physical double-owner rim triangle against its actual directed
boundary edge. The remaining sum is over the original faces themselves,
so several shell edges can charge one inner face jointly. -/
theorem rim_required (c : Price) (fuel : ℕ) (spos : 0≤c.slope)
    (checked : run c owners owners turns fuel=true)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r)
    (hu : r≤(Root.cap:ℝ)) (hb : 3≤(positiveOwners d).card)
    (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    (a : Orientation D.labels) (pa : ∀ f,0<tripleArea d (a.val f)) :
    ∃ S⊆row D 2, S.card=(positiveOwners d).card ∧
      2*Real.pi*((c.slope:ℝ)+c.rate)+((positiveOwners d).card:ℝ)*c.intercept≤
      ∑ h∈D.labels.1\S,(area a d h-(c.rate:ℝ)*ownerAngle d h) := by
  let F := D.labels.1
  let O := positiveOwners d
  obtain ⟨w,out,membership,unique⟩ := rim_faces D hb noOOO
  let o := D.owner
  let f := fun j => ({w j,o j,o (cycleNext j)}:Finset (Fin n))
  let S := Finset.univ.image f
  let g := fun f => area a d f-(c.rate:ℝ)*ownerAngle d f
  let cost := fun ij : Fin n×Fin n => cross (p d ij.1) (p d ij.2)/2
  let turn := fun j => angle (p d (o j)) (p d (o (cycleNext j)))
  have own (j : Fin O.card) : o j∈O :=
    Eq.mp (congrArg (fun owners : Finset (Fin n) => D.owner j ∈ owners) D.listed.2.1)
      (Finset.mem_image_of_mem D.owner (Finset.mem_univ j))
  have subS : S⊆F := by intro f hf;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hf;exact membership j
  have sc : S.card=O.card := by
    change (Finset.univ.image f).card = O.card
    exact (Finset.card_image_of_injective _ (show Function.Injective f from unique)).trans (by simp [O])

  have rs : S⊆row D 2 := by
    intro h hh
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hh
    refine Finset.mem_filter.mpr ⟨membership j,?_⟩
    have eq : f j∩O={o j,o (cycleNext j)} := by
      ext x
      simp only [f,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨rfl|h,hO⟩
        · exact (out j hO).elim
        · exact h
      · rintro (rfl|rfl)
        · exact ⟨Or.inr (Or.inl rfl),own j⟩
        · exact ⟨Or.inr (Or.inr rfl),own _⟩
    rw [eq]
    simp [D.listed.1.ne (next_ne (by omega) j),o]
  refine ⟨S,rs,sc,?_⟩
  have ne (j : Fin O.card) : j≠cycleNext j := next_ne (le_trans (by decide : 2 ≤ 3) hb) j
  have bound (j : Fin O.card) : g (f j) ≤ cost (o j,o (cycleNext j))-
      (c.slope:ℝ)*turn j-((c.intercept:ℝ)+c.rate*Real.pi) := by
    obtain ⟨R,H,sv,sw,st⟩ := original_local D M coarse hu a pa j (out j) (ne j) (membership j)
    have paid := run_sound H fuel sv sw st checked
    have cross0 := B17Unit22.FanAdvance.actual_cross M D.arcs (D.listed.1.ne (ne j))
    have scaled : 0≤cross (p d (o j)) (p d (o (cycleNext j))) := by
      have eq (z w : Point) : cross (vsmul (q:ℝ) z) (vsmul (q:ℝ) w)=(q:ℝ)^2*cross z w := by dsimp [vsmul,cross];ring
      change 0≤cross (vsmul _ _) (vsmul _ _);rw [eq];exact mul_nonneg (sq_nonneg _) cross0.le
    have factor := cross_eq_of_nonneg scaled
    have ordinary : f j\O={w j} := by
      ext x
      simp only [f,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨rfl|rfl|rfl,h⟩
        · rfl
        · exact (h (own j)).elim
        · exact (h (own _)).elim
      · rintro rfl; exact ⟨Or.inl rfl,out j⟩
    have split : (∑ x∈f j\O,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (f j) x)+ownerAngle d (f j)=Real.pi := by
      rw [ownerAngle,←Finset.sum_union (Finset.disjoint_sdiff_inter _ _),Finset.sdiff_union_inter]
      exact DiskCovering.N29.Lower.Classification.OriginalAngles.face D M (membership j)
    rw [ordinary,Finset.sum_singleton] at split
    change (c.slope:ℝ)*turn j+c.intercept≤_-(area a d (f j)+(c.rate:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (f j) (w j)) at paid
    change area a d (f j)-(c.rate:ℝ)*ownerAngle d (f j)≤cross _ _/2-_-_
    rw [factor]
    dsimp only [turn] at paid ⊢
    nlinarith only [paid,congrArg (fun t:ℝ => (c.rate:ℝ)*t) split]
  have rim : (∑ j,cost (o j,o (cycleNext j)))=∑ ij∈D.labels.2,cost ij := by
    rw [←D.listed.2.2,PairLabels,Finset.sum_image]
    intro i _ j _ eq
    exact D.listed.1 (congrArg Prod.fst eq)
  have angles := owner_turns D M (by omega)
  change 2*Real.pi≤∑ j,turn j at angles
  have sb := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => bound j)
  simp only [Finset.sum_sub_distrib, ←Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at sb
  rw [rim] at sb
  have sumS : (∑ h∈S,g h)=∑ j,g (f j) := Finset.sum_image (fun _ _ _ _ h => unique h)
  have sums := Finset.sum_sdiff (f:=g) subS
  rw [sumS] at sums
  let I := Finset.univ \ O
  have all := owner_total (D:=D) M
  change (∑ h∈F,ownerAngle d h)=((F.card:ℝ)-2*(I.card:ℝ))*Real.pi at all
  have ic := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ O)
  change I.card+O.card=_ at ic
  rw [Finset.card_univ,Fintype.card_fin] at ic
  have fc := D.incidences.face_count
  change F.card+O.card+2=2*n at fc
  have rings : (F.card:ℝ)-2*(I.card:ℝ)=(O.card:ℝ)-2 := by
    have x : (I.card:ℝ)+O.card=n := by exact_mod_cast ic
    have y : (F.card:ℝ)+O.card+2=2*(n:ℝ) := by exact_mod_cast fc
    linarith
  rw [rings] at all
  have actual := stokes a d
  change (∑ h∈F,area a d h)=∑ ij∈D.labels.2,cost ij at actual
  have full : (∑ h∈F,g h)=(∑ ij∈D.labels.2,cost ij)-(c.rate:ℝ)*(((O.card:ℝ)-2)*Real.pi) := by
    simp only [g,Finset.sum_sub_distrib,←Finset.mul_sum,actual,all]
  rw [full] at sums
  change (∑ j,g (f j))≤(∑ ij∈D.labels.2,cost ij)-(c.slope:ℝ)*(∑ j,turn j)-
    (O.card:ℝ)*((c.intercept:ℝ)+c.rate*Real.pi) at sb
  have angular := mul_le_mul_of_nonneg_left angles (show (0:ℝ)≤c.slope by exact_mod_cast spos)
  change 2*Real.pi*((c.slope:ℝ)+c.rate)+(O.card:ℝ)*c.intercept≤∑ h∈F\S,g h
  nlinarith only [sums,sb,angular]

end
end DiskCovering.N29.Lower.Classification.AnnularPrice
