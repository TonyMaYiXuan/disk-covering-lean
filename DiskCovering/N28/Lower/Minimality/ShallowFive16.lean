module

public import DiskCovering.N28.Lower.Minimality.FiveStarFan16

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.FiveStar.Shallow16
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation DiskCovering.N28.Lower.Minimality.TwoSideCapacity DiskCovering.N28.Lower.Minimality.OwnerEdgeTax Classification.ActualCentral B16.Classification.ActualCentral
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Minimality.ThreeFan (Perimeter)
open Classification.OwnerJensen (edgeTurn)
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 27 → Point} {σ : ℝ} {i : Fin 27} {C : BoundaryCycle d} {hB : C.count=16}

private theorem side_bound (hn : NormalizedCover d upperRadius) {f : VoronoiFace d} {a b : Fin 27}
    (he : (a,b)∈sides f) :
    value f+(7/25)*sqDist (point (d a)) (point (d b))≤226119/100000 ∧
    value f+34203/100000-(12854/100000)*sqDist (point (d a)) (point (d b))≤A := by
  obtain ⟨x,y,hz,h4,hx,hy,eq⟩ := side_data hn he
  let z := sqDist (point (d a)) (point (d b))
  change x^2≤z at hx
  change y^2≤4*z-z^2 at hy
  have tx (t : ℝ) : 2*t*x≤z+t^2 := by nlinarith only [hx,sq_nonneg (x-t)]
  have ty (p t : ℝ) : 2*t*y≤(4-2*p)*z+p^2+t^2 := by nlinarith only [hy,sq_nonneg (y-t),sq_nonneg (z-p)]
  have sqrt3 : 173205/100000≤Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  change value f+7/25*z≤_ ∧ value f+34203/100000-12854/100000*z≤_
  change 0≤z at hz
  change z≤4 at h4
  rw [eq]
  constructor
  · linarith only [hz,h4,tx (1925464/1000000),ty (370741/100000) (1041514/1000000)]
  · dsimp [A]
    linarith only [hz,h4,sqrt3,tx (1513331/1000000),ty (229017/100000) (1978838/1000000)]

theorem rim_mark (S : Star d i) (hi : i∉unitBoundaryCells d)
    (R : Perimeter C hB) (a : Fin 16) (j : Fin 5) (eq : R.face a=S.face j) : j∈S.marked C := by
  have he := R.edge a
  rw [eq,(S.corner j).edges] at he
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at he
  have n (u : Fin C.count) : C.owner u≠i := fun h => hi (h ▸ C.owner_boundary u)
  rcases he with h|h|h
  · exact (n _ h.1).elim
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_image.mpr
      ⟨finCongr hB.symm a,Finset.mem_univ _,Prod.ext h.1 h.2⟩⟩
  · exact (n _ h.2).elim

/-- At most five perimeter faces can be spent on the star and its reverse
neighbors. A perimeter face in the star occupies a marked slot, and a
reverse neighbor occupies an unmarked slot. -/
theorem eleven_free (S : Star d i) (hn : NormalizedCover d upperRadius) (hi : i∉unitBoundaryCells d)
    (R : Perimeter C hB) : ∃ T : Finset (Fin 16), T.card=11 ∧ ∀ a∈T,Free S hn R a := by
  let bad := Finset.univ.filter (fun a : Fin 16 => ¬Free S hn R a)
  let use : M S C ⊕ U S C → VoronoiFace d := Sum.elim (fun j => S.face j.val) (S.back C hn)
  have find (a : ↥bad) : ∃ k,R.face a.val=use k := by
    have hh := (Finset.mem_filter.mp a.property).2
    by_cases h : R.face a.val∈S.starFaces
    · obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
      exact ⟨Sum.inl ⟨j,rim_mark S hi R _ _ hj.symm⟩,hj.symm⟩
    · obtain ⟨j,eq⟩ : ∃ j,R.face a.val=S.back C hn j := by
        by_contra! hg
        exact hh ⟨h,hg⟩
      exact ⟨Sum.inr j,eq⟩
  choose k hk using find
  have inj : Function.Injective k := fun a b he => Subtype.ext
    (R.face.injective ((hk a).trans ((congrArg use he).trans (hk b).symm)))
  have hc := Fintype.card_le_of_injective _ inj
  have sum := Finset.card_compl_add_card (S.marked C)
  have size : bad.card≤5 := by
    simp only [Fintype.card_sum,Fintype.card_coe,M,U] at hc
    change ((S.unmarked C).card+(S.marked C).card)=5 at sum
    omega
  have remain : 11≤badᶜ.card := by rw [Finset.card_compl,Fintype.card_fin]; omega
  obtain ⟨T,ht,hc⟩ := Finset.exists_subset_card_eq remain
  exact ⟨T,hc,fun a ha => by
    by_contra hn'
    exact (Finset.mem_compl.mp (ht ha)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn'⟩)⟩

private theorem owners (S : Star d i) (hn : NormalizedCover d upperRadius) (R : Perimeter C hB) :
    ∃ E : M S C ↪ Fin 16, ∀ j, R.face (E j)=S.face j.val ∧ ownerZ C (finCongr hB.symm (E j))=S.z j.val := by
  choose f hf using (marked_owner (hB:=hB) S)
  have eq (j : M S C) : R.face (f j)=S.face j.val := by
    have edge := R.edge (f j)
    rw [hf j] at edge
    apply directed_edge_unique hn _ _ _ edge
    change (S.vertex j.val,S.vertex (j.val+1)) ∈ sides (S.face j.val)
    rw [(S.corner j.val).edges]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have inj : Function.Injective f := by
    intro j k h
    exact Subtype.ext (S.face.injective ((eq j).symm.trans ((congrArg R.face h).trans (eq k))))
  refine ⟨⟨f,inj⟩,fun j => ⟨eq j,?_⟩⟩
  have z := congrArg (fun p : Fin 27 × Fin 27 => sqDist (point (d p.1)) (point (d p.2))) (hf j)
  exact z

private theorem lower (hn : NormalizedCover d upperRadius) (T J : Finset (Fin 16))
    (dis : Disjoint T J) :
    (98943/10000)*(2*Real.pi) ≤ 16*(108662/100000)+
      (T.card:ℝ)*((135105-108662)/100000)+(J.card:ℝ)*((173682-108662)/100000)+
      (∑ a,ownerCost C a)-(12854/100000)*(∑ a∈T,ownerZ C (finCongr hB.symm a))-
      (7/25)*(∑ a∈J,ownerZ C (finCongr hB.symm a)) := by
  let e := finCongr hB.symm
  let z (j : Fin 16) := ownerZ C (e j)
  let disc (m c : ℝ) (j : Fin 16) := c-m*z j
  have one (j : Fin 16) : 98943/10000*delta C (e j) ≤ 108662/100000+ownerCost C (e j)+
      (if j∈T then disc (12854/100000) ((135105-108662)/100000) j else 0)+
      (if j∈J then disc (7/25) ((173682-108662)/100000) j else 0) := by
    by_cases ht : j∈T
    · have hj := Finset.disjoint_left.mp dis ht
      have row := DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.price 4 C hn (e j)
      simp only [ite_eq_left ht,ite_eq_right hj,add_zero,disc,z]
      rw [show DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.priceData 4=(98943/10000,27021/20000,6427/50000) by decide +kernel] at row
      norm_num at row
      dsimp only [ownerCost,ownerZ,point]
      linarith only [row]
    · by_cases hj : j∈J
      · have row := DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.price 5 C hn (e j)
        simp only [ite_eq_right ht,ite_eq_left hj,add_zero,disc,z]
        rw [show DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.priceData 5=(98943/10000,86841/50000,7/25) by decide +kernel] at row
        norm_num at row
        dsimp only [ownerCost,ownerZ,point]
        linarith only [row]
      · simpa [ht,hj,ownerCost,point,DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.priceData] using DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.price 2 C hn (e j)
  have sumDisc (E : Finset (Fin 16)) (m c : ℝ) :
      (∑ j : Fin 16,if j∈E then disc m c j else 0)=(E.card:ℝ)*c-m*(∑ j∈E,z j) := by
    rw [←Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,disc,Finset.sum_sub_distrib,
      ←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  have full : (∑ a,delta C a)=2*Real.pi := by
    simp only [delta,←Finset.mul_sum]
    have oneTurn : ∑ i, edgeTurn C i = 1 :=
      Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one C hn (by norm_num [upperRadius,upperRadiusQ])
    rw [oneTurn,mul_one]
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => one j)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,e.sum_comp,full,sumDisc] at H
  dsimp only [e,z] at H
  linarith only [H]

/-- A degree-five star at sixteen owners has at most one ordinary perimeter
edge on its link, including when the star is close to the cyclic seam. -/
theorem at_most_one (S : Star d i) (hn : NormalizedCover d upperRadius) (hs : NormalizedCover d σ)
    (hp : PrivateWitnesses d σ) (hi : i∉unitBoundaryCells d) (h5 : (neighbors d i).card=5)
    (h16 : C.count=16) (R : Perimeter C h16) : (S.marked C).card≤1 := by
  obtain ⟨T,cardT,free⟩ := eleven_free S hn hi R
  obtain ⟨E,hE⟩ := owners S hn R
  let J := Finset.univ.map E
  have dis : Disjoint T J := by
    apply Finset.disjoint_left.mpr
    intro a ha hj
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hj
    exact (free _ ha).1 ((hE j).1.symm ▸ Finset.mem_map.mpr ⟨j.val,Finset.mem_univ _,rfl⟩)
  have cardJ : J.card=(S.marked C).card := by simp [J,M]
  have zJ : (∑ a∈J,ownerZ C (finCongr h16.symm a))=∑ j∈S.marked C,S.z j := by
    rw [Finset.sum_map]
    simp_rw [(hE _).2]
    exact Finset.sum_attach _ _
  have cf := face_count C hn (by norm_num [upperRadius,upperRadiusQ])
  have f36 : (voronoiFaces d).card=36 := by omega
  let base16 : ℝ := (1-(7/25)/(3441/10000))*5*(1245/1000)
  have upper := general_budget S hn hs hp hi h5 f36 R T free (7/25) (12854/100000) (34203/100000)
    (226119/100000) base16 (S.weighted hn (by norm_num) (by norm_num)) (fun he => side_bound hn he)
  have low := lower (hB:=h16) hn T J dis
  rw [zJ,cardJ,cardT] at low
  rw [cardT] at upper
  have bound : (S.marked C).card≤5 := by simpa using Finset.card_le_univ (S.marked C)
  have sqrt3 : Real.sqrt 3≤173206/100000 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  generalize eq : (S.marked C).card=k at low upper bound ⊢
  interval_cases k <;> first | decide |
    norm_num [base16,A] at low upper ⊢; linarith only [upper,low,sqrt3,Real.pi_gt_d6]

/-- For a genuine shell point of degree five, the positive exterior path
has at most one SOO face. The injection is formed using the original face
orientation at that point and the perimeter slot bijection. -/
theorem advance_le_marked (A : Frame d σ C) (hn : NormalizedCover d upperRadius) (_hs : NormalizedCover d σ)
    (_hp : PrivateWitnesses d σ) (h16 : C.count=16) (R : Perimeter C h16)
    (no : IsEmpty (OwnerFace d)) (hQ : originalBlock A.root=interiorSites d) (s : Fin A.rim.size)
    (h5 : (neighbors d (A.rim.vertex s)).card=5) (S : Star d (A.rim.vertex s)) :
    A.advance s≤(S.marked C).card := by
  let x := A.rim.vertex s
  have hi : x∉unitBoundaryCells d :=
    mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem s)).1)
  obtain ⟨e,ends⟩ := A.step_bijection hQ no
  have choose (j : Fin (A.advance s)) : ∃ b : M S C,A.middleFace s j=S.face b.val := by
    let a := e.symm ⟨s,j⟩
    have hp' : (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) a ⊆ (A.middleFace s j).val := by
      have ha : e a=(⟨s,j⟩ : Steps A) := e.apply_symm_apply _
      have he := ends a
      rw [ha] at he
      exact he
    have on : x∈(A.middleFace s j).val :=
      (Finset.mem_inter.mp (show x∈(A.middleFace s j).val ∩ interiorSites d from
        by rw [A.middle_one_shell hQ]; exact Finset.mem_singleton_self _)).1
    have hit : A.middleFace s j∈S.starFaces := by
      rw [S.starFaces_eq hn hi h5]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,on⟩
    obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hit
    have mid := boundary_face_directed C hn (by norm_num [upperRadius,upperRadiusQ]) a (A.middleFace s j)
      (hp' (Finset.mem_insert_self _ _)) (hp' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    let k := (finCongr h16.symm).symm a
    have side := R.edge k
    simp only [k,Equiv.apply_symm_apply] at side
    have eq := directed_edge_unique hn _ _ _ side mid
    exact ⟨⟨b,rim_mark S hi R k b (eq.trans hb.symm)⟩,hb.symm⟩
  choose p ph using choose
  have inj : Function.Injective p := by
    intro j k eq
    have F : A.middleFace s j=A.middleFace s k := (ph j).trans
      ((congrArg (fun u : M S C => S.face u.val) eq).trans (ph k).symm)
    have E := A.middle_injective hQ (show A.middleFace (⟨s,j⟩ : Steps A).1 (⟨s,j⟩ : Steps A).2=
      A.middleFace (⟨s,k⟩ : Steps A).1 (⟨s,k⟩ : Steps A).2 from F)
    exact eq_of_heq (Sigma.mk.inj_iff.mp E).2
  simpa [M] using Fintype.card_le_of_injective _ inj

end
end DiskCovering.N28.Lower.Minimality.FiveStar.Shallow16
