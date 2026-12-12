module

public import DiskCovering.N28.Lower.Classification.ActualWord
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.ExteriorBudget
public import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxBudget

@[expose] public section

namespace DiskCovering.N28.Lower.B18.FourFaceFan
open Root (upperRadius upperRadiusQ)
open Geometry.Circle (sqDist_scale)
open Geometry.Basic (cross dot length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm sqNorm_nonneg vsmul vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)

open Classification.ActualCentral Classification.OwnerJensen
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralPatchBoundary Geometry.CentralPatch.CentralPatchIncidence Geometry.CentralPatch.CentralRootBlock
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.Radial.BoundaryFaceOrientation
open Minimality.OwnerEdgeTax Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

variable {c : Fin 28 → Point} {r : ℝ} {C : BoundaryCycle c} (A : Frame c r C)

/-- The first four advancing faces of an actual shell star meet the same
shell center and five successive owners. The order is the original
positive order, so cutting these faces only inserts two real cut edges. -/
theorem original_faces (h18 : C.count = 18) (ho : IsEmpty (OwnerFace c))
    (i : Fin A.rim.size) (long : 4 ≤ A.advance i) :
    ∃ j : Fin C.count, ∃ f : Fin 4 ↪ VoronoiFace c,
      ∀ k : Fin 4, (f k).val =
        {C.owner (C.next^[k.val] j), C.owner (C.next^[k.val+1] j), A.rim.vertex i} := by
  have hQ := (A.saturated (by omega)).1
  let slot (k : Fin 4) : Fin (A.advance i) := ⟨k.val,by omega⟩
  let first := A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)
  let faces : Fin 4 ↪ VoronoiFace c := ⟨fun k => A.middleFace i (slot k),fun a b e => by
    have hm := A.middle_injective hQ (a₁ := ⟨i,slot a⟩) (a₂ := ⟨i,slot b⟩) e
    exact Fin.ext (congrArg (fun p : Σ i : Fin A.rim.size, Fin (A.advance i) => p.2.val) hm)⟩
  refine ⟨first,faces,fun k => ?_⟩
  have e : (faces k).val =
      {A.rim.vertex i,C.owner (A.ownerAt hQ i (slot k).castSucc),
        C.owner (A.ownerAt hQ i (slot k).succ)} := by
    rw [A.ownerAt_eq,A.ownerAt_eq]
    exact (A.star i).face_vertices _
  rw [e,A.ownerAt_iterate hQ ho,A.ownerAt_iterate hQ ho]
  change ({A.rim.vertex i,C.owner (C.next^[k.val] first),
      C.owner (C.next^[k.val+1] first)} : Finset (Fin 28)) = _
  ext x
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

private theorem boundaryTax_eq_zero_of_interior {a b : Fin 28}
    (ha : a ∉ unitBoundaryCells c ∨ b ∉ unitBoundaryCells c) :
    boundaryTax C upperRadius (a,b) = 0 := by
  apply ite_eq_right
  intro h
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  rcases ha with ha | hb
  · exact ha (C.owner_boundary j)
  · exact hb (C.owner_boundary (C.next j))

private theorem paid_original_face (hn : NormalizedCover c upperRadius) (hhalf : upperRadius < 1/2)
    (j : Fin C.count) (s : Fin 28) (hs : s ∉ unitBoundaryCells c)
    (f : VoronoiFace c) (hf : f.val = {C.owner j,C.owner (C.next j),s}) :
    paidFace C upperRadius f =
      edgePrice upperRadius (c (C.owner j)) (c (C.owner (C.next j))) +
      (cross (scaled upperRadius (c (C.owner (C.next j)))) (scaled upperRadius (c s)) +
        cross (scaled upperRadius (c s)) (scaled upperRadius (c (C.owner j))))/2 := by
  let a := C.owner j
  let b := C.owner (C.next j)
  let p (i : Fin 28) := scaled upperRadius (c i)
  have ha : s ≠ a := fun e => hs (e ▸ C.owner_boundary j)
  have hb : s ≠ b := fun e => hs (e ▸ C.owner_boundary (C.next j))
  have hdir := boundary_face_directed C hn hhalf j f (by rw [hf]; simp) (by rw [hf]; simp)
  have hreverse (e : Fin 28 × Fin 28) (he : e ∈ directedEdges (positiveTriangle f)) :
      boundaryTax C upperRadius e.swap = 0 := by
    apply ite_eq_right
    intro hz
    rw [← full_boundary_eq_outer C hn hhalf] at hz
    have hin : e ∈ allEdges Finset.univ (fun g : VoronoiFace c => directedEdges (positiveTriangle g)) :=
      Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,he⟩
    exact (Finset.mem_filter.mp hz).2 (by simpa using hin)
  have hfin : (∑ e ∈ directedEdges (positiveTriangle f), boundaryTax C upperRadius e) =
      tax (sqDist (p a) (p b)) := by
    rw [Finset.sum_eq_single (a,b)]
    · have hmem : (a,b) ∈ outerEdges C := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
      simp [boundaryTax,hmem,p]
    · rintro ⟨x,y⟩ hxy hnxy
      obtain ⟨_,_,hx,hy,hne,_,_,_⟩ := directed_edge_owners hn f hxy
      rw [hf] at hx hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
      rcases hx with hx | hx | rfl <;> rcases hy with hy | hy | rfl
      all_goals try { exact boundaryTax_eq_zero_of_interior (Or.inl hs) }
      all_goals try { exact boundaryTax_eq_zero_of_interior (Or.inr hs) }
      · exact (hne (hx.trans hy.symm)).elim
      · exact (hnxy (Prod.ext hx hy)).elim
      · exact (positive_no_reverse hn f hdir (by simpa only [hx,hy] using hxy)).elim
      · exact (hne (hx.trans hy.symm)).elim
    · exact fun bad => (bad hdir).elim
  have hcross := B16.LowDegree.ElevenShell.face_value_of_edge hn f hf ha hb hdir
  have scale_cross (x y : Fin 28) : cross (p x) (p y) =
      upperRadius⁻¹^2 * cross (c x) (c y) := by
    dsimp [p,scaled,vsmul,cross]
    ring
  change (∑ e ∈ directedEdges (positiveTriangle f),
      (cross (p e.1) (p e.2)/2 + boundaryTax C upperRadius e - boundaryTax C upperRadius e.swap)) =
      cross (p a) (p b)/2 + tax (sqDist (p a) (p b)) + (cross (p b) (p s)+cross (p s) (p a))/2
  have hz : (∑ e ∈ directedEdges (positiveTriangle f), boundaryTax C upperRadius e.swap) = 0 :=
    Finset.sum_eq_zero hreverse
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,hfin,hz,sub_zero,scale_cross]
  rw [← Finset.sum_div,← Finset.mul_sum,hcross]
  ring

include A in
/-- The payment of the fourteen untouched true owner edges and the two
actual cut edges is at most the full allowance of the remaining 32 faces.
The two cut edges run from the first owner through the shared shell site
to the fifth owner. -/
theorem outside_budget (hn : NormalizedCover c upperRadius) (h18 : C.count = 18)
    (ho : IsEmpty (OwnerFace c)) (i : Fin A.rim.size) (long : 4 ≤ A.advance i) :
    ∃ j : Fin C.count,
      let O := fun k : ℕ => scaled upperRadius (c (C.owner (C.next^[k] j)))
      let S := scaled upperRadius (c (A.rim.vertex i))
      (∑ k ∈ Finset.range 14,
        edgePrice upperRadius (c (C.owner (C.next^[k+4] j)))
          (c (C.owner (C.next^[k+4+1] j)))) +
        (cross (O 0) S + cross S (O 4))/2 ≤ 32*Minimality.OwnerEdgeTax.A ∧
      sqDist (O 0) S ≤ 4 ∧ sqDist (O 4) S ≤ 4 := by
  have hhalf : upperRadius < 1/2 := by norm_num [upperRadius,upperRadiusQ]
  have h0 : 0 < upperRadius := by norm_num [upperRadius,upperRadiusQ]
  let _ : NeZero C.count := ⟨by omega⟩
  obtain ⟨j,f,hf⟩ := original_faces A h18 ho i long
  refine ⟨j,?_⟩
  let O := fun k : ℕ => scaled upperRadius (c (C.owner (C.next^[k] j)))
  let S := scaled upperRadius (c (A.rim.vertex i))
  let P := fun k : ℕ => edgePrice upperRadius
    (c (C.owner (C.next^[k] j))) (c (C.owner (C.next^[k+1] j)))
  have rod (k : ℕ) (l : Fin 4) (hk : C.owner (C.next^[k] j) ∈ (f l).val) :
      sqDist (O k) S ≤ 4 := by
    let x := c (C.owner (C.next^[k] j))
    let s := c (A.rim.vertex i)
    let w := (f l).witness
    have lp := length_le_radius_of_sqDist_le h0.le
      (cell_distance_le hn.covering ((f l).witness_mem hn.no_three_collinear _ hk))
    have ls := length_le_radius_of_sqDist_le h0.le (cell_distance_le hn.covering
      ((f l).witness_mem hn.no_three_collinear (A.rim.vertex i) (by rw [hf l]; simp)))
    have hlen := length_vsub_triangle x w s
    have he := length_vsub_swap x w
    change length (vsub w x) ≤ upperRadius at lp
    change length (vsub w s) ≤ upperRadius at ls
    have hx : length (vsub x s) ≤ 2*upperRadius := by linarith only [lp,ls,hlen,he]
    have hdsq := pow_le_pow_left₀ (length_nonneg _) hx 2
    rw [length_sq] at hdsq
    change sqDist (scaled upperRadius x) (scaled upperRadius s) ≤ 4
    simp only [scaled,sqDist_scale]
    have e : sqNorm (vsub x s) = sqDist x s := by simp [sqNorm,vsub,sqDist]
    rw [e] at hdsq
    calc
      _ ≤ upperRadius⁻¹^2*(2*upperRadius)^2 := mul_le_mul_of_nonneg_left hdsq (sq_nonneg _)
      _ = 4 := by field_simp [h0.ne']; ring
  refine ⟨?_,rod 0 0 (by rw [hf 0]; simp),rod 4 3 (by
    rw [hf 3]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
  change (∑ k ∈ Finset.range 14, P (k+4)) +
    (cross (O 0) S + cross S (O 4))/2 ≤ _
  let cut := (Finset.univ : Finset (Fin 4)).map f
  have hfcount := face_count C hn hhalf
  have hcard : (Finset.univ : Finset (VoronoiFace c)).card = 36 := by
    have hc : (voronoiFaces c).card = 36 := by omega
    simpa using hc
  have hsubset : cut ⊆ Finset.univ := Finset.subset_univ _
  have hd : ((Finset.univ : Finset (VoronoiFace c)) \ cut).card = 32 := by
    rw [Finset.card_sdiff_of_subset hsubset,hcard]
    norm_num [cut]
  have budget : (∑ g ∈ (Finset.univ : Finset (VoronoiFace c)) \ cut,
      paidFace C upperRadius g) ≤ 32*Minimality.OwnerEdgeTax.A := by
    calc
      _ ≤ ∑ _g ∈ (Finset.univ : Finset (VoronoiFace c)) \ cut, Minimality.OwnerEdgeTax.A :=
        Finset.sum_le_sum (fun g _ => paidFace_le_of_count C hn h0 hhalf (Or.inr (Or.inr h18)) g)
      _ = _ := by rw [Finset.sum_const,hd,nsmul_eq_mul]; norm_num
  have hsplit := Finset.sum_sdiff (f := paidFace C upperRadius) hsubset
  rw [sum_paid C hn hhalf] at hsplit
  have sumCut : (∑ g ∈ cut, paidFace C upperRadius g) =
      (∑ k ∈ Finset.range 4, P k) + (cross (O 4) S + cross S (O 0))/2 := by
    have hS : A.rim.vertex i ∉ unitBoundaryCells c :=
      mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1)
    have localPaid (k : Fin 4) : paidFace C upperRadius (f k) =
        P k.val + (cross (O (k.val+1)) S + cross S (O k.val))/2 := by
      have : C.next (C.next^[k.val] j) = C.next^[k.val+1] j :=
        (Function.iterate_succ_apply' C.next k.val j).symm
      have e := paid_original_face hn hhalf (C.next^[k.val] j) (A.rim.vertex i) hS (f k)
        (by rw [this]; exact hf k)
      simpa only [this,P,O,S] using e
    unfold cut
    rw [Finset.sum_map]
    simp only [localPaid,Finset.sum_add_distrib]
    rw [Fin.sum_univ_eq_sum_range (f := fun k => P k)]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    dsimp only [cross]
    ring
  have next_eq (x : Fin C.count) : C.next x = finRotate C.count x :=
    Fin.ext (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val x).symm
  have cyc (x : Fin C.count) (k : ℕ) : C.next^[k] x = (finRotate C.count)^[k] x := by
    rw [show C.next = (finRotate C.count : Fin C.count → Fin C.count) from funext next_eq]
  have read (k : Fin C.count) : C.next^[k.val] j = Equiv.addLeft j k := by
    apply Fin.ext
    rw [cyc,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
    rfl
  have total : (∑ k : Fin C.count, edgePrice upperRadius (c (C.owner k)) (c (C.owner (C.next k)))) =
      ∑ k ∈ Finset.range 18, P k := by
    let w (k : Fin C.count) := edgePrice upperRadius (c (C.owner k)) (c (C.owner (C.next k)))
    have he : (∑ k : Fin C.count, P k.val) = ∑ k : Fin C.count, w k := by
      have hid (k : Fin C.count) : P k.val = w (Equiv.addLeft j k) := by
        rw [← read]
        exact congrArg (fun t => edgePrice upperRadius (c (C.owner (C.next^[k.val] j))) (c (C.owner t)))
          (Function.iterate_succ_apply' C.next k.val j)
      simp_rw [hid]
      exact Equiv.sum_comp (Equiv.addLeft j) w
    rw [Fin.sum_univ_eq_sum_range] at he
    exact he.symm.trans (congrArg (fun m => ∑ k ∈ Finset.range m, P k) h18)
  rw [sumCut,total,Finset.sum_range_add P 4 14] at hsplit
  simp only [Nat.add_comm 4] at hsplit
  dsimp only [cross] at hsplit ⊢
  linarith only [budget,hsplit]

/-- Exact signed area lower bound for the two cut edges through a common
point in the intersection of the two radius-two disks. -/
theorem cutArea_lower {a b s : Point} (ha : sqDist a s ≤ 4) (hb : sqDist b s ≤ 4) :
    let z := sqDist a b
    z ≤ 16 ∧ cross a b / 2 - Real.sqrt (z*(16-z))/4 ≤ (cross a s + cross s b)/2 := by
  let z := sqDist a b
  let midpoint : Point := ⟨(a.1+b.1)/2,(a.2+b.2)/2⟩
  let x := vsub b a
  let y := vsub s midpoint
  change z ≤ 16 ∧ _
  have hz : 0 ≤ z := by unfold z sqDist; positivity
  have hmid : sqDist a s + sqDist b s = 2*sqNorm y + z/2 := by
    dsimp [y,midpoint,z,sqNorm,sqDist,vsub]
    ring
  have hy : sqNorm y ≤ 4-z/4 := by linarith only [ha,hb,hmid]
  have hx : sqNorm x = z := by dsimp [x,z,vsub,sqDist,sqNorm]; ring
  have hz16 : z ≤ 16 := by linarith only [hy,sqNorm_nonneg y]
  refine ⟨hz16,?_⟩
  have hcross : cross y x^2 + dot y x^2 = sqNorm x * sqNorm y := by
    dsimp only [dot,cross,sqNorm]
    ring
  have hsqrt := Real.sq_sqrt (mul_nonneg hz (sub_nonneg.mpr hz16))
  have hh : (cross y x)^2 ≤ (Real.sqrt (z*(16-z))/2)^2 := by
    rw [hx] at hcross
    nlinarith only [hcross,sq_nonneg (dot y x),mul_le_mul_of_nonneg_left hy hz,hsqrt]
  have hdet := (abs_le_of_sq_le_sq' hh (by positivity)).1
  have hdiff : cross y x = cross a s + cross s b - cross a b := by
    dsimp [x,y,midpoint,vsub,cross]
    ring
  linarith only [hdet,hdiff]

def endpointCredit (p : Point) : ℝ := 4*max 0 ((62/5)/sqNorm p-1)

/-- Inverse squared radii make the two endpoint credits compatible with
the product of the radii in the chord formula. -/
theorem credits_lower {a b : Point} (ha : 0 < length a) (hb : 0 < length b) :
    8*max 0 ((62/5)/(length a*length b)-1) ≤ endpointCredit a + endpointCredit b := by
  have e : (length a)⁻¹*(length b)⁻¹ = (length a*length b)⁻¹ := by
    field_simp [ha.ne',hb.ne']
  have h : 2/(length a*length b) ≤ 1/sqNorm a + 1/sqNorm b := by
    rw [←length_sq,←length_sq,div_eq_mul_inv,←e]
    have ha' : 1 / length a^2 = (length a)⁻¹^2 := by field_simp [ha.ne']
    have hb' : 1 / length b^2 = (length b)⁻¹^2 := by field_simp [hb.ne']
    rw [ha',hb']
    nlinarith only [sq_nonneg ((length a)⁻¹-(length b)⁻¹)]
  by_cases hn : (62/5 : ℝ)/(length a*length b) ≤ 1
  · rw [max_eq_left (sub_nonpos.mpr hn),mul_zero]
    unfold endpointCredit
    positivity
  · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hn))]
    have one (p : Point) : 4*((62/5)/sqNorm p-1) ≤ endpointCredit p :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    have h₁ := one a
    have h₂ := one b
    simp only [div_eq_mul_inv,one_mul] at h h₁ h₂ ⊢
    rw [←e] at h ⊢
    norm_num at h₁ h₂ ⊢
    nlinarith only [h,h₁,h₂]

end
end DiskCovering.N28.Lower.B18.FourFaceFan
