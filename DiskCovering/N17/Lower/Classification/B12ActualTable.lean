module

public import DiskCovering.N17.Lower.Classification.B12WordParameter
public import DiskCovering.N17.Lower.Classification.DirectTableRows
public import DiskCovering.N17.Lower.Classification.MixedKernelAlignment
public import DiskCovering.N17.Lower.Classification.ActualTableRealization

@[expose] public section

/-! Complete actual B12 face-table extraction.

The selected core pivot cuts the entire actual mixed collar, not merely
the five inner labels.  Every ear, BBI, BII and III row is assigned an
original face of the same cover.  Its actual circumcenter is subsequently
used by `ActualTable.toDirect`; no independent Gram realization is chosen.
-/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.N17.Lower.Geometry.FiniteIndexList
open DiskCovering.N17.Lower.Classification.DirectCertificate DiskCovering.N17.Lower.Classification.DirectTableRows
open scoped Classical

noncomputable section

namespace B12Word
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} {G : PreparedCover ρ} {S : SupportedCycle G}
  (R : G.ActiveOuterRing) (hB : G.boundary.count=12)
  {N : S.NormalizedMixedWord (DiskCovering.N17.Lower.Classification.PreparedCover.ActiveOuterRing.toRingData G R hB)}
  (D : N.Reindexed)

theorem prefix_binding (i : ℕ) (hi : i≤5) :
    «prefix» (parameter R hB D) i=D.word.fanPrefix i :=
  D.word.fanList_take_sum i (by rw [inner_length R hB D]; exact hi)

theorem fan_binding (i : ℕ) (hi : i<5) :
    ((parameter R hB D).fan[i]?).getD 0=
      D.word.fan ⟨i,by rw [inner_length R hB D]; exact hi⟩ :=
  D.word.fanList_get i (by rw [inner_length R hB D]; exact hi)

theorem site_cast_inner (i : Fin 5) :
    site R hB D (12+i.val)=D.innerSite ((finCongr (inner_length R hB D)).symm i) :=
  site_inner R hB D ((finCongr (inner_length R hB D)).symm i)

def CoreRealized : Prop := ∀ k : Fin 3,∃ f : G.Face,
  f.val=(DiskCovering.N17.Lower.Classification.KernelWordIndices.fan5 k).image
    (fun i => D.innerSite ((finCongr (inner_length R hB D)).symm i))

theorem ear_row_realized {e : ℕ} (he : e∈(parameter R hB D).ears) :
    ∃ f : G.Face,∀ v∈faceVertices (rowFace (parameter R hB D) (.ear e)),
      site R hB D v∈f.val := by
  let p := parameter R hB D
  obtain ⟨he0,heE⟩ := DiskCovering.N17.Lower.Geometry.FiniteIndexList.mem_indices.mp he
  have ha : active p e<12 := active_lt R hB D e he0
  have hm : active p e+1<12 := ear_middle_lt R hB D he
  have hc : active p ((e+1)%R.count)<12 :=
    active_lt R hB D _ (Nat.mod_lt _ R.count_pos)
  obtain ⟨f,hf⟩ := G.ear_face_exists hB _ (actual_ear R hB D he)
  refine ⟨f,?_⟩
  intro v hv
  have hrow : rowFace p (.ear e)=
      sortedFace (active p e) (active p e+1) (active p ((e+1)%R.count)) := by
    simp only [rowFace,activeCount,show p.fan.sum = R.count from parameter_fan_sum R hB D]
  rw [hrow] at hv
  rcases (sorted_members (by omega) (by omega) (by omega)).mp hv with rfl | rfl | rfl
  · rw [site_outer R hB D _ ha,hf]
    simp [p]
  · rw [site_outer R hB D _ hm,ear_middle_owner R hB D he,hf]
    simp
  · rw [site_outer R hB D _ hc,ear_right_owner R hB D he,hf]
    simp

theorem bbi_row_realized {i h : ℕ} (hi : i<5)
    (hh : h<((parameter R hB D).fan[i]?).getD 0) :
    ∃ f : G.Face,∀ v∈faceVertices (rowFace (parameter R hB D) (.bbi i h)),
      site R hB D v∈f.val := by
  let p := parameter R hB D
  let j : Fin S.cycle.length := ⟨i,by rw [inner_length R hB D]; exact hi⟩
  have hh' : h<D.word.fan j := by rwa [fan_binding R hB D i hi] at hh
  let a := active p ((«prefix» p i+h)%R.count)
  let b := active p ((«prefix» p i+h+1)%R.count)
  have ha : a<12 := active_lt R hB D _ (Nat.mod_lt _ R.count_pos)
  have hb : b<12 := active_lt R hB D _ (Nat.mod_lt _ R.count_pos)
  have hc : 12+i<17 := by omega
  let f := (D.face (D.word.runIndex j h hh'.le)).val
  have hpa : site R hB D a=D.outerSite (D.word.fanPrefix j.val+h) := by
    rw [site_active,prefix_binding R hB D i hi.le]
  have hpb : site R hB D b=D.outerSite (D.word.fanPrefix j.val+h+1) := by
    rw [site_active,prefix_binding R hB D i hi.le]
  have hpc : site R hB D (12+i)=D.innerSite j := site_inner R hB D j
  refine ⟨f,?_⟩
  intro v hv
  have hrow : rowFace p (.bbi i h)=sortedFace a b (12+i) := by
    simp only [rowFace,activeCount,show p.fan.sum = R.count from parameter_fan_sum R hB D,a,b]
  rw [hrow] at hv
  rw [D.bbi_face j h hh']
  rcases (sorted_members (by omega) (by omega) hc).mp hv with rfl | rfl | rfl
  · rw [hpa]; simp
  · rw [hpb]; simp
  · rw [hpc]; simp

theorem bii_row_realized {i : ℕ} (hi : i<5) :
    ∃ f : G.Face,∀ v∈faceVertices (rowFace (parameter R hB D) (.bii i)),
      site R hB D v∈f.val := by
  let p := parameter R hB D
  let j : Fin S.cycle.length := ⟨i,by rw [inner_length R hB D]; exact hi⟩
  have hguard : guard p i=active p ((«prefix» p (i+1))%R.count) := by
    simp only [DiskCovering.N17.Lower.Classification.DirectCertificate.guard,Nat.mod_eq_of_lt hi,activeCount,
      show p.fan.sum = R.count from parameter_fan_sum R hB D]
  have hg : guard p i<12 := by
    rw [hguard]
    exact active_lt R hB D _ (Nat.mod_lt _ R.count_pos)
  have hi' : 12+i<17 := by omega
  have hn : 12+(i+1)%5<17 := by have h:=Nat.mod_lt (i+1) (by norm_num : 0<5); omega
  have hsiteg : site R hB D (guard p i)=D.outerSite (D.word.fanPrefix (j.val+1)) := by
    rw [hguard,site_active,prefix_binding R hB D (i+1) (by omega)]
  have hsitei : site R hB D (12+i)=D.innerSite j := site_inner R hB D j
  have hsiten : site R hB D (12+(i+1)%5)=D.innerSite (finRotate S.cycle.length j) := by
    have he : (finRotate S.cycle.length j).val=(i+1)%5 := by
      simp only [finRotate_val]
      change (i+1)%S.cycle.length=(i+1)%5
      rw [inner_length R hB D]
    rw [← he,site_inner]
  refine ⟨(D.face (D.word.lastIndex j)).val,?_⟩
  intro v hv
  change v∈faceVertices (sortedFace (guard p i) (12+i) (12+(i+1)%5)) at hv
  rw [D.bii_face j]
  rcases (sorted_members (by omega) hi' hn).mp hv with rfl | rfl | rfl
  · rw [hsiteg]; simp
  · rw [hsitei]; simp
  · rw [hsiten]; simp

theorem core_row_realized (hcore : CoreRealized R hB D) {i : ℕ} (hi : i<3) :
    ∃ f : G.Face,∀ v∈faceVertices (rowFace (parameter R hB D) (.core i)),
      site R hB D v∈f.val := by
  obtain ⟨f,hf⟩ := hcore ⟨i,hi⟩
  have hface : f.val={site R hB D 12,site R hB D (13+i),site R hB D (14+i)} := by
    rw [hf]
    simp only [DiskCovering.N17.Lower.Classification.KernelWordIndices.fan5,Finset.image_insert,Finset.image_singleton]
    rw [show (12:ℕ)=12+(0:Fin 5).val by rfl,site_cast_inner R hB D 0,
      show 13+i=12+(⟨i+1,by omega⟩ : Fin 5).val by
        change 13 + i = 12 + (i + 1)
        omega,
      site_cast_inner R hB D ⟨i+1,by omega⟩,
      show 14+i=12+(⟨i+2,by omega⟩ : Fin 5).val by
        change 14 + i = 12 + (i + 2)
        omega,
      site_cast_inner R hB D ⟨i+2,by omega⟩]
  refine ⟨f,?_⟩
  intro v hv
  change v∈faceVertices (sortedFace 12 (13+i) (14+i)) at hv
  rw [hface]
  rcases (sorted_members (by norm_num) (by omega) (by omega)).mp hv with rfl | rfl | rfl
    <;> simp

theorem row_realized (hcore : CoreRealized R hB D) (r : DiskCovering.N17.Lower.Classification.DirectTableRows.Row)
    (hr : r∈rows (parameter R hB D)) :
    ∃ f : G.Face,∀ v∈faceVertices (rowFace (parameter R hB D) r),site R hB D v∈f.val := by
  simp only [rows,List.mem_append,List.mem_map,List.mem_flatMap] at hr
  rcases hr with (⟨e,he,rfl⟩ | ⟨i,hi,hr⟩) | ⟨i,hi,rfl⟩
  · exact ear_row_realized R hB D he
  · rcases hr with ⟨h,hh,rfl⟩ | hr
    · exact bbi_row_realized R hB D (List.mem_range.mp hi) (List.mem_range.mp hh)
    · have he : r=Row.bii i := List.mem_singleton.mp hr
      subst r
      exact bii_row_realized R hB D (List.mem_range.mp hi)
  · exact core_row_realized R hB D hcore (List.mem_range.mp hi)

/-- The physical site assignment is a bijective relabelling, including
all five inner sites.  In particular the modulo in `innerIndex` is never
used to identify two in-range certificate labels. -/
theorem actual_site_injective :
    Function.Injective (fun v : Fin 17 => site R hB D v.val) := by
  let o : Fin G.boundary.count → Fin 17 := fun i =>
    G.boundary.owner (DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.owner (start R hB D) i.val)
  have hsize : G.boundary.count + S.cycle.length = 17 := by
    rw [hB,inner_length R hB D]
  apply DiskCovering.N17.Lower.Geometry.FinitePartitionRelabel.injective_of_blocks hsize
    (fun v : Fin 17 => site R hB D v.val) o D.innerSite
  · exact G.boundary.owner_injective.comp (DiskCovering.N17.Lower.Geometry.FiniteBoundaryShift.owner_injective _)
  · exact D.innerSite_injective
  · intro i j he
    have hj : G.InnerSite (D.innerSite j) := S.vertex_inner (D.innerLabel j)
    apply G.outer_owner_not_inner (DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.owner (start R hB D) i.val)
    change G.boundary.owner (DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.owner (start R hB D) i.val) = D.innerSite j at he
    rw [← he] at hj
    exact hj
  · intro i
    exact site_outer R hB D i.val (by simpa only [hB] using i.isLt)
  · intro j
    simpa only [hB] using site_inner R hB D j

/-- Select the original witness for every row in the exact sorted source
face table.  All center labels and all rows use the same chosen cut. -/
def actualTable (hcore : CoreRealized R hB D) :
    G.ActualTable ((fullFaces (parameter R hB D)).map faceVertices) := by
  let p := parameter R hB D
  have hp : p∈DiskCovering.N17.Lower.Classification.ExpandedDomain.physicalDomain := parameter_mem R hB D
  have hrow (h : Fin ((fullFaces p).map faceVertices).length) :
      (∀ v∈((fullFaces p).map faceVertices)[h],v<17) ∧
      ∃ f : G.Face,∀ v∈((fullFaces p).map faceVertices)[h],site R hB D v∈f.val := by
    have hh : h.val<(fullFaces p).length := by simpa only [List.length_map] using h.isLt
    let f := (fullFaces p)[h.val]'hh
    have hmem : f∈fullFaces p := List.getElem_mem hh
    obtain ⟨hwell,r,hr,he⟩ := DiskCovering.N17.Lower.Classification.DirectTableRows.face_constructor hp hmem
    obtain ⟨g,hg⟩ := row_realized R hB D hcore r hr
    refine ⟨?_,g,?_⟩
    · intro v hv
      simp only [Fin.getElem_fin,List.getElem_map] at hv
      exact DiskCovering.N17.Lower.Classification.DirectTableRows.vertices_lt hwell hv
    · intro v hv
      apply hg v
      rw [he]
      simp only [Fin.getElem_fin,List.getElem_map] at hv
      exact hv
  exact {
    site := fun i => site R hB D i.val
    site_injective := actual_site_injective R hB D
    start := start R hB D
    outer_site := by
      intro i
      exact site_outer R hB D i.val (by simpa only [hB] using i.isLt)
    face := fun h => Classical.choose (hrow h).2
    face_members := by
      intro h v hv
      exact ⟨(hrow h).1 v hv,Classical.choose_spec (hrow h).2 v hv⟩ }

end B12Word

namespace PreparedCover
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} (G : PreparedCover ρ)

/-- An arbitrary actual B12 cover supplies a member of the complete
14,415 input domain and the exact original anchors/sites/face witnesses.
No symmetry, price inequality, or classification conclusion is an input. -/
theorem actual_b12_table (S : SupportedCycle G) (hB : G.boundary.count=12) :
    ∃ p : DiskCovering.N17.Lower.Classification.DirectCertificate.Parameter,p∈DiskCovering.N17.Lower.Classification.ExpandedDomain.physicalDomain ∧
      Nonempty (G.ActualTable ((fullFaces p).map faceVertices)) := by
  let zero : Fin S.cycle.length := ⟨0,by have := S.length_ge_three; omega⟩
  have hactive : G.ActiveOwner (S.support zero) :=
    G.inner_incident_face_outer_active hB (S.supportFace zero)
      ⟨S.cycle.vertex zero,S.first_mem zero,S.vertex_inner zero⟩
      (S.support zero) (S.owner_mem zero)
  let R := G.activeOuterRing hB (S.support zero) hactive
  let N := S.normalizedMixedWord (ActiveOuterRing.toRingData G R hB)
  have hi : S.cycle.length=5 := by
    have h := S.length_eq_inner
    change S.cycle.length=17-G.boundary.count at h
    simpa only [hB] using h
  obtain ⟨pivot,hfaces⟩ := N.pentagonal_kernel_aligned hi
  let D := N.atInnerPivot pivot
  have hcore : DiskCovering.N17.Lower.Classification.B12Word.CoreRealized R hB D := hfaces
  exact ⟨DiskCovering.N17.Lower.Classification.B12Word.parameter R hB D,DiskCovering.N17.Lower.Classification.B12Word.parameter_mem R hB D,
    ⟨DiskCovering.N17.Lower.Classification.B12Word.actualTable R hB D hcore⟩⟩

end PreparedCover

end
end DiskCovering.N17.Lower.Classification
