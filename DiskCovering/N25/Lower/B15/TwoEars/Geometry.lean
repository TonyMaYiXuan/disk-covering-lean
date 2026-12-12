module

public import DiskCovering.N25.Lower.Classification.BoundarySteps
public import DiskCovering.N25.Lower.B15.OwnerChord.Actual
public import DiskCovering.N25.Lower.B15.TwoEars.Model

@[expose] public section

namespace DiskCovering.N25.Lower.B15.TwoEars
open Root (radius_lt_quarter radius_lt_upper)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq sqNorm vsub)

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open DiskCovering.N25.Lower.B15.OwnerChord (I V O Z R2 faceCap order)
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15) (a : Fin C.boundary.count)

def disk (i : I) : Fin C.m := C.boundary.owner (order C hB a i)
def owner (i : I) : Point := C.center (disk C hB a i)
def switched (i : I) : Point := C.boundary.switch (order C hB a i)
def weight (i : I) : ℝ := (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap C.boundary) (order C hB a i)
def Skip (i : I) : Prop := VoronoiAdjacent C.center (disk C hB a i) (disk C hB a (i+2))

theorem disk_injective : Function.Injective (disk C hB a) := by
  intro i j he
  have ho := C.boundary.owner_injective he
  have h : Fin.cast hB a+i=Fin.cast hB a+j :=
    Fin.ext (congrArg (Fin.val : Fin C.boundary.count → ℕ) ho)
  exact add_left_cancel h

theorem step_edge (i : I) : VoronoiAdjacent C.center (disk C hB a i) (disk C hB a (i+1)) := by
  rw [disk,disk,DiskCovering.N25.Lower.B15.OwnerChord.successor]
  exact C.boundary_step_adjacent _

include C in
theorem square : ρ^2≤(R2:ℝ) := by
  have rr : ρ≤239147/1000000 :=
    C.radius_lt.le.trans (radius_lt_upper.le.trans (by norm_num))
  calc
    ρ^2≤(239147/1000000:ℝ)^2 := by simpa only [pow_two] using mul_self_le_mul_self C.cover.1 rr
    _ = _ := by norm_num [R2,Classification.B14Budget.radiusSq]

include C in
theorem cap : 3*Real.sqrt 3/4*ρ^2≤(faceCap:ℝ) := by
  have hs : Real.sqrt 3≤17321/10000 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)]
  calc
    _ ≤ (3*(17321/10000)/4 : ℝ)*(R2:ℝ) := by gcongr; exact square C
    _ = _ := by norm_num [faceCap,Classification.B14Budget.faceCap]

theorem skip_bound {i : I} (e : Skip C hB a i) :
    sqDist (owner C hB a i) (owner C hB a (i+2))≤4*(R2:ℝ) := by
  have len := DiskCovering.Geometry.Radial.BoundaryPathSpan.edge_length C.cover e
  have ds := mul_self_le_mul_self (length_nonneg _) len
  have ls := length_sq (vsub (owner C hB a i) (owner C hB a (i+2)))
  change length (vsub (owner C hB a i) (owner C hB a (i+2)))≤2*ρ at len
  change length (vsub (owner C hB a i) (owner C hB a (i+2))) *
    length (vsub (owner C hB a i) (owner C hB a (i+2))) ≤ _ at ds
  change sqNorm (vsub (owner C hB a i) (owner C hB a (i+2))) ≤ 4 * (R2 : ℝ)
  nlinarith only [ds,ls,square C]

def face (i : I) (e : Skip C hB a i) : VoronoiFace C.center :=
  ⟨{disk C hB a i,disk C hB a (i+1),disk C hB a (i+2)},
   DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces C.normalizedCover C.private_points
     (step_edge C hB a i) (by simpa only [show (i+1)+1=i+2 by abel] using step_edge C hB a (i+1)) e.symm⟩

theorem area_face (i : I) (e : Skip C hB a i) :
    Classification.B14FaceBudget.faceArea C (face C hB a i e) =
      Classification.B14FaceBudget.triple (owner C hB a i) (owner C hB a (i+1)) (owner C hB a (i+2)) := by
  let f := face C hB a i e
  have ij : disk C hB a i≠disk C hB a (i+1) := (step_edge C hB a i).1
  have ik : disk C hB a i≠disk C hB a (i+2) := e.1
  have jk : disk C hB a (i+1)≠disk C hB a (i+2) := by
    have t := (step_edge C hB a (i+1)).1
    simpa only [show (i+1)+1=i+2 by abel] using t
  have hi : disk C hB a i∈f.val := by simp [f,face]
  have hj : disk C hB a (i+1)∈f.val := by simp [f,face]
  have hk : disk C hB a (i+2)∈f.val := by simp [f,face]
  have hpos := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_third_left C.boundary C.normalizedCover
    (C.radius_lt.trans (radius_lt_quarter.trans (by norm_num))) (order C hB a i) f hi
    (by simpa only [disk,DiskCovering.N25.Lower.B15.OwnerChord.successor] using hj) hk ik.symm
    (by simpa only [disk,DiskCovering.N25.Lower.B15.OwnerChord.successor] using jk.symm)
  exact Classification.B14FaceBudget.named C f ij ik jk hi hj hk (by simpa only [disk,owner,DiskCovering.N25.Lower.B15.OwnerChord.successor] using hpos)

theorem distinct {d : I} (lo : 0<d.val) (hi : d.val≤7)
    (e₀ : Skip C hB a 0) (e₁ : Skip C hB a d) : face C hB a 0 e₀≠face C hB a d e₁ := by
  have numeric : ∀ j : I, 0<j.val → j.val≤7 → (0:I)≠j ∧ (0:I)≠j+1 ∧ (0:I)≠j+2 := by decide +kernel
  have neq := numeric d lo hi
  intro eqn
  have h : disk C hB a 0∈(face C hB a 0 e₀).val := by simp [face]
  rw [eqn] at h
  simp only [face,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h | h | h
  · exact neq.1 (disk_injective C hB a h)
  · exact neq.2.1 (disk_injective C hB a h)
  · exact neq.2.2 (disk_injective C hB a h)

theorem adjacent (e₀ : Skip C hB a 0) (e₁ : Skip C hB a 1) : False := by
  have hr : ρ < 1/2 := C.radius_lt.trans (radius_lt_quarter.trans (by norm_num))
  let f := face C hB a 0 e₀
  let g := face C hB a 1 e₁
  have vote (v : VoronoiFace C.center) (ha : disk C hB a 1∈v.val) (hb : disk C hB a 2∈v.val) :=
    DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed C.boundary C.normalizedCover hr (order C hB a 1) v ha
      (by simpa only [disk,←DiskCovering.N25.Lower.B15.OwnerChord.successor,show (1:I)+1=2 from rfl] using hb)
  have h₁ := vote f (by simp [f,face]) (by simp [f,face])
  have h₂ := vote g (by simp [g,face]) (by simp [g,face,show (1:I)+1=2 from rfl])
  exact distinct C hB a (by decide) (by decide) e₀ e₁ (directed_edge_unique C.normalizedCover f g _ h₁ h₂)

theorem stripped {d : I} (lo : 0<d.val) (hi : d.val≤7)
    (e₀ : Skip C hB a 0) (e₁ : Skip C hB a d) :
    DiskCovering.Energy.Analytic.CircleAnchorArea.area (fun i : I => i+1) (owner C hB a) -
      Classification.B14FaceBudget.faceArea C (face C hB a 0 e₀) -
      Classification.B14FaceBudget.faceArea C (face C hB a d e₁) ≤ 31*(faceCap:ℝ) := by
  let f := face C hB a 0 e₀
  let g := face C hB a d e₁
  let A := Classification.B14FaceBudget.faceArea C
  let s := (Finset.univ : Finset (VoronoiFace C.center)).erase f
  have memg : g∈s := Finset.mem_erase.mpr ⟨(distinct C hB a lo hi e₀ e₁).symm,Finset.mem_univ _⟩
  have count := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.face_count C.boundary C.normalizedCover
    (C.radius_lt.trans (radius_lt_quarter.trans (by norm_num)))
  have maxCount : (voronoiFaces C.center).card ≤ 33 := by have := C.within_budget; omega
  have first : (Finset.univ : Finset (VoronoiFace C.center)).card=(voronoiFaces C.center).card := by
    simp [VoronoiFace]
  have card : (s.erase g).card≤31 := by
    rw [Finset.card_erase_of_mem memg]
    dsimp only [s]
    rw [Finset.card_erase_of_mem (Finset.mem_univ f),first]
    omega
  have budget : ∀t : VoronoiFace C.center, A t≤(faceCap:ℝ) := by
    intro t
    dsimp only [A,Classification.B14FaceBudget.faceArea]
    linarith only [Classification.B14Exclusion.directed_face_area_upper C t,cap C]
  have remain := Finset.sum_le_sum (s:=s.erase g) (fun t _ => budget t)
  simp only [Finset.sum_const,nsmul_eq_mul] at remain
  have total : (∑ t,A t)=DiskCovering.Energy.Analytic.CircleAnchorArea.area (fun i : I => i+1) (owner C hB a) := by
    rw [Classification.B14FaceBudget.sum_all]
    dsimp only [DiskCovering.Energy.Analytic.CircleAnchorArea.area,owner,disk]
    simp_rw [DiskCovering.N25.Lower.B15.OwnerChord.successor]
    congr 1
    exact (DiskCovering.N25.Lower.B15.OwnerChord.reindex C hB a _).symm
  have part₀ := Finset.sum_erase_add Finset.univ A (Finset.mem_univ f)
  have part₁ := Finset.sum_erase_add s A memg
  have scale := mul_le_mul_of_nonneg_right (show ((s.erase g).card:ℝ)≤31 by exact_mod_cast card)
    (show (0:ℝ)≤faceCap by norm_num [faceCap,Classification.B14Budget.faceCap,Classification.B14Budget.radiusSq])
  change (∑ t∈s,A t)+A f=∑ t,A t at part₀
  change _ - A f - A g ≤ _
  linarith only [part₀,part₁,total,remain,scale]

end
end DiskCovering.N25.Lower.B15.TwoEars
