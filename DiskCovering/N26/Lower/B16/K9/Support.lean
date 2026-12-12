module

public import DiskCovering.N26.Lower.B16.K9.Physical
public import DiskCovering.N26.Lower.B16.Uniform.Uncapped
meta import DiskCovering.N26.Lower.B16.K9.Physical
meta import DiskCovering.N26.Lower.B16.Uniform.Uncapped

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Residual.B16Nine
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open Uniform.Residual.B16Uniform Uniform.Residual.B16Uniform.Census DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral DiskCovering.N26.Lower.Candidate
open Candidate.Response DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open scoped Classical BigOperators

def guards (p : Shell → Anchor) (i : Shell) : Finset Anchor := {p i,p (finRotate 9 i)}
def pins (p : Shell → Anchor) (i : Shell) : Finset Anchor :=
  (guards p i) ∪ (guards p i).image (finRotate 16).symm

def long (i j : Anchor) := 7≤(relative i j).val ∧ (relative i j).val≤9

private theorem sample_pair : DiskCovering.Exact.Interval.RationalTrig.checkSinTurn (31/200) (3/4) 1=true ∧
    DiskCovering.Exact.Interval.RationalTrig.checkSinTurn (39/200) (94/100) 1=true := by native_decide

private theorem phase_bounds : ∀k : Anchor,
    (7≤k.val ∧ k.val≤9 → 31/100≤(arc k).1 ∧ (arc k).2≤1-31/100) ∧
    (k.val=8 → 39/100≤(arc k).1 ∧ (arc k).2≤1-39/100) := by native_decide

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (A : Frame D.center D.rho D.boundary) (s9 : A.rim.size=9)

def startOwner := A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (Fin.cast s9.symm 0))
def pinMap (hb : D.B=16) := arcOf D hb (startOwner A s9)
def position (hb : D.B=16) (i : Shell) : Anchor :=
  (pinMap A s9 hb).symm (A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (Fin.cast s9.symm i)))

def outerSite (hb : D.B=16) (j : Anchor) := D.boundary.owner (pinMap A s9 hb j)
def physicalSite (i : Shell) := A.rim.vertex (Fin.cast s9.symm i)
def actualPin (hb : D.B=16) (j : Anchor) := D.boundary.switch (pinMap A s9 hb j)

theorem position_zero (hb : D.B=16) : position A s9 hb 0=0 := by
  apply (pinMap A s9 hb).injective
  change (pinMap A s9 hb) ((pinMap A s9 hb).symm (startOwner A s9))=_
  rw [Equiv.apply_symm_apply]
  rfl

theorem pinMap_forward (hb : D.B=16) (j : Anchor) :
    pinMap A s9 hb (finRotate 16 j)=D.boundary.next (pinMap A s9 hb j) := arc_next _ _ _ _

private theorem sector_next (i : Shell) : Fin.cast s9.symm (finRotate 9 i)=finRotate A.rim.size (Fin.cast s9.symm i) :=
  DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate s9.symm i

theorem endpoint (hb : D.B=16) (i : Shell) {j : Anchor} (h : j∈guards (position A s9 hb) i) :
    ∃t : D.Face, outerSite A s9 hb j∈t.val ∧ physicalSite A s9 i∈t.val := by
  let k := Fin.cast s9.symm i
  rcases Finset.mem_insert.mp h with rfl|h
  · let p := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim k
    have eq : outerSite A s9 hb (position A s9 hb i)=A.rim.support p := by
      simp only [outerSite,position,Equiv.apply_symm_apply]; exact A.supportOwner_eq p
    exact ⟨A.rim.outsideFace p,by rw [eq,A.rim.outside_vertices]; simp,
      by rw [A.rim.outside_vertices,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous]; simp [physicalSite,k]⟩
  · obtain rfl := Finset.mem_singleton.mp h
    have eq : outerSite A s9 hb (position A s9 hb (finRotate 9 i))=A.rim.support k := by
      simp only [outerSite,position,Equiv.apply_symm_apply]
      rw [sector_next (A:=A) (s9:=s9) i,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply]
      exact A.supportOwner_eq k
    exact ⟨A.rim.outsideFace k,by rw [eq,A.rim.outside_vertices]; simp,
      by rw [A.rim.outside_vertices]; simp [physicalSite,k]⟩

theorem pin_by_face (hb : D.B=16) (i : Shell) (j k : Anchor) (ho : k=j ∨ k=finRotate 16 j)
    (f : D.Face) (fo : outerSite A s9 hb k∈f.val) (fs : physicalSite A s9 i∈f.val) :
    length (vsub (actualPin A s9 hb j) (D.center (physicalSite A s9 i)))≤3*D.rho := by
  have owners := D.boundary.switch_cells (pinMap A s9 hb j)
  have hit : VoronoiCell D.center (outerSite A s9 hb k) (actualPin A s9 hb j) := by
    rcases ho with rfl|rfl
    · exact owners.1
    · simpa only [outerSite,actualPin,pinMap_forward] using owners.2
  have short := length_le_radius_of_sqDist_le D.radius_nonneg (cell_distance_le D.covering hit)
  have chord := Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
    (D.witness_rods f fo) (D.witness_rods f fs)
  have h := length_vsub_triangle (actualPin A s9 hb j) (D.center (outerSite A s9 hb k)) (D.center (physicalSite A s9 i))
  change length (vsub _ _) ≤ 2*D.rho at chord
  linarith only [short,chord,h]

theorem near_pin (hb : D.B=16) (i : Shell) {j : Anchor} (hj : j∈pins (position A s9 hb) i) :
    length (vsub (actualPin A s9 hb j) (D.center (physicalSite A s9 i)))≤3*D.rho := by
  have guard : ∃k∈guards (position A s9 hb) i, k=j ∨ k=finRotate 16 j := by
    rcases Finset.mem_union.mp hj with h|h
    · exact ⟨j,h,Or.inl rfl⟩
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
      exact ⟨k,hk,Or.inr ((finRotate 16).apply_symm_apply k).symm⟩
  obtain ⟨k,hk,ho⟩ := guard
  obtain ⟨f,fo,fs⟩ := endpoint A s9 hb i hk
  exact pin_by_face A s9 hb i j k ho f fo fs

private theorem distance_long {θ : Anchor → ℝ} (hθ : PhysicalGaps θ) (i j : Anchor)
    (h : long i j) (eight : Bool) (he : eight=true → (relative i j).val=8) :
    (if eight then 8 else 6)*workingUpper < length (vsub (unitAt (θ i)) (unitAt (θ j))) := by
  let t := turnBetween θ i j
  let p : ℚ := if eight then 39/100 else 31/100
  obtain ⟨interval,cosEq,_⟩ := physical_cut hθ i j
  have b : p≤(arc (relative i j)).1 ∧ (arc (relative i j)).2≤1-p := by
    cases eight
    · exact (phase_bounds _).1 h
    · exact (phase_bounds _).2 (he rfl)
  have lo : (p:ℝ)≤t := (Rat.cast_le.mpr b.1).trans interval.1
  have hi : t≤1-(p:ℝ) := interval.2.trans (by exact_mod_cast b.2)
  have p₀ : 0≤(p:ℝ) := by dsimp [p]; cases eight <;> norm_num
  have sine : Real.sin (Real.pi*p) ≤ Real.sin (Real.pi*t) := by
    by_cases left : t≤1/2
    · apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · nlinarith only [mul_nonneg Real.pi_pos.le p₀,Real.pi_pos]
      · nlinarith only [mul_le_mul_of_nonneg_left left Real.pi_pos.le]
      · exact mul_le_mul_of_nonneg_left lo Real.pi_pos.le
    · rw [show Real.pi*t=Real.pi-Real.pi*(1-t) by ring,Real.sin_pi_sub]
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · nlinarith only [mul_nonneg Real.pi_pos.le p₀,Real.pi_pos]
      · nlinarith only [mul_lt_mul_of_pos_left (lt_of_not_ge left) Real.pi_pos]
      · exact mul_le_mul_of_nonneg_left (by linarith only [hi]) Real.pi_pos.le
  have target : (if eight then 8 else 6)*workingUpper < 2*Real.sin (Real.pi*(p:ℝ)) := by
    cases eight
    · have sn : (3:ℝ)/4≤Real.sin (Real.pi*(31/100:ℝ)) := by
        have sineBound := (DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ sample_pair.1).1
        norm_num at sineBound
        rwa [show 2*Real.pi*(31/200:ℝ)=Real.pi*(31/100:ℝ) from by ring] at sineBound
      dsimp [p]
      norm_num [workingUpper] at sn ⊢
      linarith only [sn]
    · have sn : (94:ℝ)/100≤Real.sin (Real.pi*(39/100:ℝ)) := by
        have sineBound := (DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ sample_pair.2).1
        norm_num at sineBound
        rw [show 2*Real.pi*(39/200:ℝ)=Real.pi*(39/100:ℝ) from by ring] at sineBound
        norm_num
        exact sineBound
      dsimp [p]
      norm_num [workingUpper] at sn ⊢
      linarith only [sn]
  have sd := chord_arc (θ i) (θ j) cosEq
  have sq := length_sq (vsub (unitAt (θ i)) (unitAt (θ j)))
  change _=sqDist _ _ at sq
  have positive : 0 < 2*Real.sin (Real.pi*t) := by
    have a : 0 < (if eight then 8 else 6)*workingUpper := by cases eight <;> positivity
    linarith only [sine,target,a]
  have same : 2*Real.sin (Real.pi*t)=length (vsub (unitAt (θ i)) (unitAt (θ j))) := by
    nlinarith only [sq,sd,positive,length_nonneg (vsub (unitAt (θ i)) (unitAt (θ j)))]
  linarith only [sine,target,same]

theorem physical_pin (hb : D.B=16) (cap : R≤workingUpper) :
    ∃ θ, PhysicalGaps θ ∧ ∀j,actualPin A s9 hb j=unitAt (θ j) := by
  let T : RealizationOf D [] := {
    arc := pinMap A s9 hb
    forward := pinMap_forward A s9 hb
    label := fun v => D.boundary.owner (pinMap A s9 hb ⟨v.val%16,by omega⟩)
    outer := fun i => by simp [modCenter,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt (show i.val<26 by omega)]
    faces := fun _ h => False.elim (List.not_mem_nil h) }
  exact ordered T cap

theorem same_shell_cut_of_dist (hb : D.B=16) (cap : R≤workingUpper) (i : Shell) (a b : Anchor)
    (da : length (vsub (actualPin A s9 hb a) (D.center (physicalSite A s9 i)))≤3*D.rho)
    (db : length (vsub (actualPin A s9 hb b) (D.center (physicalSite A s9 i)))≤3*D.rho) : ¬long a b := by
  intro bad
  obtain ⟨θ,hθ,pts⟩ := physical_pin A s9 hb cap
  have strict := distance_long hθ a b bad false (by simp)
  rw [←pts,←pts] at strict
  rw [length_vsub_swap] at db
  have tri := length_vsub_triangle (actualPin A s9 hb a) (D.center (physicalSite A s9 i)) (actualPin A s9 hb b)
  dsimp at strict
  linarith only [strict,da,db,tri,D.rho_lt.trans_le cap]

theorem same_shell_cut (hb : D.B=16) (cap : R≤workingUpper) (i : Shell) (a b : Anchor)
    (ha : a∈pins (position A s9 hb) i) (hb' : b∈pins (position A s9 hb) i) : ¬long a b :=
  same_shell_cut_of_dist A s9 hb cap i a b (near_pin A s9 hb i ha) (near_pin A s9 hb i hb')

theorem two_shell_cut_of_dist (hb : D.B=16) (cap : R≤workingUpper) (i j : Shell) (a b : Anchor)
    (da : length (vsub (actualPin A s9 hb a) (D.center (physicalSite A s9 i)))≤3*D.rho)
    (db : length (vsub (actualPin A s9 hb b) (D.center (physicalSite A s9 j)))≤3*D.rho)
    (ij : VoronoiAdjacent D.center (physicalSite A s9 i) (physicalSite A s9 j)) : (relative a b).val≠8 := by
  intro bad
  obtain ⟨θ,hθ,pts⟩ := physical_pin A s9 hb cap
  have strict := distance_long hθ a b (by unfold long; omega) true (fun _ => bad)
  rw [←pts,←pts] at strict
  rw [length_vsub_swap] at db
  obtain ⟨_,x,hx,hy⟩ := ij
  have center := Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
    (cell_distance_le D.covering hx) (cell_distance_le D.covering hy)
  change length (vsub _ _) ≤ 2*D.rho at center
  let s := D.center (physicalSite A s9 i)
  let t := D.center (physicalSite A s9 j)
  have t1 := length_vsub_triangle (actualPin A s9 hb a) s t
  have t2 := length_vsub_triangle (actualPin A s9 hb a) t (actualPin A s9 hb b)
  dsimp [s,t] at t1 t2
  dsimp at strict
  linarith only [strict,da,db,center,t1,t2,D.rho_lt.trans_le cap]

theorem two_shell_cut (hb : D.B=16) (cap : R≤workingUpper) (i j : Shell) (a b : Anchor)
    (ha : a∈pins (position A s9 hb) i) (hb' : b∈pins (position A s9 hb) j)
    (ij : VoronoiAdjacent D.center (physicalSite A s9 i) (physicalSite A s9 j)) :
    (relative a b).val≠8 :=
  two_shell_cut_of_dist A s9 hb cap i j a b (near_pin A s9 hb i ha) (near_pin A s9 hb j hb') ij

end
end DiskCovering.N26.Lower.B16.K9.Residual.B16Nine
