module

public import DiskCovering.N25.Lower.B15.K9.Exterior.CanonicalWord
public import DiskCovering.N25.Lower.B15.K9.Exterior.EndpointCaps
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Catalog
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
meta import DiskCovering.N25.Lower.B15.K9.Exterior.CanonicalWord
meta import DiskCovering.N25.Lower.B15.K9.Exterior.EndpointCaps
meta import DiskCovering.N25.Lower.B16.EdgeEnvelope.Catalog

@[expose] public section

/-! Seven distinct incident faces of the actual hub supply a perimeter
constraint. Its six one-step edges keep their original OSS prices. -/
namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubLengths
open DiskCovering.Geometry.Basic (length length_nonneg length_vsub_swap vsub)
open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.N25.Lower.Geometry.SupportCapacityGeometry DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators
noncomputable section

def ring : Fin 7 → Fin 9 := ![0,3,4,5,6,7,8]
def next (i : Fin 7) : Fin 7 := finRotate 7 i

private theorem distinct : Function.Injective (fun i=>({ring i,ring (next i)}:Finset (Fin 9))) := by decide +kernel

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (m : DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.Map)
local notation "U" => Residual.Capacity.upper

abbrev site (j : Fin 9) := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.shell C D P (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m j)
def x (k : Fin 7) : ℝ :=
  edgeLength (C.center (site C D P m (ring k))) (C.center (site C D P m (ring (next k))))/(2*U)

def Present : Prop := ∀k : Fin 7,∃f : VoronoiFace C.center,
  f.val={C.originSite.val,site C D P m (ring k),site C D P m (ring (next k))}

private theorem inj : Function.Injective (site C D P m) :=
  (Core.NineCore.Actual.shellLabel_injective C D P).comp (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWord.rim_injective m)

private theorem off (i : Fin 9) : site C D P m i≠C.originSite.val := by
  rw [←Core.NineCore.Actual.label_hub C D P]
  change Core.NineCore.Actual.shellLabel C D P (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m i)≠Core.NineCore.Actual.label C D P 9
  rw [←Core.NineCore.Actual.label_shell]
  apply (Core.NineCore.Actual.label C D P).injective.ne
  intro h
  have eqn := congrArg Fin.val h
  have := (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m i).isLt
  change (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Relabel.rim m i).val=9 at eqn
  omega

theorem x_box (z : Present C D P m) (k : Fin 7) : x C D P m k∈Set.Icc (0:ℝ) 1 := by
  obtain ⟨f,h⟩ := z k
  have a := (DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod f) (Classification.CapacityGeometry.cover_upper C) C.general_position.no_three
    (show site C D P m (ring k)∈f.val by rw [h]; simp)
  have b := (DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod f) (Classification.CapacityGeometry.cover_upper C) C.general_position.no_three
    (show site C D P m (ring (next k))∈f.val by rw [h]; simp)
  exact ⟨div_nonneg (length_nonneg _) (by linarith [Residual.Capacity.upper_pos] : 0≤2*U),
    (div_le_one (by linarith [Residual.Capacity.upper_pos] : 0<2*U)).mpr (edgeLength_le_of_common_disk Residual.Capacity.upper_pos.le a b)⟩

private theorem perimeter_of_incident (f : Fin 7 → IncidentFace C.center C.originSite.val)
    (different : Function.Injective f) :
    (∑k,oppositeLength (f k)/(2*U)) ≤ 7 * Real.sin (2*Real.pi/7) := by
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.image f))
    (fun (v : IncidentFace C.center C.originSite.val) _ _ => (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc (ray₀ v) (ray₁ v)).1)
  rw [Finset.sum_image (fun i _ j _ e=>different e)] at sub
  have paid : (∑k,faceAngle (f k))≤2*Real.pi := sub.trans (angle_budget C.normalizedCover C.originSite.val)
  let a := 2*Real.pi/7
  have dom : a∈Set.Icc (0:ℝ) Real.pi := ⟨by positivity,by dsimp [a]; linarith [Real.pi_pos]⟩
  have pos : 0≤Real.cos a := Real.cos_nonneg_of_mem_Icc
    ⟨by dsimp [a]; linarith [Real.pi_pos],by dsimp [a]; linarith [Real.pi_pos]⟩
  have term (i : Fin 7) : oppositeLength (f i)/(2*U)≤Real.sin a+Real.cos a*(faceAngle (f i)-a) :=
    (chord_ratio_le_sine C.normalizedCover Residual.Capacity.upper_pos
      (C.radius_lt.trans Residual.Capacity.actual_radius_lt_upper).le (f i)).trans
      (DiskCovering.Geometry.Wheel.FiniteWheelArea.sin_le_tangent dom (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc (ray₀ (f i)) (ray₁ (f i))))
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>term i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib] at total
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at total
  have cost := mul_nonpos_of_nonneg_of_nonpos pos (show (∑i,faceAngle (f i))-7*a≤0 by dsimp [a]; linarith only [paid])
  linarith only [total,cost]

private theorem seven_sine : Real.sin (2*Real.pi/7)≤391/500 := by
  have check : Exact.Interval.HighPrecisionTrig.checkSinPi (2/7) ⟨781/1000,391/500⟩=true := by native_decide
  have h := (Exact.Interval.HighPrecisionTrig.checkSinPi_sound check).2
  norm_num at h
  convert h using 1; congr 1; ring

theorem perimeter (z : Present C D P m) : (∑k,x C D P m k)≤7*(391/500) := by
  classical
  let f := fun k=>Classical.choose (z k)
  have shape (k : Fin 7) : (f k).val={C.originSite.val,site C D P m (ring k),site C D P m (ring (next k))} :=
    Classical.choose_spec (z k)
  let g (k : Fin 7) : IncidentFace C.center C.originSite.val := ⟨f k,by rw [shape]; simp⟩
  have same : Function.Injective g := by
    intro i j e
    have he : (f i).val=(f j).val := congrArg (fun u : IncidentFace C.center C.originSite.val=>u.val.val) e
    rw [shape,shape] at he
    apply distinct
    ext t
    have ht := Finset.ext_iff.mp he (site C D P m t)
    simpa only [Finset.mem_insert,Finset.mem_singleton,off C D P m t,false_or,(inj C D P m).eq_iff] using ht
  have len (i : Fin 7) : oppositeLength (g i)/(2*U)=x C D P m i := by
    have ep (v : Fin 2) : other (g i) v=site C D P m (ring i) ∨ other (g i) v=site C D P m (ring (next i)) := by
      have h := other_mem (g i) v
      change _∈(f i).val at h
      rw [shape] at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      exact h.resolve_left (other_ne (g i) v)
    have neq := other_distinct (g i)
    change length (vsub (C.center (other (g i) 0)) (C.center (other (g i) 1)))/(2*U)=_
    obtain a|a := ep 0 <;> obtain b|b := ep 1
    · exact (neq (a.trans b.symm)).elim
    · rw [a,b]; rfl
    · rw [a,b,length_vsub_swap]; rfl
    · exact (neq (a.trans b.symm)).elim
  have h := perimeter_of_incident C g same
  simp only [len] at h
  exact h.trans (mul_le_mul_of_nonneg_left seven_sine (by norm_num))

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.HubLengths
