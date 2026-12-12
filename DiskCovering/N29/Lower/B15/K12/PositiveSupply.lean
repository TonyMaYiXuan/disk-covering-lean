module

public import DiskCovering.N29.Lower.B15.K12.PositiveData
meta import DiskCovering.N29.Lower.B15.K12.PositiveData

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePositive
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (total)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm sqNorm_scale unitDisk_iff vsmul)
open Geometry.Radial (length_vsmul_nonneg sqDist_vsmul)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount Exact.Interval
open scoped Classical BigOperators
noncomputable section

theorem atlas : check 0 ⟨0,5⟩ cover0=true ∧ check 1 ⟨q-3,5⟩ cover1=true ∧
    check 2 ⟨q-3,5⟩ cover2=true := by native_decide

theorem shell_price {s t : ℝ} (physical : Admissible s t) (hi : s≤5)
    {g : ℕ} (g0 : 0<g) (g2 : g≤2) : mass s+(g:ℝ)*t≤(budget g:ℝ) := by
  have lo:=lower physical
  have live : Contains ⟨q-3,5⟩ s:=⟨by simpa using lo,by simpa using hi⟩
  have sp : 0≤s:=by norm_num [q] at lo;linarith only [lo]
  have one : g=1 ∨ g=2:=by omega
  rcases one with rfl|rfl
  · exact (sound 1 cover1 atlas.2.1 live sp (fun _=>physical)).le
  · exact (sound 2 cover2 atlas.2.2 live sp (fun _=>physical)).le

theorem deep_price {s : ℝ} (lo : 0≤s) (hi : s≤5) : mass s≤(budget 0:ℝ) := by
  have e:=sound 0 cover0 (t:=0) atlas.1 (show Contains ⟨0,5⟩ s from ⟨by simpa using lo,by simpa using hi⟩) lo (by simp)
  simpa using e.le

private theorem arc_range (R s : ℝ) : 0≤arc R s ∧ arc R s≤Real.pi := by
  unfold arc;split
  · split <;> simp [Real.pi_pos.le]
  · exact ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩

/-- One full test circle, with its exact zero-center alternatives. -/
theorem circle {ι : Type*} [Fintype ι] (Z : ι→Point) (R : ℝ) (rp : 0<R)
    (hits : ∀ p,sqNorm p=R^2 → ∃ i,sqDist p (Z i)≤1) :
    Real.pi≤∑ i,arc R (length (Z i)) := by
  let size:=fun i=>arc R (length (Z i))/Real.pi
  let phase:=fun i=>if length (Z i)=0 then (1/2:ℝ) else Geometry.CentralPatch.DiskRayCone.center (Z i)
  have dir (i) : phase i∈Set.Icc (0:ℝ) 1 := by
    dsimp only [phase];split
    · exact ⟨by norm_num,by norm_num⟩
    · exact Geometry.CentralPatch.DiskRayCone.center_mem _
  have sq (i) : size i∈Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (arc_range _ _).1 Real.pi_pos.le,(div_le_one Real.pi_pos).mpr (arc_range _ _).2⟩
  have total:=Geometry.FiniteComplex.FiniteCircularCaps.one_le_sum_widths phase size dir sq (by
    intro t ht
    let p:=vsmul R (boundaryPoint t)
    have hp : length p=R:=Geometry.CentralPatch.DiskRayCone.length_positive_ray rp t
    obtain ⟨i,inside⟩:=hits p (by rw [←length_sq,hp])
    refine ⟨i,?_⟩
    by_cases z : length (Z i)=0
    · have rr:=length_vsub_triangle p (Z i) (0,0)
      rw [length_vsub_zero,length_vsub_zero,hp,z,add_zero] at rr
      have within : R≤1:=rr.trans (length_le_radius_of_sqDist_le (by norm_num : 0≤(1:ℝ)) (by simpa using inside))
      refine ⟨0,?_⟩
      have angle : arc R 0=Real.pi := by simp [arc,within]
      simp only [phase, size, z, ite_true, angle, Int.cast_zero, sub_zero, div_self Real.pi_ne_zero]
      exact abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    · have non:=lt_of_le_of_ne (length_nonneg _) (Ne.symm z)
      simpa only [phase,size,arc,ite_eq_right z,Geometry.Circle.CircleDiskCapacity.width,one_pow] using
        Geometry.Circle.CircleDiskCapacity.disk_footprint rp non (by simpa only [one_pow] using inside : sqDist p (Z i)≤(1:ℝ)^2))
  have bill:=mul_le_mul_of_nonneg_right total Real.pi_pos.le
  simpa only [size,Finset.sum_mul,div_mul_cancel₀ _ Real.pi_ne_zero,one_mul] using bill

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem radii (M : CappedMinimum 29 n r d) (x : Fin n) : length (DiskCovering.N29.Lower.Classification.OriginalArea.p d x)≤5 := by
  have bound:=M.radial_wall x
  have le : length (d x)≤1:=by nlinarith only [bound,length_sq (d x),sq_nonneg r,sq_nonneg (length (d x)-1)]
  change length (vsmul (q:ℝ) (d x))≤5
  rw [length_vsmul_nonneg _ _ (by norm_num [q])]
  norm_num [q];linarith only [le]

/-- A covered target circle below the minimum radial support of every owner
must receive an entire circumference from the original nonowners. -/
theorem circle_supply (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (coarse : 10/49≤r)
    (all : Q∪positiveOwners d=Finset.univ) {R : ℝ} (rp : 0<R) (inner : R<(q:ℝ)-2) :
    Real.pi≤∑ x∈Q,arc R (length (DiskCovering.N29.Lower.Classification.OriginalArea.p d x)) := by
  let Z:=DiskCovering.N29.Lower.Classification.OriginalArea.p d
  have qp : (0:ℝ)<q:=by norm_num [q]
  have rin : R≤(q:ℝ):=by linarith only [inner]
  have covered (p : Point) (hp : sqNorm p=R^2) : ∃ x : Q,sqDist p (Z x.val)≤1 := by
    let y:=vsmul (1/(q:ℝ)) p
    have back : vsmul (q:ℝ) y=p:=by ext <;> dsimp [y,vsmul] <;> field_simp [qp.ne']
    have disk : inUnitDisk y:=by
      apply (unitDisk_iff _).mpr
      change sqNorm (vsmul _ p)≤1
      rw [sqNorm_scale,hp,←mul_pow,one_div_mul_eq_div]
      exact (pow_le_pow_left₀ (div_nonneg rp.le qp.le) ((div_le_one qp).mpr rin) 2).trans (by norm_num)
    obtain ⟨j,near⟩:=M.covering.2 y disk
    have leg : sqDist p (Z j)≤1:=by
      rw [←back];change sqDist (vsmul (q:ℝ) y) (vsmul (q:ℝ) (d j))≤1
      rw [sqDist_vsmul]
      exact (mul_le_mul_of_nonneg_left (near.trans (pow_le_pow_left₀ M.covering.1 cap 2)) (sq_nonneg _)).trans (by norm_num [q,Root.cap])
    have inQ : j∈Q:=by
      have member : j∈Q∪positiveOwners d:=all ▸ Finset.mem_univ j
      rcases Finset.mem_union.mp member with yes|owner
      · exact yes
      exfalso
      have low:=(DiskCovering.N29.Lower.Classification.AnnularPrice.original_radius M coarse cap owner).1
      change (DiskCovering.N29.Lower.Classification.AnnularPrice.owners.lo:ℝ)≤length (Z j) at low
      have plane : length p=R:=by nlinarith only [hp,length_sq p,length_nonneg p,rp,sq_nonneg (length p-R)]
      have triangle:=length_vsub_triangle (Z j) p (0,0)
      rw [length_vsub_zero,length_vsub_zero,plane,length_vsub_swap (Z j) p] at triangle
      have one:=length_le_radius_of_sqDist_le (by norm_num : 0≤(1:ℝ)) (by simpa using leg)
      norm_num [DiskCovering.N29.Lower.Classification.AnnularPrice.owners,q] at low inner
      linarith only [triangle,one,inner,low]
    exact ⟨⟨j,inQ⟩,leg⟩
  rw [← Finset.sum_coe_sort Q (fun j => arc R (length (DiskCovering.N29.Lower.Classification.OriginalArea.p d j)))]
  exact circle (fun x : Q => Z x.val) R rp covered

theorem supply (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (coarse : 10/49≤r)
    (all : Q∪positiveOwners d=Finset.univ) :
    Real.pi*(∑ i,(weight i:ℝ))≤∑ x∈Q,mass (length (DiskCovering.N29.Lower.Classification.OriginalArea.p d x)) := by
  let Z:=DiskCovering.N29.Lower.Classification.OriginalArea.p d
  have each (i : Fin 12) : Real.pi≤∑ x∈Q,arc (obs i) (length (Z x)):=
    circle_supply M cap coarse all (by exact_mod_cast (params.1 i).1) (by exact_mod_cast (params.1 i).2.1)
  have total:=Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin 12)))=>
    mul_le_mul_of_nonneg_left (each i) (show 0≤(weight i:ℝ) by exact_mod_cast (params.1 i).2.2.le))
  calc
    _=(∑ i,(weight i:ℝ)*Real.pi):=by rw [←Finset.sum_mul,mul_comm]
    _≤∑ i,(weight i:ℝ)*(∑ x∈Q,arc (obs i) (length (Z x))):=total
    _=∑ x∈Q,mass (length (Z x)):=by simp only [Finset.mul_sum,mass];rw [Finset.sum_comm]

end
end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePositive
