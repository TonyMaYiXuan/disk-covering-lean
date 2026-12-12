module

public import DiskCovering.N30.Lower.B17.OneDeep.EdgeGroups
public import DiskCovering.N30.Lower.B17.OneDeep.DiskMass
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.GroupWindow
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover length_vsmul_nonneg)
open DiskCovering.N30.Lower.Classification Classification.TwoFanFootprints Classification.PhysicalRim
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section

section Ring
variable {n : ℕ} (D : RadialStrictVoronoiCover n radius)
variable {Q : Finset (Fin D.m)} (P : Data D.center Q) (z : Fin D.m)

def legs (o : Fin D.B) (i : Fin P.size) : ℕ :=
  (if owner D P i=o then 1 else 0)+(if owner D P (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i)=o then 1 else 0)

def receives (a : ℝ) (i : Fin P.size) : Prop :=
  P.vertex i∈neighbors D.center z ∧ sqDist (boundaryPoint a) (vsub (scaledSite D (P.vertex i)) (scaledSite D z))≤1

def within (a : ℝ) (o : Fin D.B) : Prop :=
  sqDist (boundaryPoint a) (vsub (scaledSite D (D.boundary.owner o)) (scaledSite D z))≤9

def localPay (a : ℝ) (o : Fin D.B) (i : Fin P.size) : ℕ :=
  if receives D P z a i then legs D P o i else 0

def load (a : ℝ) (o : Fin D.B) : ℕ := Finset.univ.sup (localPay D P z a o)
def individual (a : ℝ) (o : Fin D.B) : ℕ := ∑ i, localPay D P z a o i
def peak (o : Fin D.B) : ℕ :=
  Finset.univ.sup fun i => if P.vertex i∈neighbors D.center z then legs D P o i else 0

theorem two_legs (i : Fin P.size) : (∑ o,legs D P o i)=2:=by
  simp [legs,Finset.sum_add_distrib,eq_comm]

theorem owner_rod (i : Fin P.size) (o : Fin D.B) (h : 0<legs D P o i) :
    length (vsub (scaledSite D (P.vertex i)) (scaledSite D (D.boundary.owner o)))≤2 := by
  have scaled (j : Fin P.size) (eq : owner D P j=o)
      (rod : sqDist (carrier P j) (D.center (P.vertex i))≤D.rho^2) :
      length (vsub (scaledSite D (P.vertex i)) (scaledSite D (D.boundary.owner o)))≤2:=by
    rw [←eq,owner_id,vector_eq]
    have u : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
    have le:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg rod (carrier_rods D P j).2.2
    change length (vsub (D.center (P.vertex i)) (D.center (P.support j)))≤2*D.rho at le
    rw [length_vsmul_nonneg _ _ (inv_nonneg.mpr u.le)]
    calc
      _≤upperRadius⁻¹*(2*upperRadius):=mul_le_mul_of_nonneg_left
        (by linarith only [le,D.rho_lt.trans radius_lt_upperRadius]) (inv_nonneg.mpr u.le)
      _=2:=by field_simp [u.ne']
  by_cases hi : owner D P i=o
  · exact scaled i hi (carrier_rods D P i).1
  by_cases hp : owner D P (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i)=o
  · exact scaled _ hp (by simpa only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous] using
      (carrier_rods D P (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i)).2.1)
  simp [legs,hi,hp] at h

theorem in_owner_window {a : ℝ} {i : Fin P.size} {o : Fin D.B}
    (hr : receives D P z a i) (h : 0<legs D P o i) : within D z a o:=by
  let s:=scaledSite D (P.vertex i)
  let c:=scaledSite D (D.boundary.owner o)
  let x:=scaledSite D z
  have d : vsub (vsub s x) (vsub c x)=vsub s c:=by ext <;> dsimp [vsub] <;> ring
  have ab : length (vsub (boundaryPoint a) (vsub s x))≤1:=
    length_le_radius_of_sqDist_le (by norm_num) (by simpa only [one_pow] using hr.2)
  have bc : length (vsub s c)≤2:=owner_rod D P i o h
  have ac:=length_vsub_triangle (boundaryPoint a) (vsub s x) (vsub c x)
  rw [d] at ac
  have bound : length (vsub (boundaryPoint a) (vsub c x))≤3:=by linarith only [ab,bc,ac]
  have sq:=pow_le_pow_left₀ (length_nonneg _) bound 2
  change sqNorm (vsub (boundaryPoint a) (vsub c x))≤9
  simpa only [length_sq,show (3:ℝ)^2=9 by norm_num] using sq

theorem load_individual (a : ℝ) (o : Fin D.B) : load D P z a o ≤ individual D P z a o :=
  Finset.sup_le fun i _=>Finset.single_le_sum (f:=localPay D P z a o) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)

theorem load_owner (a : ℝ) (o : Fin D.B) :
    load D P z a o ≤ if within D z a o then peak D P z o else 0 := by
  apply Finset.sup_le
  intro i _
  by_cases r : receives D P z a i
  · rw [localPay,ite_eq_left r]
    by_cases h : 0<legs D P o i
    · rw [ite_eq_left (in_owner_window D P z r h)]
      exact Finset.le_sup_of_le (Finset.mem_univ i) (by simp [r.1])
    · rw [Nat.eq_zero_of_not_pos h]
      exact Nat.zero_le _
  · simp only [localPay,ite_eq_right r,Nat.zero_le]

end Ring

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable {z : Fin M.diagram.m}

/-- Maximal responsibility is taken separately for each actual owner on the
same source circle.  Each covered direction receives at least two half-legs. -/
theorem covered (full : originalBlock M.root=M.diagram.interiorSites)
    (hz : deepSites M.diagram.center={z}) (a : ℝ) : 2≤∑ o,load M.diagram P z a o:=by
  let D:=M.diagram
  have zin : z∈deepSites D.center:=by rw [hz];simp
  obtain ⟨v,adj,d⟩:=physical_footprint D z (Finset.mem_sdiff.mp zin).1 a
  obtain ⟨i,eq⟩:=DiskCovering.N30.Lower.B17.OneDeep.EdgeGroups.on_rim M P full hz adj
  have h : receives D P z a i:=by rw [receives,eq];exact ⟨adj,d⟩
  rw [←two_legs D P i]
  apply Finset.sum_le_sum
  intro o _
  calc legs D P o i=localPay D P z a o i:=by simp only [localPay,ite_eq_left h]
       _≤load D P z a o:=Finset.le_sup (Finset.mem_univ i)

/-- Each physical owner independently mixes its per-neighbor source arcs with
its single radius-three window. Both terms refer to that owner's real SSO legs. -/
theorem mixed_cover (full : originalBlock M.root=M.diagram.interiorSites)
    (hz : deepSites M.diagram.center={z}) (a : ℝ) (q : Fin M.diagram.B→ℝ)
    (bounds : ∀o,q o∈Set.Icc (0:ℝ) 1) :
    2≤∑ o, (q o*individual M.diagram P z a o+
      (1-q o)*(if within M.diagram z a o then (peak M.diagram P z o:ℝ) else 0)):=by
  let D:=M.diagram
  have lower : (2:ℝ)≤∑ o,(load D P z a o:ℝ):=by exact_mod_cast covered M P full hz a
  refine lower.trans (Finset.sum_le_sum fun o _=>?_)
  have one : (load D P z a o:ℝ) ≤ individual D P z a o := by exact_mod_cast load_individual D P z a o
  have cap : (load D P z a o:ℝ)≤(if within D z a o then (peak D P z o:ℝ) else 0):=by
    have b:=load_owner D P z a o
    split_ifs at b ⊢ <;> exact_mod_cast b
  have first:=mul_le_mul_of_nonneg_left one (bounds o).1
  have second:=mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr (bounds o).2)
  linarith only [first,second]

end
end DiskCovering.N30.Lower.B17.OneDeep.GroupWindow
