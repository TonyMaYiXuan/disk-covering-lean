module

public import DiskCovering.N30.Lower.B17.OneDeep.SupportCount

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.GroupWindow
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_vsub_triangle sqNorm vsmul vsub)
open DiskCovering.Geometry.Radial (length_vsmul_nonneg)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Circle.HarmonicCircleMass
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable {z : Fin M.diagram.m}

private theorem owner_sep (single : deepSites M.diagram.center={z}) (o : Fin M.diagram.B) :
    0<length (vsub (scaledSite M.diagram (M.diagram.boundary.owner o)) (scaledSite M.diagram z)):=by
  let D:=M.diagram
  let O:=scaledSite D (D.boundary.owner o)
  let Z:=scaledSite D z
  have wall:=DiskCovering.N30.Lower.B17.OneDeep.SupportCount.owner_lower M o
  have U : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have ecc:=Classification.ProtectedCore.eccentricity D (D.rho_lt.trans radius_lt_upperRadius) single
  have low : length Z≤1:=by
    change length (vsmul upperRadius⁻¹ (D.center z))≤1
    rw [length_vsmul_nonneg _ _ (inv_nonneg.mpr U.le)]
    norm_num [upperRadius,upperRadiusQ] at ecc ⊢
    linarith only [ecc]
  have tri:=length_vsub_triangle O Z (0,0)
  rw [length_vsub_zero,length_vsub_zero] at tri
  linarith only [wall,low,tri]

/-- The grouped source inequality in half masses.  Both radial terms refer to
the same actual source and the same primitive for every physical owner. -/
theorem mixed_mass (full : originalBlock M.root=M.diagram.interiorSites)
    (single : deepSites M.diagram.center={z}) (q : Fin M.diagram.B→ℝ) (bounds : ∀o,q o∈Set.Icc (0:ℝ) 1)
    (b c h : ℝ) (hc : 0<c) (hh : 0≤h) (rad : sqNorm (scaledSite M.diagram z)≤h^2)
    (dens : 0≤densityMinimum b c h) :
    let D:=M.diagram
    let X:=scaledSite D z
    2*Real.pi≤∑ o,(q o*(∑ i,if P.vertex i∈neighbors D.center z then
      (legs D P o i:ℝ)*capMass b c (length (scaledSite D (P.vertex i)))
        (length (vsub (scaledSite D (P.vertex i)) X)) (sqNorm X) else 0)+
      (1-q o)*(peak D P z o:ℝ)*DiskCovering.N30.Lower.B17.OneDeep.DiskMass.half b c X (scaledSite D (D.boundary.owner o)) 3):=by
  let D:=M.diagram
  let X:=scaledSite D z
  let shell (i : Fin P.size):=scaledSite D (P.vertex i)
  let O (o : Fin D.B):=scaledSite D (D.boundary.owner o)
  let T:=(Fin D.B×Fin P.size)⊕Fin D.B
  let names : T→Point:=Sum.elim (fun p=>shell p.2) O
  let radius : T→ℝ:=Sum.elim (fun _=>1) (fun _=>3)
  let w : T→ℝ:=Sum.elim
    (fun p=>q p.1*(if P.vertex p.2∈neighbors D.center z then (legs D P p.1 p.2:ℝ) else 0))
    (fun o=>(1-q o)*(peak D P z o:ℝ))
  have sep : ∀s,0<w s→0<length (vsub (names s) X):=by
    rintro (⟨o,i⟩|o) pos
    · by_cases adj : P.vertex i∈neighbors D.center z
      · exact (neighbor_range D z (P.vertex i) adj).1
      · simp [w,adj] at pos
    · exact owner_sep M single o
  have nn : ∀s,0≤w s:=by
    rintro (⟨o,i⟩|o)
    · apply mul_nonneg (bounds o).1
      split <;> positivity
    · exact mul_nonneg (sub_nonneg.mpr (bounds o).2) (Nat.cast_nonneg _)
  have cov (a : ℝ) :
      (2:ℝ)≤∑ s : T,if sqDist (boundaryPoint a) (vsub (names s) X)≤(radius s)^2 then w s else 0:=by
    have hit:=mixed_cover M P full single a q bounds
    refine hit.trans_eq ?_
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro o _
      simp only [individual,Nat.cast_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases adj : P.vertex i∈neighbors D.center z
      · by_cases rod : sqDist (boundaryPoint a) (vsub (shell i) X)≤1
        · have hrec : receives M.diagram P z a i := ⟨adj,rod⟩
          have hrhs : sqDist (boundaryPoint a) (vsub (names (Sum.inl (o,i))) X)≤(radius (Sum.inl (o,i)))^2 := by
            dsimp only [names,radius,Sum.elim_inl]; rw [one_pow]; exact rod
          rw [localPay,ite_eq_left hrec,ite_eq_left hrhs]
          dsimp only [w,Sum.elim_inl]; rw [ite_eq_left adj]
        · have hrec : ¬receives M.diagram P z a i := fun ⟨_,hr⟩ => rod hr
          have hrhs : ¬sqDist (boundaryPoint a) (vsub (names (Sum.inl (o,i))) X)≤(radius (Sum.inl (o,i)))^2 := by
            dsimp only [names,radius,Sum.elim_inl]; rw [one_pow]; exact rod
          rw [localPay,ite_eq_right hrec,ite_eq_right hrhs]; simp
      · have hrec : ¬receives M.diagram P z a i := fun ⟨ha,_⟩ => adj ha
        rw [localPay,ite_eq_right hrec]
        dsimp only [w,Sum.elim_inl]
        rw [ite_eq_right adj]; simp
    · apply Finset.sum_congr rfl
      intro o _
      by_cases rod : within M.diagram z a o
      · have hrhs : sqDist (boundaryPoint a) (vsub (names (.inr o)) X)≤(radius (.inr o))^2 := by
          dsimp only [names,O,X,D,radius,Sum.elim_inr]
          simpa only [within,show (3:ℝ)^2=9 by norm_num] using rod
        rw [ite_eq_left rod,ite_eq_left hrhs]
        dsimp only [w,Sum.elim_inr,D]
      · have hrhs : ¬sqDist (boundaryPoint a) (vsub (names (.inr o)) X)≤(radius (.inr o))^2 := by
          dsimp only [names,O,X,D,radius,Sum.elim_inr]
          simpa only [within,show (3:ℝ)^2=9 by norm_num] using rod
        rw [ite_eq_right rod,ite_eq_right hrhs,mul_zero]
  have paid:=DiskCovering.N30.Lower.B17.OneDeep.DiskMass.budget b c h X names radius w hc hh rad dens nn sep cov
  refine paid.trans_eq ?_
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro o _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases adj : P.vertex i∈neighbors D.center z
    · have range:=neighbor_range D z (P.vertex i) adj
      have adjM : P.vertex i∈neighbors M.diagram.center z := adj
      dsimp only [names,radius,w,Sum.elim_inl]
      rw [ite_eq_left adj,ite_eq_left adjM,mul_assoc,DiskCovering.N30.Lower.B17.OneDeep.DiskMass.unit_half range.1 range.2]
    · have adjM : P.vertex i∉neighbors M.diagram.center z := adj
      dsimp only [names,radius,w,Sum.elim_inl]
      rw [ite_eq_right adj,ite_eq_right adjM]; ring

end
end DiskCovering.N30.Lower.B17.OneDeep.GroupWindow
