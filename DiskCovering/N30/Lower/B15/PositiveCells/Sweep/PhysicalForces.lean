module

public import DiskCovering.N30.Lower.B15.PositiveCells.GroupedWork
public import DiskCovering.N30.Lower.B15.PositiveCells.Sweep.LocalGeometry

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.Sweep
open DiskCovering.Geometry.Basic (dot sqNorm sqNorm_scale unitDisk_iff vsmul vsub)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance Classification.LimitDiagram
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Filter
open DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Drawing
open scoped BigOperators Classical Topology
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
    {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)

theorem all_in_disk (p : Point) (mem : p∈vertices (realEdges (scaled M) w)) : sqNorm p≤(scaled M).Q^2 := by
  obtain ⟨l,_,h|h⟩:=vertex_rod M p mem
  · rw [h]
    change sqNorm (vsmul (Q M) _ )≤(Q M)^2
    rw [sqNorm_scale]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      ((minimum_wall M (Fin.cast (original M).property (site l))).2.le) (sq_nonneg (Q M))
  · rw [h]
    rcases l with ⟨f,j⟩|⟨i,b⟩
    · let ix : Slot M.count:=.inr (.inr (labels (original M) f))
      have hlim : sqNorm (M.positions ix)≤1 := le_of_tendsto_of_tendsto'
        (((show Continuous (fun p : Slot M.count → Point=>sqNorm (p ix)) by fun_prop [sqNorm]).tendsto _).comp M.trace_points)
        tendsto_const_nhds (fun k=>(unitDisk_iff _).mp (points_unit (M.trace k) ix))
      change sqNorm (vsmul (Q M) (M.positions ix))≤(Q M)^2
      rw [sqNorm_scale]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hlim (sq_nonneg (Q M))
    · exact ((admissible M).2.1 i).le

include H in
theorem physical_rays (x : Point) (hx : x∈vertices (realEdges (scaled M) w))
    (free : ∀ i,(scaled M).q i=x → radialWeight (scaled M) w i≤0) (η : Point) :
    ∃ e : realEdges (scaled M) w, (e.val.1=x ∧ 0≤dot η (vsub e.val.2 x)) ∨
      (e.val.2=x ∧ 0≤dot η (vsub e.val.1 x)) := by
  let s:=scaled M
  obtain ⟨l,hl,h|h⟩:=vertex_rod M x hx
  · obtain ⟨k,hj,hk,hp⟩ := (site_bracket H (site l) η ⟨l,rfl,hl⟩).2
    let e:realEdges s w:=⟨source s k,(actual_edge _ _ _).mpr ⟨k,hk,rfl⟩⟩
    exact ⟨e,Or.inl ⟨(congrArg s.c hj).trans h.symm,by simpa [e,source,h] using hp⟩⟩
  · rcases l with ⟨f,j⟩|⟨i,b⟩
    · obtain ⟨v,hv,hp⟩ := (face_bracket H f η ⟨j,hl⟩).1
      let g:Leg (original M).val:=.inl ⟨f,v⟩
      let e:realEdges s w:=⟨source s g,(actual_edge _ _ _).mpr ⟨g,hv,rfl⟩⟩
      have hh : x=s.w f:=h
      refine ⟨e,Or.inr ⟨hh.symm,?_⟩⟩
      change 0≤dot η (vsub (s.c v.val) x)
      rw [hh]
      dsimp [dot,vsub] at hp ⊢
      linarith only [hp]
    · have positive:=(radial_mass M H i).2.mpr
        (by cases b with | false=>exact Or.inl hl | true=>exact Or.inr hl)
      exact False.elim ((not_lt_of_ge (free i h.symm)) positive)

include H in
private theorem cut_flux (η : Point) (T : ℝ) (top : 0≤T)
    (j : Fin (original M).val.B) (hj : 0<radialWeight (scaled M) w j) (up : T<dot η ((scaled M).q j)) :
    ∃ l,0<w l ∧ ((dot η ((scaled M).c (site l))≤T ∧ T<dot η (tip (scaled M) l)) ∨
      (dot η (tip (scaled M) l)≤T ∧ T<dot η ((scaled M).c (site l)))) := by
  classical
  let s:=scaled M
  let V (x : Point):=if T<dot η x then η else (0,0)
  by_contra stop
  have zero (l : Leg (original M).val) :
      w l*dot (vsub (V (tip s l)) (V (s.c (site l)))) (vsub (tip s l) (s.c (site l)))=0 := by
    rcases (H.nonnegative l).eq_or_lt with hz|hp
    · rw [←hz,zero_mul]
    · by_cases a : T<dot η (tip s l) <;> by_cases b : T<dot η (s.c (site l))
      · simp only [V,a,b,ite_true]; simp [vsub,dot]
      · exact False.elim (stop ⟨l,hp,Or.inl ⟨le_of_not_gt b,a⟩⟩)
      · exact False.elim (stop ⟨l,hp,Or.inr ⟨le_of_not_gt a,b⟩⟩)
      · simp only [V,a,b,ite_false]; simp [vsub,dot]
  have non (i : Fin (original M).val.B) : 0≤radialWeight s w i*dot (V (s.q i)) (s.q i) := by
    by_cases h : T<dot η (s.q i)
    · simpa [V,h] using mul_nonneg (radial_mass M H i).1 (top.trans h.le)
    · simp only [V,h,ite_false]; simp [dot]
  have pos:=Finset.sum_pos' (s:=Finset.univ) (fun i _=>non i)
    ⟨j,Finset.mem_univ _,by dsimp only [s]; simpa only [V,up,ite_true] using mul_pos hj (top.trans_lt up)⟩
  have work:=(work_formula s H V).trans (DiskCovering.N30.Lower.B15.PositiveCells.GroupedWork.radial_work M H V)
  simp only [zero,Finset.sum_const_zero] at work
  linarith only [pos,work]

include H in
/-- A cut perpendicular to any world direction and strictly between two
loaded pin heights is crossed by a positive physical rod (a vertex on that
cut is permitted). -/
theorem crossing_between (η : Point) (T : ℝ)
    (i j : Fin (original M).val.B) (hi : 0<radialWeight (scaled M) w i)
    (hj : 0<radialWeight (scaled M) w j) (low : dot η ((scaled M).q i)<T) (up : T<dot η ((scaled M).q j)) :
    ∃ l,0<w l ∧
      ((dot η ((scaled M).c (site l))≤T ∧ T≤dot η (tip (scaled M) l)) ∨
       (dot η (tip (scaled M) l)≤T ∧ T≤dot η ((scaled M).c (site l)))) := by
  by_cases sign : 0≤T
  · obtain ⟨l,hl,h|h⟩:=cut_flux M H η T sign j hj up
    · exact ⟨l,hl,Or.inl ⟨h.1,h.2.le⟩⟩
    · exact ⟨l,hl,Or.inr ⟨h.1,h.2.le⟩⟩
  · have neg (x : Point) : dot (vsmul (-1) η) x= -dot η x := by dsimp [dot,vsmul]; ring
    have less : -T<dot (vsmul (-1) η) ((scaled M).q i) := by rw [neg];linarith
    obtain ⟨l,hl,h|h⟩:=cut_flux M H (vsmul (-1) η) (-T) (by linarith) i hi less
    · simp only [neg] at h
      exact ⟨l,hl,Or.inr ⟨by linarith only [h.2],by linarith only [h.1]⟩⟩
    · simp only [neg] at h
      exact ⟨l,hl,Or.inl ⟨by linarith only [h.2],by linarith only [h.1]⟩⟩

end
end DiskCovering.N30.Lower.B15.PositiveCells.Sweep
