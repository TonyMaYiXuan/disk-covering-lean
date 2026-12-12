module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Obstruction
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNeighborCircle
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep
open Root (radius)
open DiskCovering.Geometry.Basic (Rotation length length_nonneg length_sq sqNorm unitDisk_iff vsmul vsub)
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.N30.Lower.Classification Classification.TenDisk Classification.OneDeep Classification.TwoFanAttached
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

def sourcePoint (v : Probe) := v.moving && decide (9991^2<v.x^2+v.y^2 ∧ v.x^2+v.y^2≤10000^2)

structure SourcePrice (d : ℕ) where
  span : Span
  tree : Tree
  sound : Sound span tree
  cost : ℕ
  tested : tree.rows.all sourcePoint=true
  priced : check [tree] 15820 cost 34 Classification.OneDeep.world=true
  strict : d*cost<mass tree.rows

private theorem distance_scaled {ρ : ℝ} (M : StrictModel ρ) (q : Rotation) (p : Point)
    (i : Fin M.diagram.m) :
    sqDist p (Classification.TwoFanAttached.centers M q i)=45820^2*sqDist (inverseSample q p) (M.diagram.center i):=by
  have sample : vsmul 45820 (q.apply (inverseSample q p))=p:=by
    rw [inverseSample,q.apply_inverse]
    ext <;> simp [vsmul]
  calc
    _=sqDist (vsmul 45820 (q.apply (inverseSample q p))) (vsmul 45820 (q.apply (M.diagram.center i))):=by simp only [sample,Classification.TwoFanAttached.centers]
    _=_:=by rw [sqDist_scale,q.sqDist_apply]

theorem source_cover {ρ : ℝ} (M : StrictModel ρ) (q : Rotation) (z : Fin M.diagram.m)
    (hz : z∈deepSites M.diagram.center) (u : ℝ) (axis : Classification.TwoFanAttached.centers M q z=(u,0))
    (v : Probe) (good : sourcePoint v=true) :
    ∃ i∈neighbors M.diagram.center z,sqDist (v.point u) (Classification.TwoFanAttached.centers M q i)≤10000^2:=by
  let D:=M.diagram
  obtain ⟨move,rr⟩:=Bool.and_eq_true_iff.mp good
  obtain ⟨lo,hi⟩:=of_decide_eq_true rr
  let y:=v.point u
  let p:=inverseSample q y
  let s:=length (vsub p (D.center z))
  have scaled:=distance_scaled M q y z
  rw [axis] at scaled
  have norm : sqDist y (u,0)=(v.x:ℝ)^2+(v.y:ℝ)^2:=by
    simp [y,Classification.TenDisk.Probe.point,move,sqDist]
  rw [norm] at scaled
  have eq : sqDist p (D.center z)=s^2:=by
    have h := (length_sq (vsub p (D.center z))).symm
    simpa [sqDist, sqNorm, vsub, s] using h
  have s0 : 0≤s:=length_nonneg _
  have low : (9991:ℝ)^2<(v.x:ℝ)^2+(v.y:ℝ)^2:=by exact_mod_cast lo
  have high : (v.x:ℝ)^2+(v.y:ℝ)^2≤(10000:ℝ)^2:=by exact_mod_cast hi
  have big : D.rho<s:=by
    have radius:=scaled_radius M
    have grow : (9991:ℝ)<45820*s:=by
      by_contra! bad
      have sq:=pow_le_pow_left₀ (show 0≤45820*s by positivity) bad 2
      nlinarith only [scaled,eq,sq,low]
    linarith only [grow,radius]
  have ins : inUnitDisk (D.center z):=(unitDisk_iff _).mpr (by linarith only [D.radial_wall z,sq_nonneg D.rho])
  obtain ⟨i,adj,covered⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNeighborCircle.circle_covered_by_neighbors D.covering D.radius_nonneg
    big D.distinct ins (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1) eq
  refine ⟨i,mem_neighbors.mpr adj,?_⟩
  have other:=distance_scaled M q y i
  have cap:=mul_le_mul_of_nonneg_left covered (by norm_num : (0:ℝ)≤45820^2)
  linarith only [scaled,eq,other,cap,high]

theorem charged {ρ : ℝ} (M : StrictModel ρ) {d : ℕ}
    (lo hi : ℝ) {z : Fin M.diagram.m} (hz : deepSites M.diagram.center={z})
    (range : lo≤45820*length (M.diagram.center z) ∧ 45820*length (M.diagram.center z)≤hi)
    (profile : ∀ u : ℝ,lo≤u ∧ u≤hi → ∃ F : SourcePrice d,F.span.Mem u) :
    d<(neighbors M.diagram.center z).card:=by
  let D:=M.diagram
  have zin : z∈deepSites D.center:=by rw [hz];simp
  obtain ⟨q,t,ht,ax⟩:=Classification.TenDisk.alignment (D.center z)
  let u:=45820*t
  have len : length (D.center z)=t:=by
    unfold length
    rw [←q.sqNorm_apply (D.center z),ax]
    simp [sqNorm,Real.sqrt_sq_eq_abs,abs_of_nonneg ht]
  rw [len] at range
  obtain ⟨F,band⟩:=profile u range
  let N:=neighbors D.center z
  have axis : Classification.TwoFanAttached.centers M q z=(u,0):=by
    change vsmul 45820 (q.apply (D.center z))=(u,0)
    rw [ax]; simp [vsmul,u]
  have cover:=mass_le_scores u N F.tree.rows (fun v hv=>
    source_cover M q z zin u axis v (List.all_eq_true.mp F.tested v hv))
  have each (i : Fin D.m) (hin : i∈N) : score u (Classification.TwoFanAttached.centers M q i) F.tree.rows≤F.cost:=by
    have adj:=mem_neighbors.mp hin
    have zDeep:=(Finset.mem_sdiff.mp zin).2
    have inside : i∈D.interiorSites:=by
      apply mem_interiorSites.mpr
      intro outside
      exact zDeep (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp zin).1,i,outside,adj⟩)
    have shell : i∈shellSites D.center:=by
      by_contra non
      have deep : i∈deepSites D.center:=Finset.mem_sdiff.mpr ⟨inside,non⟩
      rw [hz,Finset.mem_singleton] at deep
      exact adj.1 deep.symm
    have lower:=shell_far D.covering shell
    have far : (15820:ℝ)≤45820*length (D.center i):=by linarith only [lower,scaled_radius M]
    have rad:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤15820) far 2
    rw [mul_pow,length_sq,←center_norm M q i] at rad
    have world : Classification.OneDeep.world.Mem (Classification.TwoFanAttached.centers M q i):=by
      apply Classification.OneDeep.world_mem
      rw [center_norm]
      nlinarith only [sq_nonneg D.rho,D.radial_wall i]
    have ok:=check_sound (f:=[F.tree]) (s:=F.span) (fun t ht=>by
      have eq := List.mem_singleton.mp ht
      exact eq.symm ▸ F.sound) 34 world band rad F.priced
    simpa [rows] using ok
  have add:=Finset.sum_le_sum each
  simp only [Finset.sum_const,nsmul_eq_mul] at add
  by_contra! h
  have lim:=Nat.mul_le_mul_right F.cost h
  exact F.strict.not_ge ((cover.trans add).trans lim)

end
end DiskCovering.N30.Lower.B17.OneDeep
