module

public import DiskCovering.N30.Lower.Classification.B17Profile.Outer.Reduction
public import DiskCovering.Geometry.CentralPatch.StarBoundaryCover

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_swap length_vsub_triangle sqNorm vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

/-- A physical dual family for a single unrestricted site forces both original
deep sites strictly below the shell radius whenever the block is complete. -/
theorem low_of_priced {o s : ℕ}
    (profile : ∀ {u : ℝ},0≤u ∧ u≤4200 → ∃ F : DiskCovering.N30.Lower.Classification.TwoFanAttached.Priced o s false,F.span.Mem u)
    (outside : M.diagram.m≤o+(originalBlock M.root).card)
    (card : (originalBlock M.root).card=s+1)
    (hall : originalBlock M.root=interiorSites M.diagram.center) {x y : Fin M.diagram.m}
    (deep : deepSites M.diagram.center={x,y}) :
    length (M.diagram.center x)<1-3*M.diagram.rho ∧ length (M.diagram.center y)<1-3*M.diagram.rho := by
  let D:=M.diagram
  have full : false=false → interiorSites D.center⊆originalBlock M.root:=by dsimp only [D]; rw [hall]; exact fun _=>Finset.Subset.rfl
  have pick (a b : Fin D.m) (eq : deepSites D.center={a,b}) : length (D.center b)<1-3*D.rho := by
    by_contra! high
    have am : a∈deepSites D.center:=by rw [eq]; simp
    apply DiskCovering.N30.Lower.Classification.TwoFanAttached.charged_radial M profile outside card full a (hall.symm ▸ (Finset.mem_sdiff.mp am).1)
    intro i hi hn
    by_cases hs : i∈shellSites D.center
    · exact shell_far D.covering hs
    · have e : i∈deepSites D.center:=Finset.mem_sdiff.mpr ⟨originalBlock_subset M.root hi,hs⟩
      rw [eq,Finset.mem_insert,Finset.mem_singleton] at e
      exact (e.resolve_left hn).symm ▸ high
  exact ⟨pick y x (deep.trans (Finset.pair_comm _ _)),pick x y deep⟩

/-- On a two-deep 29/17 disk both original deep sites are below the
shell radius, since charging any single eccentric exception already exceeds
the remaining seventeen-owner and eleven-interior capacity. -/
theorem both_low_at (hm : M.diagram.m=29) (hb : M.diagram.B=16 ∨ M.diagram.B=17)
    (hall : originalBlock M.root=interiorSites M.diagram.center) {x y : Fin M.diagram.m}
    (_xy : x≠y) (deep : deepSites M.diagram.center={x,y}) :
    length (M.diagram.center x)<1-3*M.diagram.rho ∧ length (M.diagram.center y)<1-3*M.diagram.rho := by
  have count:=owner_partition M.diagram
  rw [←hall] at count
  rcases hb with h|h
  · apply low_of_priced M (o:=16) (s:=12) _ (by omega) (by omega) hall deep
    intro u hu
    obtain ⟨F,hF,_⟩:=TwoFanAttached.Closed.exists_family hu
    exact ⟨F,hF⟩
  · apply low_of_priced M (o:=17) (s:=11) _ (by omega) (by omega) hall deep
    intro u hu
    obtain ⟨F,hF,sorted⟩:=TwoFanAttached.Closed.exists_family hu
    exact ⟨TwoFanAttached.Closed.transfer F sorted,hF⟩

theorem both_low (hm : M.diagram.m=29) (hb : M.diagram.B=17)
    (hall : originalBlock M.root=interiorSites M.diagram.center) {x y : Fin M.diagram.m}
    (xy : x≠y) (deep : deepSites M.diagram.center={x,y}) :
    length (M.diagram.center x)<1-3*M.diagram.rho ∧ length (M.diagram.center y)<1-3*M.diagram.rho := both_low_at M hm (Or.inr hb) hall xy deep

private theorem eccentric {L r : ℝ} {z : Point} (zero : 0≤L) (hr : 0≤r)
    (cover : centralDisk L⊆DiskCovering.Geometry.CentralPatch.StarBoundaryCover.disk z r) : length z+L≤r := by
  obtain ⟨rot,t,ht,axis⟩:=DiskCovering.N30.Lower.Classification.TenDisk.alignment z
  let p:=rot.inverse.apply (-L,0)
  have hp : p∈centralDisk L := by
    change sqNorm (rot.inverse.apply (-L,0))≤_
    rw [rot.inverse.sqNorm_apply]
    simp [sqNorm]
  have rod:=cover hp
  change sqDist p z≤r^2 at rod
  have dist:=rot.sqDist_apply p z
  rw [show rot.apply p=(-L,0) from rot.apply_inverse _,axis] at dist
  have eq : length z=t := by
    unfold length
    rw [←rot.sqNorm_apply z,axis]
    simp [sqNorm,Real.sqrt_sq_eq_abs,abs_of_nonneg ht]
  rw [eq]
  apply (sq_le_sq₀ (add_nonneg ht zero) hr).mp
  dsimp only [sqDist] at dist rod
  nlinarith only [dist,rod]

theorem two_disks_meet_of_low {x y : Fin M.diagram.m}
    (deep : deepSites M.diagram.center={x,y})
    (lows : length (M.diagram.center x)<1-3*M.diagram.rho ∧ length (M.diagram.center y)<1-3*M.diagram.rho) :
    length (vsub (M.diagram.center x) (M.diagram.center y))≤2*M.diagram.rho := by
  let D:=M.diagram
  let X:=D.center x
  let Y:=D.center y
  let r:=D.rho
  by_contra! sep
  have tri:=length_vsub_triangle X (0,0) Y
  rw [length_vsub_zero,length_vsub_swap (0,0) Y,length_vsub_zero] at tri
  have hx : 5*r-1<length X:=by linarith only [sep,tri,lows.2]
  have hy : 5*r-1<length Y:=by linarith only [sep,tri,lows.1]
  let L:=(max 0 (max (r-length X) (r-length Y))+(1-4*r))/2
  have u:=D.rho_lt.trans radius_lt_upperRadius
  have u4 : r<1/4:=u.trans (by norm_num [upperRadius,upperRadiusQ])
  have mid : max 0 (max (r-length X) (r-length Y))<1-4*r:=
    max_lt (by linarith) (max_lt (by linarith) (by linarith))
  have hi : L<1-4*r:=by dsimp only [L]; linarith only [mid]
  have low : max 0 (max (r-length X) (r-length Y))<L:=by dsimp only [L]; linarith only [mid]
  have L0 : 0<L:=(le_max_left _ _).trans_lt low
  have lx : r-length X<L:=((le_max_left _ _).trans (le_max_right _ _)).trans_lt low
  have ly : r-length Y<L:=((le_max_right _ _).trans (le_max_right _ _)).trans_lt low
  have cov (p : Point) (hp : p∈centralDisk L) : sqDist p X≤r^2 ∨ sqDist p Y≤r^2 := by
    have inner : p∈centralDisk (1-2*r) := by
      change sqNorm p≤L^2 at hp
      exact hp.trans (pow_le_pow_left₀ L0.le (by linarith [D.radius_nonneg]) 2)
    obtain ⟨i,iq,rod⟩:=M.autonomous inner
    have dh : i∈deepSites D.center:=by
      refine Finset.mem_sdiff.mpr ⟨originalBlock_subset M.root iq,?_⟩
      intro shell
      have far:=shell_far D.covering shell
      have near:=length_le_radius_of_sqDist_le D.radius_nonneg rod
      have far' :=length_vsub_triangle (D.center i) p (0,0)
      rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (D.center i) p] at far'
      have v : length p≤L:=length_le_of_sq_le L0.le hp
      linarith only [far,near,far',v,hi]
    rw [deep,Finset.mem_insert,Finset.mem_singleton] at dh
    exact dh.elim (fun h=>Or.inl (by dsimp only [X]; rwa [←h])) (fun h=>Or.inr (by dsimp only [Y]; rwa [←h]))
  have dis (p : Point) (px : sqDist p X≤r^2) (py : sqDist p Y≤r^2) : False := by
    have a:=length_le_radius_of_sqDist_le D.radius_nonneg px
    have b:=length_le_radius_of_sqDist_le D.radius_nonneg py
    have t:=length_vsub_triangle X p Y
    rw [length_vsub_swap X p] at t
    linarith only [sep,a,b,t]
  let F:=fun p : Point=>sqDist p X-sqDist p Y
  have none (p : Point) (hp : p∈centralDisk L) : F p≠0 := by
    intro eq
    have e : sqDist p X=sqDist p Y:=sub_eq_zero.mp eq
    rcases cov p hp with c|c
    · exact dis p c (e ▸ c)
    · exact dis p (e.symm ▸ c) c
  have connected : IsPreconnected (centralDisk L) := by
    have e : centralDisk L=DiskCovering.Geometry.CentralPatch.StarBoundaryCover.disk (0,0) L:=by ext p; simp [centralDisk,DiskCovering.Geometry.CentralPatch.StarBoundaryCover.disk,sqDist,sqNorm]
    rw [e]
    exact (DiskCovering.Geometry.CentralPatch.StarBoundaryCover.disk_convex _ _).isPreconnected
  have cont : ContinuousOn F (centralDisk L):=by dsimp only [F]; fun_prop [sqDist]
  rcases connected.mapsTo_Ioi_or_Iio cont none with side|side
  · have cost:=eccentric L0.le D.radius_nonneg (z:=Y) (fun p hp=>by
      have h : 0<F p:=side hp
      rcases cov p hp with rod|rod
      · dsimp only [F] at h; exact le_of_lt (lt_of_lt_of_le (sub_pos.mp h) rod)
      · exact rod)
    linarith only [cost,ly]
  · have cost:=eccentric L0.le D.radius_nonneg (z:=X) (fun p hp=>by
      have h : F p<0:=side hp
      rcases cov p hp with rod|rod
      · exact rod
      · exact le_of_lt (lt_of_lt_of_le (sub_neg.mp h) rod))
    linarith only [cost,lx]

theorem two_disks_meet_at (hm : M.diagram.m=29) (hb : M.diagram.B=16 ∨ M.diagram.B=17)
    (hall : originalBlock M.root=interiorSites M.diagram.center) {x y : Fin M.diagram.m}
    (xy : x≠y) (deep : deepSites M.diagram.center={x,y}) :
    length (vsub (M.diagram.center x) (M.diagram.center y))≤2*M.diagram.rho :=
  two_disks_meet_of_low M deep (both_low_at M hm hb hall xy deep)

theorem two_disks_meet (hm : M.diagram.m=29) (hb : M.diagram.B=17)
    (hall : originalBlock M.root=interiorSites M.diagram.center) {x y : Fin M.diagram.m}
    (xy : x≠y) (deep : deepSites M.diagram.center={x,y}) :
    length (vsub (M.diagram.center x) (M.diagram.center y))≤2*M.diagram.rho := two_disks_meet_at M hm (Or.inr hb) hall xy deep

end
end DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile
