module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
public import DiskCovering.N28.Lower.B17.K9.Shell.Census
public import DiskCovering.N28.Lower.B17.K10.Shell.Census
public import DiskCovering.Exact.Interval.RationalTrig50
public import DiskCovering.N28.Lower.B16.DeepCount
meta import DiskCovering.N28.Lower.B17.K9.Shell.Census
meta import DiskCovering.N28.Lower.B17.K10.Shell.Census
meta import DiskCovering.N28.Lower.B16.DeepCount

@[expose] public section

namespace DiskCovering.N28.Lower.B17.DeepDegree
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Classification.ActualCentral Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiStarArea
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B16.LowDegree.ElevenShell.StarExclusion (triangleCap sharp_le_triangleCap)
open scoped Classical BigOperators
noncomputable section

/-- Supporting line at the nine-fold angle. Each extra incident face
costs at least 3/4 beyond the loss already forced by nine faces. -/
theorem nine_loss {n : ℕ} {d : Fin n → Point} {r : ℝ} (hn : NormalizedCover d r)
    {z : Fin n} (hz : z∉unitBoundaryCells d) (high : 9 ≤ (neighbors d z).card) :
    (146/100+((neighbors d z).card-9:ℝ)*(3/4))*r^2 ≤
      ∑ f : IncidentFace d z,(Geometry.UnitDiskVoronoi.VoronoiStarArea.A*r^2-area f.val) := by
  let a : ℝ := Real.pi*(2/9)
  let p := Geometry.UnitDiskVoronoi.VoronoiStarArea.slope a
  let b := height a-p*a
  have ha : a∈Set.Icc (0:ℝ) (Real.pi/3) := by
    dsimp [a]
    exact ⟨by positivity,by linarith only [Real.pi_pos]⟩
  have sinBound : Real.sin a ≤ 643/1000 := by
    have h := Exact.Interval.RationalTrig50.checkSmallSinPi_sound
      (b:=⟨6427/10000,643/1000⟩) (a:=2/9) (by native_decide)
    norm_num [Exact.Interval.Contains] at h
    norm_num [a]
    exact h.2
  have cosBound : 766/1000≤Real.cos a ∧ Real.cos a≤767/1000 := by
    have h := Exact.Interval.RationalTrig50.checkSmallCosPi_sound
      (b:=⟨766/1000,767/1000⟩) (a:=2/9) (by native_decide)
    norm_num [Exact.Interval.Contains] at h
    norm_num [a]
    exact h
  have boundHeight : height a ≤ (643/1000 : ℝ)*(1+767/1000) :=
    mul_le_mul sinBound (add_le_add_right cosBound.2 1) (by linarith only [cosBound.1]) (by norm_num)
  have base : (146/100:ℝ) ≤ 9*(Geometry.UnitDiskVoronoi.VoronoiStarArea.A-height a) := by
    have lo : 173205/100000 ≤ Real.sqrt 3 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    unfold Geometry.UnitDiskVoronoi.VoronoiStarArea.A
    linarith only [lo,boundHeight]
  have hp : (93/100:ℝ)≤p := by
    have sq := (sq_le_sq₀ (by norm_num : (0:ℝ)≤766/1000) (by linarith only [cosBound.1])).2 cosBound.1
    dsimp [p,Geometry.UnitDiskVoronoi.VoronoiStarArea.slope]
    linarith only [sq,cosBound.1]
  have angle : (2/3:ℝ)≤a := by dsimp [a]; linarith only [Real.pi_gt_three]
  have coef : (3/4:ℝ) ≤ Geometry.UnitDiskVoronoi.VoronoiStarArea.A-b := by
    dsimp [b]
    linarith only [base,mul_le_mul hp angle (by norm_num : (0:ℝ)≤2/3) (by linarith only [hp])]
  have deg : (9:ℝ)≤(neighbors d z).card := by exact_mod_cast high
  have turn : 9*a=2*Real.pi := by dsimp [a]; ring
  have H : 146/100+((neighbors d z).card-9:ℝ)*(3/4) ≤
      (neighbors d z).card*(Geometry.UnitDiskVoronoi.VoronoiStarArea.A-b)-p*(2*Real.pi) := by
    calc
      _ ≤ 9*(Geometry.UnitDiskVoronoi.VoronoiStarArea.A-height a)+((neighbors d z).card-9:ℝ)*(Geometry.UnitDiskVoronoi.VoronoiStarArea.A-b) :=
        add_le_add base (mul_le_mul_of_nonneg_left coef (sub_nonneg.mpr deg))
      _ = _ := by rw [←turn]; dsimp [b]; ring
  exact (mul_le_mul_of_nonneg_right H (sq_nonneg _)).trans
    (sum_affine hn hz p b (fun t ht => by dsimp only [b,p]; linarith only [supporting ha ht]))

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

/-- Every triangle incident to a deep site of the block occurs in the
central patch. Discarding all other nonnegative losses retains a lower
bound for the actual deficit used by the Schur rows. -/
theorem star_inside (hb : C.count=17) (full : originalBlock A.root=interiorSites d)
    (hn : NormalizedCover d upperRadius) {z : Fin 28} (hz : z∈deepSites d) :
    (∑ f : IncidentFace d z,(Geometry.UnitDiskVoronoi.VoronoiStarArea.A*upperRadius^2-area f.val)) ≤
      DiskCovering.N28.Lower.B17.AnnularDeficit.deficit A := by
  let F := Geometry.CentralPatch.CentralPatchBoundary.faces d (originalBlock A.root)
  let I := (Finset.univ : Finset (VoronoiFace d)).filter fun f => z∈f.val
  let loss (f : VoronoiFace d) := Geometry.UnitDiskVoronoi.VoronoiStarArea.A*upperRadius^2-area f
  have sub : I⊆F := by
    intro f hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Geometry.CentralPatch.CentralPatchLink.deep_face_subset hn A.root
      (A.deep hz) (Finset.mem_sdiff.mp hz).2 f (Finset.mem_filter.mp hf).2⟩
  have nonneg (f : VoronoiFace d) : 0≤loss f := by
    have h := Classification.FaceBudget.face_bound hn f
    dsimp [loss,area,Geometry.UnitDiskVoronoi.VoronoiStarArea.A]
    linarith only [h]
  have lower := Finset.sum_le_sum_of_subset_of_nonneg sub (fun f _ _ => nonneg f)
  rw [Finset.sum_subtype I (p:=fun f => z∈f.val) (fun f => by simp [I]) loss] at lower
  change (∑ f : IncidentFace d z, loss f.val)≤_ at lower
  refine lower.trans ?_
  obtain ⟨count,areas⟩ := DiskCovering.N28.Lower.B17.AnnularDeficit.patch_account A hb full
  change F.card+A.rim.size=20 at count
  change (∑ f∈F,area f)=DiskCovering.N28.Lower.B17.AnnularDeficit.shellArea A at areas
  have hcard : (F.card:ℝ)=20-(A.rim.size:ℝ) := eq_sub_of_add_eq (by exact_mod_cast count)
  simp only [loss,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,areas]
  have cap := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right sharp_le_triangleCap (sq_nonneg upperRadius)) (Nat.cast_nonneg F.card : (0:ℝ)≤_)
  change _ ≤ (20-(A.rim.size:ℝ))*(triangleCap:ℝ)*upperRadius^2-DiskCovering.N28.Lower.B17.AnnularDeficit.shellArea A
  rw [←hcard]
  dsimp only [Geometry.UnitDiskVoronoi.VoronoiStarArea.A]
  linarith only [cap]

/-- At ten shell vertices the unique deep site cannot have nine or ten
incident triangles, even for the 711 words that survive the first ring price. -/
theorem ten (hb : C.count=17) (hk : A.rim.size=10) (full : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius)
    (span : ∀ i,A.advance i≤3) {z : Fin 28} (hz : z∈deepSites d) :
    (neighbors d z).card≤8 := by
  by_contra! high
  have lo := (nine_loss hn (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1) (by omega)).trans
    (star_inside A hb full hn hz)
  have hi := K10.Shell.TenShell.Census.central_deficit A hb hk full ho hn hu span
  have h9 : 9≤(neighbors d z).card := by omega
  have deg : (9:ℝ)≤(neighbors d z).card := by exact_mod_cast h9
  have add := mul_nonneg (sub_nonneg.mpr deg) (by norm_num : (0:ℝ)≤3/4)
  norm_num [K10.Shell.TenShell.Census.cut] at hi
  nlinarith only [lo,hi,mul_nonneg add (sq_nonneg upperRadius),
    sq_pos_of_pos (show 0<upperRadius by norm_num [upperRadius,upperRadiusQ])]

/-- At least two of the ten original central triangles have all their vertices
on the shell. The count uses precisely the complement of the unique deep star. -/
theorem two_shell_faces (hb : C.count=17) (hk : A.rim.size=10) (full : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius)
    (span : ∀ i,A.advance i≤3) :
    2≤((Geometry.CentralPatch.CentralPatchBoundary.faces d (originalBlock A.root)).filter (fun f => f.val⊆shellSites d)).card := by
  let z := A.root.val
  let F := Geometry.CentralPatch.CentralPatchBoundary.faces d (originalBlock A.root)
  let I := (Finset.univ : Finset (VoronoiFace d)).filter (fun f => z∈f.val)
  have hz : z∈deepSites d := Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩
  have hi := boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,hb] at hi
  have hc := B16.DeepCount.count_patch A
  rw [hk,full] at hc
  have one : deepSites d={z} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hz,fun v hv =>
    Finset.card_le_one_iff.mp (by omega : (deepSites d).card≤1) hv hz⟩
  have valid : I⊆F := by
    intro f hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Geometry.CentralPatch.CentralPatchLink.deep_face_subset hn A.root
      (A.deep hz) A.rootDeep f (Finset.mem_filter.mp hf).2⟩
  have partition : F \ I=F.filter (fun f => f.val⊆shellSites d) := by
    ext f
    simp only [Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,I]
    constructor
    · rintro ⟨inside,outside⟩
      refine ⟨inside,fun v hv => ?_⟩
      by_contra miss
      have de : v∈deepSites d := Finset.mem_sdiff.mpr
        ⟨originalBlock_subset A.root ((Finset.mem_filter.mp inside).2 hv),miss⟩
      rw [one,Finset.mem_singleton] at de
      exact outside (de ▸ hv)
    · rintro ⟨inside,shell⟩
      exact ⟨inside,fun h => A.rootDeep (shell h)⟩
  let e : (I:Type) ≃ IncidentFace d z :=
    ⟨fun f => ⟨f.val,(Finset.mem_filter.mp f.property).2⟩,
     fun f => ⟨f.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.property⟩⟩,fun _ => rfl,fun _ => rfl⟩
  have m := Fintype.card_congr e
  rw [Fintype.card_coe,incident_card_eq_neighbor_card hn (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1)] at m
  have deg := ten A hb hk full ho hn hu span hz
  have count := (DiskCovering.N28.Lower.B17.AnnularDeficit.patch_account A hb full).1
  change F.card+A.rim.size=20 at count
  change 2≤(F.filter _).card
  rw [←partition,Finset.card_sdiff_of_subset valid]
  omega

/-- At nine shell vertices both deep sites have degree at most nine. -/
theorem nine (hb : C.count=17) (hk : A.rim.size=9) (full : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius)
    (span : ∀ i,A.advance i≤3) {z : Fin 28} (hz : z∈deepSites d) :
    (neighbors d z).card≤9 := by
  by_contra! high
  have lo := (nine_loss hn (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1) (by omega)).trans
    (star_inside A hb full hn hz)
  have hi := K9.Shell.NineShell.Census.central_deficit A hb hk full ho hn hu span
  have h10 : 10≤(neighbors d z).card := by omega
  have deg : (10:ℝ)≤(neighbors d z).card := by exact_mod_cast h10
  have add := mul_nonneg (sub_nonneg.mpr deg) (by norm_num : (0:ℝ)≤3/4)
  norm_num [K9.Shell.NineShell.Census.cut] at hi
  nlinarith only [lo,hi,mul_nonneg add (sq_nonneg upperRadius),
    sq_pos_of_pos (show 0<upperRadius by norm_num [upperRadius,upperRadiusQ])]

end
end DiskCovering.N28.Lower.B17.DeepDegree
