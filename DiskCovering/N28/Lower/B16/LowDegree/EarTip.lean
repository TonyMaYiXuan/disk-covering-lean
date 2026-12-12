module

public import DiskCovering.N28.Lower.B16.LowDegree.CentralPorts

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.EarTip
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.B16.LowDegree.CentralPorts
open scoped Classical BigOperators
noncomputable section

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {k : Nat} [NeZero k] {rev : Bool} (S : Reading k A.rim.size rev)

theorem step_twice (j : Fin k) : j + 1 + 1 = j + 2 := by
  rw [add_assoc]
  congr 1
  apply Fin.ext
  change ((1 % k) + (1 % k)) % k = 2 % k
  rw [Nat.mod_add_mod, Nat.add_mod_mod]

theorem rim_pair (j : Fin k) : ({label A S j,label A S (j+1)}:Finset _)∈boundaryPairs d (originalBlock A.root) := by
  have edge (v : Fin A.rim.size) : ({A.rim.vertex v,A.rim.vertex (finRotate _ v)}:Finset _)∈boundaryPairs d (originalBlock A.root) :=
    Finset.mem_image.mpr ⟨_,Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.cycle_edge_mem A.rim v,rfl⟩
  cases rev
  · have eq : S.map (j+1)=finRotate _ (S.map j) := by
      simpa only [finRotate_apply, Bool.false_eq_true, ite_false] using S.step j
    simpa only [label,eq] using edge (S.map j)
  · have eq : finRotate _ (S.map (j+1))=S.map j := by
      simpa [finRotate_apply] using S.step j
    simpa only [label,eq,Finset.pair_comm] using edge (S.map (j+1))

/-- The two shell ends of a true ear already form the entire inside link
at its tip. Its two rim edges each have just one central coface. -/
theorem degree (hp : PrivateWitnesses d σ) (Q : originalBlock A.root=interiorSites d) (j : Fin k)
    (ab : VoronoiAdjacent d (label A S j) (label A S (j+1))) (bc : VoronoiAdjacent d (label A S (j+1)) (label A S (j+2)))
    (ac : VoronoiAdjacent d (label A S j) (label A S (j+2))) (advance : A.advance (S.map (j+1))=1) :
    (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d (label A S (j+1))).card=4 := by
  let a:=label A S j
  let b:=label A S (j+1)
  let c:=label A S (j+2)
  let H:=originalBlock A.root
  have land (i : Fin k) : label A S i∈H := (Finset.mem_inter.mp (A.rim.vertex_mem (S.map i))).1
  have hab : ({a,b}:Finset _)∈boundaryPairs d H:=rim_pair S j
  have hbc : ({b,c}:Finset _)∈boundaryPairs d H:=by
    simpa only [a,b,c,H,step_twice j] using rim_pair S (j+1)
  have common {x y t : Fin 28} (hx : x∈H) (hy : y∈H) (ht : t∈H)
      (xy : VoronoiAdjacent d x y) (xt : VoronoiAdjacent d x t) (yt : VoronoiAdjacent d y t)
      (rim : ({x,y}:Finset _)∈boundaryPairs d H) {v : Fin 28} (hv : v∈H)
      (xv : VoronoiAdjacent d x v) (yv : VoronoiAdjacent d y v) : v=t := by
    have num:=DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.common_card A hp x y hx hy xy
    rw [ite_eq_left rim] at num
    exact Finset.card_le_one.mp num.le _ (Finset.mem_filter.mpr ⟨hv,xv,yv⟩) _ (Finset.mem_filter.mpr ⟨ht,xt,yt⟩)
  have closed {u v : Fin 28} (h : (Geometry.CentralPatch.CentralPatchLink.link d H b).Adj u v) (hu : u=a ∨ u=c) : v=a ∨ v=c := by
    obtain ⟨ne,_,nv,f,hb,ha,hv,hQ⟩:=h
    have uv:=DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.in_face A f ha hv ne
    have bv:=DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.in_face A f hb hv nv.symm
    rcases hu with rfl|rfl
    · exact Or.inr (common (land j) (land (j+1)) (land (j+2)) ab ac bc hab (hQ hv) uv bv)
    · exact Or.inl (common (land (j+1)) (land (j+2)) (land j) bc (DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.symm ab) (DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.symm ac) hbc (hQ hv) bv uv)
  have follow {u v : Fin 28} (walk : (Geometry.CentralPatch.CentralPatchLink.link d H b).Walk u v) (hu : u=a ∨ u=c) : v=a ∨ v=c := by
    revert hu
    induction walk with
    | nil => exact id
    | cons e walk ih => exact fun hui => ih (closed e hui)
  have eq : Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d b ∩ H={a,c} := by
    ext v
    constructor
    · intro ht
      obtain ⟨hv,hQ⟩:=Finset.mem_inter.mp ht
      obtain ⟨path⟩:=Geometry.CentralPatch.CentralPatchLink.original_link_reachable A.diagram.normalized A.root A.rootDeep A.deep (land (j+1))
        (land j) hQ (DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.symm ab) (mem_neighbors.mp hv)
      simpa only [Finset.mem_insert,Finset.mem_singleton] using follow path (Or.inl rfl)
    · intro ht
      rcases Finset.mem_insert.mp ht with rfl|hc
      · exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr (DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.symm ab),land j⟩
      · obtain rfl:=Finset.mem_singleton.mp hc
        exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr bc,land (j+2)⟩
  have count:=DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.fan_count A Q (S.map (j+1))
  change (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d b ∩ H).card+(_+1)=_ at count
  rw [eq,Finset.card_pair ac.1,advance] at count
  exact count.symm

theorem outer (A : Frame d σ C) (h16 : C.count=16) (hu : σ≤upperRadius) (_hp : PrivateWitnesses d σ)
    {z : Fin 28} (hz : z∉unitBoundaryCells d) (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4) :
    DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.ownerArea C≤(38*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-1196/1000)*upperRadius^2 := by
  have L := B17.StarLoss.physical A.diagram.normalized hz (by omega) (by omega)
  rw [hd] at L
  norm_num [B17.StarLoss.units] at L
  have total:=DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.charge_faces A.diagram.normalized (z:=z) Finset.univ (fun _ _=>Finset.mem_univ _)
  have cnt : Fintype.card (VoronoiFace d)=38 := by
    rw [Fintype.card_coe]; have g:=Geometry.Radial.BoundaryFaceOrientation.face_count C A.diagram.normalized A.diagram.radius_lt_half; omega
  rw [Finset.card_univ,cnt] at total
  have bound : DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.ownerArea C≤(38*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-1196/1000)*σ^2 := by
    rw [DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.ownerArea,DiskCovering.N28.Lower.Classification.FaceBudget.owner_eq_faces C A.diagram.normalized A.diagram.radius_lt_half,Finset.sum_div]
    change (∑ f:VoronoiFace d,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)≤_
    have loss : (299/250 : ℝ)*σ^2 ≤ DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.deficit d σ z := by
      simpa only [DiskCovering.N28.Lower.B16.LowDegree.DeepPayment.deficit, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] using L
    have sharp : Geometry.UnitDiskVoronoi.VoronoiStarArea.A ≤ (DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap : ℝ) :=
      ElevenShell.StarExclusion.sharp_le_triangleCap
    norm_num only [Nat.cast_ofNat] at total
    have face : Geometry.UnitDiskVoronoi.VoronoiStarArea.A * σ^2 ≤ (DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap : ℝ) * σ^2 :=
      mul_le_mul_of_nonneg_right sharp (sq_nonneg σ)
    nlinarith only [loss, total, face]
  apply bound.trans
  exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ A.diagram.normalized.covering.1 (by norm_num [upperRadius,upperRadiusQ])).mpr hu)
    (by norm_num [DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap])

end
end DiskCovering.N28.Lower.B16.LowDegree.EarTip
