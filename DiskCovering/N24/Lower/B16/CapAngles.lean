module

public import DiskCovering.N24.Lower.B16.CapBudget
public import DiskCovering.N24.Lower.B14.M23Ledger

@[expose] public section

namespace DiskCovering.N24.Lower.B16.CapAngles
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea B13.OriginalTriangle DiskCovering.N24.Lower.B16.CentralStarBudget DiskCovering.N24.Lower.B16.CapBudget
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : ActualAnnulus D)

def shell := (originalBlock C.root).erase C.root.val
def weight (f : D.Face) := ∑ v∈shell D C,corner f v

theorem shell_vertices : shell D C=Finset.univ.image C.rim.vertex := by
  rw [C.rim.vertex_image]
  ext v
  have dep : v∈deepSites D.center ↔ v=C.root.val := by rw [C.unique_deep];simp
  have inner : originalBlock C.root=interiorSites D.center := C.all_interior
  change v∈(originalBlock C.root).erase C.root.val ↔ _
  rw [Finset.mem_erase,Finset.mem_inter,inner]
  constructor
  · rintro ⟨ne,mem⟩
    refine ⟨mem,?_⟩
    by_contra no
    exact ne (dep.mp (Finset.mem_sdiff.mpr ⟨mem,no⟩))
  · rintro ⟨mem,on⟩
    exact ⟨fun eq=>(Finset.mem_sdiff.mp (dep.mpr eq)).2 on,mem⟩

private theorem mass {f : D.Face} (hf : f∈patch D C) :
    weight D C f+corner f C.root.val=Real.pi := by
  have ff : f.val⊆originalBlock C.root := (Finset.mem_filter.mp hf).2
  have sum : (∑ i∈f.val,corner f i)=∑ i∈originalBlock C.root,corner f i := by
    exact Finset.sum_subset ff (fun i _ hi=>dite_eq_right hi)
  let a:=f.labels 0
  let b:=f.labels 1
  let c:=f.labels 2
  have ab : a≠b := f.labels.injective.ne (by decide)
  have ac : a≠c := f.labels.injective.ne (by decide)
  have bc : b≠c := f.labels.injective.ne (by decide)
  have shape := B14.M23Ledger.shape D (f.labels_mem 0) (f.labels_mem 1) (f.labels_mem 2) ab ac bc
  have trig:=sum_angles D.normalizedCover shape ab ac bc
  have fs : (∑ i∈f.val,corner f i)=Real.pi := by
    rw [shape]; simpa [ab,ac,bc,add_assoc] using trig
  have inside : C.root.val∈originalBlock C.root := by rw [C.all_interior]; exact C.root.property
  calc
    _ = ∑ i∈originalBlock C.root,corner f i := Finset.sum_erase_add _ _ inside
    _ = Real.pi := sum.symm.trans fs

/-- Every central patch angle belongs either to an actual rim vertex or to the
one deep site. Its whole star lies in this patch. -/
theorem patch_shell_angles : (∑ f∈patch D C,weight D C f)=5*Real.pi := by
  have dmass : (∑ f∈patch D C,corner f C.root.val)=2*Real.pi := by
    have eq : (∑ f∈patch D C,corner f C.root.val)=∑ f : D.Face,corner f C.root.val :=
      Finset.sum_subset (Finset.subset_univ _) (by
        intro f _ outside
        apply dite_eq_right
        intro site
        exact outside (star_sub D C (Finset.mem_filter.mpr ⟨Finset.mem_univ _,site⟩)))
    exact eq.trans (sum_star D.normalizedCover (mem_interiorSites.mp C.root.property))
  have byFace := Finset.sum_congr (s₁:=patch D C) rfl (fun f hf=>mass D C hf)
  have card : (patch D C).card=7 := (DiskCovering.N24.Lower.B14.central_face_card _ _).trans C.face_count
  rw [Finset.sum_add_distrib,dmass,Finset.sum_const,card,nsmul_eq_mul,Nat.cast_ofNat] at byFace
  linarith only [byFace]

theorem whole_shell_angles : (∑ f : D.Face,weight D C f)=14*Real.pi := by
  have sites : (shell D C).card=7 := by
    rw [shell_vertices,Finset.card_image_of_injective _ C.rim.vertex.injective,Finset.card_univ,Fintype.card_fin,C.size]
  unfold weight
  rw [Finset.sum_comm]
  calc
    _ = ∑ _v∈shell D C,2*Real.pi := Finset.sum_congr rfl (by
      intro v hv
      exact sum_star D.normalizedCover (mem_interiorSites.mp (originalBlock_subset C.root (Finset.mem_erase.mp hv).2)))
    _ = _ := by rw [Finset.sum_const,sites,nsmul_eq_mul]; push_cast;ring

/-- Normalized net budget of the central patch and its seven original SSO faces,
after removing the price of the seven complete shell stars. -/
def net : ℝ :=
  (∑ f∈patch D C,area f)/comparisonRadius^2 +
  h*(∑ f∈patch D C,weight D C f) +
  (∑ i : Fin C.rim.size,(area (C.rim.outsideFace i)/comparisonRadius^2 +
    h*(corner (C.rim.outsideFace i) (C.rim.vertex i)+
       corner (C.rim.outsideFace i) (C.rim.vertex (finRotate C.rim.size i))))) -
  h*(∑ f : D.Face,weight D C f)

private theorem net_le (hu : D.rho≤comparisonRadius) {p : ℝ} (positive : 0≤p)
    (central : (∑ f∈patch D C,area f)≤p*D.rho^2) : net D C≤p+common := by
  have hr:=B13.Degree.positive_radius D
  have up:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hu 2) positive
  have centralQ:= (div_le_iff₀ (sq_pos_of_pos (hr.trans_le hu))).mpr (central.trans up)
  have led:=rim_sum D C hu
  rw [net,patch_shell_angles,whole_shell_angles]
  dsimp [common,h] at *
  linarith only [centralQ,led]

structure Bounds : Prop where
  ordinary : net D C≤allCap
  four : degree D C=4 → net D C≤fourCap
  five : degree D C=5 → net D C≤fiveCap

theorem bounds (hu : D.rho≤comparisonRadius) : Bounds D C := by
  have a : 0≤A := by unfold A; positivity
  have count : (patch D C).card=7 := (DiskCovering.N24.Lower.B14.central_face_card _ _).trans C.face_count
  constructor
  · apply net_le D C hu (mul_nonneg (by norm_num) a)
    have g:=Finset.sum_le_sum (s:=patch D C) (fun f _=>DiskCovering.N24.Lower.B14.original_face_area_le D.normalizedCover f)
    rw [Finset.sum_const,count,nsmul_eq_mul,Nat.cast_ofNat] at g
    linarith only [g]
  · intro deg
    exact net_le D C hu (by positivity) (four_patch D C deg)
  · intro deg
    apply net_le D C hu _ (five_patch D C deg)
    linarith only [a,Real.pi_lt_d20]

theorem cap_sizes (hu : D.rho≤comparisonRadius) {ι : Type*} [Fintype ι] [DecidableEq ι] (span : ι→ℕ)
    (ownerLedger : baseline+total span≤net D C) :
    (∀ i,span i≤2) ∧ (ears span).card≤2 ∧ degree D C≠4 ∧
      (degree D C=5 → (ears span).card≤1) := by
  have b:=bounds D C hu
  have r:=reduce span (ownerLedger.trans b.ordinary)
  exact ⟨r.1,r.2,fun d=>no_degree_four span (ownerLedger.trans (b.four d)),
    fun d=>degree_five span (ownerLedger.trans (b.five d))⟩

end
end DiskCovering.N24.Lower.B16.CapAngles
