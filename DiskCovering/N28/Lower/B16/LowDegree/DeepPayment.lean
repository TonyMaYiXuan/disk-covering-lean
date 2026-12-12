module

public import DiskCovering.N28.Lower.B16.LowDegree.MarkedRing
public import DiskCovering.N28.Lower.B18.PortArea
public import DiskCovering.N28.Lower.B18.ShellFilling
public import DiskCovering.N28.Lower.B17.StarLoss
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N28.Lower.B16.LowDegree.MarkedRing
meta import DiskCovering.N28.Lower.B18.ShellFilling
meta import DiskCovering.N28.Lower.B17.StarLoss

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.DeepPayment
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiPositiveStar Geometry.UnitDiskVoronoi.VoronoiStarArea
open scoped BigOperators Classical
def amount : Nat → Nat
  | 4 => 1196 | 5 => 270 | 6 => 0 | 7 => 208 | 8 => 735 | 9 => 1474 | 10 => 2357 | 11 => 3330 | 12 => 735 | _ => 0

def lowerA : ℚ := 129903810567 / 10^11
theorem lower_area : (lowerA:ℝ) ≤ A := by
  have h : (173205080756:ℝ)/10^11 ≤ Real.sqrt 3 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [lowerA,A] at *
  linarith

private def scalarCheck (k : Nat) : Prop :=
  ((amount k:Nat):ℚ)/1000 ≤ k*(lowerA-
    (Exact.Interval.RationalTrig.sinTurnBounds (1/k)).2*(1+(Exact.Interval.RationalTrig.cosTurnBounds (1/k)).2))
private instance (k : Nat) : Decidable (scalarCheck k) := by unfold scalarCheck; infer_instance
private theorem h9 : scalarCheck 9 := by native_decide
private theorem h10 : scalarCheck 10 := by native_decide
private theorem h11 : scalarCheck 11 := by native_decide

private theorem h12 : scalarCheck 12 := by native_decide

private theorem scalar {k : Nat} (hk : k=9 ∨ k=10 ∨ k=11 ∨ k=12) :
    (amount k:ℝ)/1000 ≤ k*(A-height (2*Real.pi/k)) := by
  have htest : scalarCheck k := by rcases hk with rfl|rfl|rfl|rfl; exact h9; exact h10; exact h11; exact h12
  have hk' : 0<(k:ℝ) := by rcases hk with rfl|rfl|rfl|rfl <;> norm_num
  have hq : 0≤(1/k:ℚ) ∧ (1/k:ℚ)≤1 := by rcases hk with rfl|rfl|rfl|rfl <;> norm_num
  have hs := (Exact.Interval.RationalTrig.sinTurn_enclosed _ hq).2
  have hc := (Exact.Interval.RationalTrig.cosTurn_enclosed _ hq).2
  have he : 2*Real.pi*((1/k:ℚ):ℝ)=2*Real.pi/k := by push_cast; ring
  rw [he] at hs hc
  have ha : 2*Real.pi/k∈Set.Icc (0:ℝ) Real.pi := by rcases hk with rfl|rfl|rfl|rfl <;>
    constructor <;> norm_num <;> linarith only [Real.pi_pos]
  have hprod := mul_le_mul hs (add_le_add_left hc 1) (by linarith only [Real.neg_one_le_cos (2*Real.pi/k)])
    ((Real.sin_nonneg_of_mem_Icc ha).trans hs)
  unfold scalarCheck at htest
  have ht : (amount k:ℝ)/1000 ≤ (k:ℝ)*((lowerA:ℝ)-
      ((Exact.Interval.RationalTrig.sinTurnBounds (1/k)).2:ℝ)*(1+((Exact.Interval.RationalTrig.cosTurnBounds (1/k)).2:ℝ))) := by
    have h := (Rat.cast_le (K := ℝ)).2 htest
    push_cast at h
    exact h
  have prod : height (2*Real.pi/k) ≤
      ((Exact.Interval.RationalTrig.sinTurnBounds (1/k)).2:ℝ)*(1+((Exact.Interval.RationalTrig.cosTurnBounds (1/k)).2:ℝ)) := by
    simpa only [height,add_comm (1 : ℝ)] using hprod
  exact ht.trans (mul_le_mul_of_nonneg_left (sub_le_sub lower_area prod) hk'.le)

theorem high_up_to_twelve {n : Nat} {d : Fin n → Point} {r : ℝ} (hn : NormalizedCover d r)
    {z : Fin n} (hz : z∉unitBoundaryCells d) {k : Nat} (hk : k=9 ∨ k=10 ∨ k=11 ∨ k=12)
    (hdeg : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=k) :
    (amount k:ℝ)/1000*r^2 ≤ ∑ f : IncidentFace d z,(A*r^2-area f.val) := by
  let a := 2*Real.pi/k
  have ha : a∈Set.Icc (0:ℝ) (Real.pi/3) := by rcases hk with rfl|rfl|rfl|rfl <;>
    constructor <;> dsimp [a] <;> linarith only [Real.pi_pos]
  have h := sum_affine hn hz (slope a) (height a-slope a*a) (by
    intro t ht
    linarith only [supporting ha ht])
  rw [hdeg] at h
  have hka : (k:ℝ)*a=2*Real.pi := by rcases hk with rfl|rfl|rfl|rfl <;> dsimp [a] <;> ring
  have he : (k:ℝ)*(A-(height a-slope a*a))-slope a*(2*Real.pi) = k*(A-height a) := by
    rw [← hka]; ring
  rw [he] at h
  exact (mul_le_mul_of_nonneg_right (scalar hk) (sq_nonneg r)).trans h

theorem high {n : Nat} {d : Fin n → Point} {r : ℝ} (hn : NormalizedCover d r)
    {z : Fin n} (hz : z∉unitBoundaryCells d) {k : Nat} (hk : k=9 ∨ k=10 ∨ k=11)
    (hdeg : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=k) :
    (amount k:ℝ)/1000*r^2 ≤ ∑ f : IncidentFace d z,(A*r^2-area f.val) :=
  high_up_to_twelve hn hz (by rcases hk with h|h|h <;> omega) hdeg

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d}

def deficit {m : Nat} (c : Fin m → Point) (r : ℝ) (v : Fin m) :=
  ∑ f : IncidentFace c v,(Geometry.UnitDiskVoronoi.VoronoiStarArea.A*r^2-area f.val)

def patch (F : Frame d σ C) := Geometry.CentralPatch.CentralPatchBoundary.faces d (originalBlock F.root)
def outerArea (F : Frame d σ C) :=
  (∑ j,cross (d (F.rim.vertex j)) (d (F.rim.vertex (finRotate _ j))))/2

theorem patch_sum (F : Frame d σ C) : ∑ f∈patch F,area f=outerArea F :=
  (B18.ShellFilling.patch_sum F).symm

theorem original_loss_of_count (A : Frame d σ C) (hcount : 15≤C.count) (hp : PrivateWitnesses d σ)
    {z : Fin 28} (hz : z∈deepSites d) :
    (amount (neighbors d z).card:ℝ)/1000*σ^2≤deficit d σ z := by
  let m:=(neighbors d z).card
  have hin := mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1
  have lo := interior_degree_at_least_four A.diagram.normalized hp z hin
  have subset : neighbors d z⊆(interiorSites d).erase z := fun x hx =>
    Finset.mem_erase.mpr ⟨(mem_neighbors.mp hx).1.symm,deep_neighbor_interior (Finset.mem_sdiff.mp hz).1
      (Finset.mem_sdiff.mp hz).2 (mem_neighbors.mp hx)⟩
  have u := Finset.card_le_card subset
  rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mp hz).1] at u
  have b := boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card] at b
  have hm : 4≤m ∧ m≤12 := by dsimp only [m]; omega
  change (amount m:ℝ)/1000*σ^2≤_
  by_cases hi : m≤9
  · have H := B17.StarLoss.physical A.diagram.normalized hin hm.1 hi
    have pay : (amount m:ℝ)/1000≤(B17.StarLoss.units m:ℝ)/10000 := by
      interval_cases m <;> norm_num [amount,B17.StarLoss.units]
    exact (mul_le_mul_of_nonneg_right pay (sq_nonneg σ)).trans H
  · exact high_up_to_twelve A.diagram.normalized hin (by omega) rfl

theorem original_loss (A : Frame d σ C) (h16 : C.count=16) (hp : PrivateWitnesses d σ)
    {z : Fin 28} (hz : z∈deepSites d) :
    (amount (neighbors d z).card:ℝ)/1000*σ^2≤deficit d σ z :=
  original_loss_of_count A (by omega) hp hz

def shellArea (A : Frame d σ C) :=
  (∑ j,cross (d (A.rim.vertex j)) (d (A.rim.vertex (finRotate _ j))))/2
def ownerArea (C : BoundaryCycle d) :=
  (∑ j,cross (d (C.owner j)) (d (C.owner (C.next j))))/2

theorem patch_count (A : Frame d σ C) (h16 : C.count=16) (Q : originalBlock A.root=interiorSites d) :
    (patch A).card+A.rim.size=22 := by
  let P:=patch A
  have hmap : P.image Subtype.val=Geometry.CentralPatch.CentralPatchEuler.faceSets d (originalBlock A.root) := by
    ext f
    constructor
    · rintro hh
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hh
      exact Finset.mem_filter.mpr ⟨x.prop,(Finset.mem_filter.mp hx).2⟩
    · rintro hh
      obtain ⟨hf,hq⟩:=Finset.mem_filter.mp hh
      exact Finset.mem_image.mpr ⟨⟨f,hf⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩,rfl⟩
  have sz : P.card=(Geometry.CentralPatch.CentralPatchEuler.faceSets d (originalBlock A.root)).card := by
    rw [←hmap,Finset.card_image_of_injective _ Subtype.val_injective]
  have e := A.faces
  have b := boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h16,←Q] at b
  change P.card + A.rim.size = 22
  rw [sz]
  omega

theorem deep_subset (A : Frame d σ C) {z : Fin 28} (hz : z∈deepSites d) (f : VoronoiFace d) (hf : z∈f.val) :
    f∈patch A := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  intro j hj
  by_cases he : z=j
  · exact he ▸ A.deep hz
  · exact block_deep_neighbors A.root (deep_bypass A.diagram.normalized) (A.deep hz)
      (Finset.mem_sdiff.mp hz).2 ⟨he,f.witness,f.witness_mem A.diagram.normalized.no_three_collinear _ hf,
        f.witness_mem A.diagram.normalized.no_three_collinear _ hj⟩

theorem charge_faces {r : ℝ} (hn : NormalizedCover d r) {z : Fin 28} (T : Finset (VoronoiFace d))
    (hh : ∀ f : VoronoiFace d,z∈f.val → f∈T) :
    (∑ f∈T,area f) + deficit d r z ≤ T.card*(Geometry.UnitDiskVoronoi.VoronoiStarArea.A*r^2) := by
  let S:=Finset.univ.filter (fun f : VoronoiFace d=>z∈f.val)
  let loss (f : VoronoiFace d):=Geometry.UnitDiskVoronoi.VoronoiStarArea.A*r^2-area f
  have sub : S⊆T := fun f hf => hh f (Finset.mem_filter.mp hf).2
  have h:=Finset.sum_le_sum_of_subset_of_nonneg (f:=loss) sub (by
    intro f _ _
    have H:=Classification.FaceBudget.face_bound hn f
    dsimp [loss,Geometry.UnitDiskVoronoi.VoronoiStarArea.A,area]
    linarith only [H])
  have eq : (∑ f∈S,loss f)=deficit d r z :=
    Finset.sum_subtype S (fun f=>by simp [S]) loss
  rw [eq] at h
  dsimp only [loss] at h
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at h
  linarith only [h]

theorem budgets_of_loss (A : Frame d σ C) (h16 : C.count=16) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hu : σ≤upperRadius) (_hp : PrivateWitnesses d σ)
    {z : Fin 28} (hz : z∈deepSites d) {q : ℚ} (loss : (q:ℝ)*σ^2≤deficit d σ z) (qmax : q≤2357/1000) :
    ownerArea C≤(38*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-q)*upperRadius^2 ∧
    shellArea A≤((22-A.rim.size)*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-q)*upperRadius^2 ∧
    ownerArea C-(∑ a,Geometry.UnitDiskVoronoi.VoronoiStarArea.area (ordinary A a))≤(22*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-q)*upperRadius^2 := by
  let R:=Finset.univ.image (ordinary A)
  let P:=patch A
  have hrad := (sq_le_sq₀ A.diagram.normalized.covering.1 (by norm_num [upperRadius,upperRadiusQ])).2 hu
  have num : Fintype.card (VoronoiFace d)=38 := by
    rw [Fintype.card_coe]; have h:=Geometry.Radial.BoundaryFaceOrientation.face_count C A.diagram.normalized A.diagram.radius_lt_half; omega
  have rnum : R.card=16 := by rw [Finset.card_image_of_injective _ (ordinary_inj A ho),Finset.card_univ,Fintype.card_fin,h16]
  have pnum : P.card + A.rim.size = 22 := patch_count A h16 Q
  have deepAll := deep_subset A hz
  have paid (T : Finset (VoronoiFace d)) (cnt : 2≤T.card) (hm : ∀ f : VoronoiFace d,z∈f.val → f∈T) :
      (∑ f∈T,area f)≤((T.card:ℝ)*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-q)*upperRadius^2 := by
    have H:=charge_faces A.diagram.normalized T hm
    have cap : Geometry.UnitDiskVoronoi.VoronoiStarArea.A ≤ (DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ) :=
      ElevenShell.StarExclusion.sharp_le_triangleCap
    have cs := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right cap (sq_nonneg σ)) (Nat.cast_nonneg T.card : (0:ℝ)≤T.card)
    have g : 0≤(T.card:ℝ)*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-q := by
      have g' : (2:ℝ)≤T.card := by exact_mod_cast cnt
      have mq : (q:ℝ)≤2357/1000 := by
        simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 qmax
      norm_num [DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap]; linarith
    exact (show (∑ f∈T,area f)≤((T.card:ℝ)*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-q)*σ^2 by
      linarith only [loss,H,cs]).trans (mul_le_mul_of_nonneg_left hrad g)
  have shellLt : A.rim.size<12 := by
    have hi:=boundary_card_add_interior_card d
    rw [←C.count_eq_boundary_card,h16] at hi
    have h:=A.root_off_rim
    have hs:=Finset.card_le_card (originalBlock_subset A.root)
    omega
  have own : ownerArea C=∑ f : VoronoiFace d,area f := by
    rw [ownerArea,Classification.FaceBudget.owner_eq_faces C A.diagram.normalized A.diagram.radius_lt_half,Finset.sum_div]; rfl
  have hP:=paid P (by omega) deepAll
  have hR : (Finset.univ \ R).card=22 := by rw [Finset.card_sdiff_of_subset R.subset_univ,Finset.card_univ,num,rnum]
  have hC:=paid (Finset.univ \ R) (by omega) (by
    intro f hf
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    rintro h
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp h
    have ha:=ordinary_pair A a (by simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge] : C.owner a∈(Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) a)
    exact (mem_interiorSites.mp (originalBlock_subset A.root ((Finset.mem_filter.mp (deepAll _ hf)).2 ha))) (C.owner_boundary a))
  rw [hR] at hC
  have split:=Finset.sum_sdiff R.subset_univ (f:=area)
  have hr' : ∑ f∈R,area f=∑ a,area (ordinary A a) :=
    Finset.sum_image (fun _ _ _ _ h => ordinary_inj A ho h)
  rw [hr'] at split
  have cnt : (P.card:ℝ)=22-(A.rim.size:ℝ) := by exact_mod_cast (show (P.card:ℤ)=22-(A.rim.size:ℤ) by omega)
  rw [cnt] at hP
  refine ⟨?_,?_,?_⟩
  · rw [own]
    have n : (Finset.univ : Finset (VoronoiFace d)).card = 38 := (Finset.card_univ).trans num
    have h := paid Finset.univ (by rw [n]; decide) (fun f _ => Finset.mem_univ f)
    rw [n] at h
    exact h
  · change outerArea A≤_
    rw [←patch_sum A]; exact hP
  · rw [own]; norm_num only [Nat.cast_ofNat] at hC; linarith only [hC,split]

theorem budgets (A : Frame d σ C) (h16 : C.count=16) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hu : σ≤upperRadius) (hp : PrivateWitnesses d σ)
    {z : Fin 28} (hz : z∈deepSites d) {q : ℚ} (hq : q≤(amount (neighbors d z).card:ℚ)/1000) (qmax : q≤2357/1000) :
    ownerArea C≤(38*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-q)*upperRadius^2 ∧
    shellArea A≤((22-A.rim.size)*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-q)*upperRadius^2 ∧
    ownerArea C-(∑ a,Geometry.UnitDiskVoronoi.VoronoiStarArea.area (ordinary A a))≤(22*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-q)*upperRadius^2 := by
  have qle : (q:ℝ)≤(amount (neighbors d z).card:ℝ)/1000 := by
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hq
  exact budgets_of_loss A h16 Q ho hu hp hz ((mul_le_mul_of_nonneg_right qle (sq_nonneg σ)).trans (original_loss A h16 hp hz)) qmax

end
end DiskCovering.N28.Lower.B16.LowDegree.DeepPayment
