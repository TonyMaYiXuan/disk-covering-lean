module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarExclusion
public import DiskCovering.N28.Lower.B15.StrictFrame
public import DiskCovering.N28.Lower.B16.LowDegree.DeepPayment
meta import DiskCovering.N28.Lower.B15.StrictFrame
meta import DiskCovering.N28.Lower.B16.LowDegree.DeepPayment

@[expose] public section

namespace DiskCovering.N28.Lower.B15.DeepPrice
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Classification.AnnularReading
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization DiskCovering.N28.Lower.Classification
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree B16.LowDegree.UnmarkedRing Classification.AnnularReading
open DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt cycle)
open DiskCovering.N28.Lower.Energy.Area.BandWords
open scoped BigOperators

def tag (w : Nat) := w*256^9+ascii ":root_735"
def extra : Charge→Bool
  | .upperArea arcs _ c => decide ((arcs=cycle 15 15 ∧ c=39*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-735/1000) ∨
      (arcs=cycle 30 12 ∧ c=12*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-735/1000))
  | _ => false
def check (r : DiskCovering.N28.Lower.Energy.Area.Network.Row) := r.key%256^9 != ascii ":root_735" ||
  r.charges.all (fun q => Classification.AnnularRodRows.test 15 (fun i : Fin 12 => Classification.WordKey.digit 12 (r.key/256^9) i.val) q || extra q)

private theorem checked : DiskCovering.N28.Lower.B15.Ports12.blocks.Forall (fun b => b.2.rows.all check=true) := by
  simp only [DiskCovering.N28.Lower.B15.Ports12.blocks,List.forall_cons]
  repeat' apply And.intro
  all_goals first | exact True.intro | native_decide

private theorem every : ∀ w∈DiskCovering.N28.Lower.B15.WholePorts.residual12,tag w∈DiskCovering.N28.Lower.B15.Ports12.keyGroups.flatten := by native_decide

open scoped Classical
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

include A in
theorem paid {z : Fin 28} (hz : z∈deepSites d) (h15 : C.count=15) (hu : σ≤upperRadius) (hp : PrivateWitnesses d σ)
    (T : Finset (VoronoiFace d)) (large : 1≤T.card) (star : ∀ f : VoronoiFace d,z∈f.val → f∈T)
    {q : ℚ} (qmax : q≤1) (slot : q≤(B16.LowDegree.DeepPayment.amount (neighbors d z).card:ℚ)/1000) :
    (∑ f∈T,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)≤((T.card:ℝ)*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-q)*upperRadius^2 := by
  have bound:=B16.LowDegree.DeepPayment.original_loss_of_count A (by omega) hp hz
  have s := (Rat.cast_le (K := ℝ)).2 slot
  push_cast at s
  have loss := (mul_le_mul_of_nonneg_right s (sq_nonneg σ)).trans bound
  have radial := (sq_le_sq₀ A.diagram.normalized.covering.1 (by norm_num [upperRadius,upperRadiusQ])).mpr hu
  have H := B16.LowDegree.DeepPayment.charge_faces A.diagram.normalized T star
  have exactA : Geometry.UnitDiskVoronoi.VoronoiStarArea.A=3*Real.sqrt 3/4 := rfl
  rw [exactA] at H
  have cap : 3 * Real.sqrt 3 / 4 ≤ (DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap : ℝ) :=
    B16.LowDegree.ElevenShell.StarExclusion.sharp_le_triangleCap
  have scaled := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right cap (sq_nonneg σ)) (show 0 ≤ (T.card : ℝ) by positivity)
  have positive : 0≤(T.card:ℝ)*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-q := by
    have n : (1:ℝ)≤T.card := by exact_mod_cast large
    have m : (q:ℝ)≤1 := by exact_mod_cast qmax
    norm_num [DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap]; linarith
  exact (show (∑ f∈T,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)≤((T.card:ℝ)*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-q)*σ^2 by
    nlinarith only [loss, H, scaled]).trans (mul_le_mul_of_nonneg_left radial positive)

theorem twelve_budget {z : Fin 28} (hz : z∈deepSites d) (h15 : C.count=15) (hu : σ≤upperRadius) (hp : PrivateWitnesses d σ)
    (h12 : A.rim.size=12) (Q : originalBlock A.root=interiorSites d) {q : ℚ} (qmax : q≤1)
    (slot : q≤(B16.LowDegree.DeepPayment.amount (neighbors d z).card:ℚ)/1000) :
    B16.LowDegree.DeepPayment.ownerArea C≤(39*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-q)*upperRadius^2 ∧
    B16.LowDegree.DeepPayment.shellArea A≤(12*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-q)*upperRadius^2 := by
  have count := Geometry.Radial.BoundaryFaceOrientation.face_count C A.diagram.normalized A.diagram.radius_lt_half
  have n : Fintype.card (VoronoiFace d)=39 := by rw [Fintype.card_coe]; omega
  have card := boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h15,←Q] at card
  have patch : (B16.LowDegree.DeepPayment.patch A).card=12 := by
    have mx := A.faces
    let P := B16.LowDegree.DeepPayment.patch A
    have eq : P.image Subtype.val=Geometry.CentralPatch.CentralPatchEuler.faceSets d (originalBlock A.root) := by
      ext f
      constructor
      · intro hf
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hf
        exact Finset.mem_filter.mpr ⟨v.prop,(Finset.mem_filter.mp hv).2⟩
      · rintro hf
        obtain ⟨f₀,fQ⟩ := Finset.mem_filter.mp hf
        exact Finset.mem_image.mpr ⟨⟨f,f₀⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fQ⟩,rfl⟩
    rw [←eq,Finset.card_image_of_injective _ Subtype.val_injective] at mx
    change P.card=12
    omega
  have owner : B16.LowDegree.DeepPayment.ownerArea C=∑ f : VoronoiFace d,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f := by
    rw [B16.LowDegree.DeepPayment.ownerArea,Classification.FaceBudget.owner_eq_faces C A.diagram.normalized A.diagram.radius_lt_half,Finset.sum_div]; rfl
  have all : (Finset.univ : Finset (VoronoiFace d)).card = 39 := Finset.card_univ.trans n
  have first := paid A hz h15 hu hp Finset.univ (by rw [all]; decide) (fun _ _ => Finset.mem_univ _) qmax slot
  have second := paid A hz h15 hu hp (B16.LowDegree.DeepPayment.patch A) (by omega) (B16.LowDegree.DeepPayment.deep_subset A hz) qmax slot
  constructor
  · rw [owner]
    simpa only [all, Nat.cast_ofNat] using first
  · change B16.LowDegree.DeepPayment.outerArea A≤_
    rw [←B16.LowDegree.DeepPayment.patch_sum]
    simpa [patch] using second

theorem degree (h15 : C.count=15) (h12 : A.rim.size=12) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (Q : originalBlock A.root=interiorSites d) (free : DiskCovering.N28.Lower.B15.OwnerChords.Free C h15) (hp : PrivateWitnesses d σ) :
    let m := (neighbors d A.root.val).card
    m=5 ∨ m=6 ∨ m=7 := by
  let m := (neighbors d A.root.val).card
  have hz : A.root.val∈deepSites d := Finset.mem_sdiff.mpr ⟨A.root.prop,A.rootDeep⟩
  have h₀ := interior_degree_at_least_four A.diagram.normalized hp A.root.val (mem_interiorSites.mp A.root.property)
  have inc : neighbors d A.root.val⊆(interiorSites d).erase A.root.val := fun _ hx =>
    Finset.mem_erase.mpr ⟨(mem_neighbors.mp hx).1.symm,deep_neighbor_interior A.root.prop A.rootDeep (mem_neighbors.mp hx)⟩
  have n:=Finset.card_le_card inc
  rw [Finset.card_erase_of_mem A.root.property] at n
  have num:=boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h15] at num
  have dom : 4≤m ∧ m≤12 := by dsimp [m]; omega
  obtain ⟨mlo,mhi⟩ := dom
  change m=5 ∨ m=6 ∨ m=7
  by_contra bad
  have threshold : (735/1000:ℚ)≤(B16.LowDegree.DeepPayment.amount m:ℚ)/1000 := by
    interval_cases m <;> first
    | exact (bad (by decide)).elim
    | norm_num [B16.LowDegree.DeepPayment.amount]
  obtain ⟨own,shell⟩ := twelve_budget A hz h15 hu.le hp h12 Q (by norm_num) threshold
  obtain ⟨rev,S,hit⟩ := (DiskCovering.N28.Lower.B15.StrictFrame.words A h15 hu hn hp).2.2 h12
  let ho := DiskCovering.N28.Lower.B15.OwnerChords.no_outer_triangle h15 free
  obtain ⟨O,F⟩ := actual_faces A S h15 (by decide) Q ho
  obtain ⟨b,hb,r,hr,id,denied⟩ := DiskCovering.N28.Lower.B15.Ports12.at_key _ (every _ hit)
  have cs := List.all_eq_true.mp (List.forall_iff_forall_mem.mp checked b hb) r hr
  have chars : ascii ":root_735"<256^9 := by decide
  have suffix : r.key%256^9=ascii ":root_735" := by
    rw [id, tag]
    exact Nat.mul_add_mod_of_lt chars
  have code : r.key/256^9=appendDigits "" (word A S) := by rw [id,tag,Nat.mul_comm _ (256^_),Nat.mul_add_div (by positivity),Nat.div_eq_of_lt chars,Nat.add_zero]
  let g := fun j : Fin 12 => A.advance (S.map j)
  have dec : (fun i : Fin 12 => Classification.WordKey.digit 12 (r.key/256^9) i.val)=g := by
    funext i; rw [code]
    exact Classification.WordKey.of_digits g (fun j => by have := DiskCovering.N28.Lower.B15.OwnerClusters.advance_le_three A h15 hn Q (S.map j); dsimp [g]; omega) i
  simp only [check,suffix,bne_self_eq_false,Bool.false_or,dec] at cs
  apply denied (Classification.AnnularRodRows.point A S O)
  intro q hq
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp cs q hq) with usual|extra₀
  · exact Classification.AnnularRodRows.physical A S O (by decide) h15 hu.le hn F q usual
  cases q with
  | upperArea arcs w cap =>
    rcases of_decide_eq_true (p:=(arcs=cycle 15 15 ∧ cap=39*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-735/1000) ∨
      (arcs=cycle 30 12 ∧ cap=12*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-735/1000)) extra₀ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · change DiskCovering.N28.Lower.Energy.Area.Network.area _ _≤_
      rw [Classification.AnnularRodRows.cycle_area A S O _ (Classification.AnnularRodRows.owner A S O (by decide)),area_read O (fun j => d (C.owner j))]
      simp only [←(boundary_next_eq_finRotate C)]; push_cast
      have radius_eq : (U : ℝ) = upperRadius := rfl
      rw [radius_eq]
      simpa only [B16.LowDegree.DeepPayment.ownerArea, Rat.cast_div, Rat.cast_ofNat] using own
    · change DiskCovering.N28.Lower.Energy.Area.Network.area _ _≤_
      rw [Classification.AnnularRodRows.cycle_area A S O _ (Classification.AnnularRodRows.rim A S O (by decide)),area_read S (fun j => d (A.rim.vertex j))]
      push_cast
      have radius_eq : (U : ℝ) = upperRadius := rfl
      rw [radius_eq]
      simpa only [B16.LowDegree.DeepPayment.shellArea, Rat.cast_div, Rat.cast_ofNat] using shell
  | _ => contradiction

end
end DiskCovering.N28.Lower.B15.DeepPrice
