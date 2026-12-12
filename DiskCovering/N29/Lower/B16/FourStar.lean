module

public import DiskCovering.N29.Lower.B16.StarData
public import DiskCovering.N29.Lower.B16.Block
public import DiskCovering.N29.Lower.B16.K9

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenStar
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim ShellPatch face_shoelace_le normalized_edges onBlock positiveOwners)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.UnitDiskVoronoi.VoronoiStarBudget
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchBoundary Geometry.CentralPatch.CentralRootBlock Geometry.FiniteComplex.FiniteLinkEuler Geometry.FiniteComplex.FiniteBoundaryIntegral
open Geometry.Radial.RadialNormalization B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.EightPrice
open scoped BigOperators Classical
noncomputable section

def fourCost : ℝ := 9*(13/10)+(4:ℝ)*B15.Classification.FifteenStarPrice.ceiling-Real.pi

private theorem sample {n : ℕ} {e : Fin n→Point} {ρ : ℝ} (h : NormalizedCover e ρ)
    (root : InteriorVertex e) (P : Data e (originalBlock root)) (x : Fin n)
    (nonowner : x∉unitBoundaryCells e) (size : (faces e (originalBlock root)).card=13)
    (all : ∀ f : IncidentFace e x,f.val∈faces e (originalBlock root))
    (count : Fintype.card (IncidentFace e x)=4) :
    (∑ i,cross (e (P.vertex i)) (e (P.vertex (finRotate P.size i))))≤2*ρ^2*fourCost := by
  let F := faces e (originalBlock root)
  let G := Finset.univ.image (fun f : IncidentFace e x => f.val)
  have sub : G⊆F := by
    intro f hf; obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hf; exact all z
  have card : G.card=4 := by simp [G,Finset.card_image_of_injective _ Subtype.val_injective,count]
  have other : (F \ G).card=9 := by
    have hcard := Finset.card_sdiff_add_card_eq_card sub
    change F.card=13 at size; omega
  have hs := B15.Classification.FifteenStar.star_budget h nonowner
  rw [count] at hs
  have replace : (∑ f∈G,DiskCovering.N29.Lower.Classification.FifteenStar.flux e f)=∑ f : IncidentFace e x,DiskCovering.N29.Lower.Classification.FifteenStar.flux e f.val :=
    Finset.sum_image Subtype.val_injective.injOn
  rw [←replace] at hs
  have ho := Finset.sum_le_sum (s:=F \ G) (fun f _ => face_shoelace_le h f)
  change (∑ f∈F \ G,DiskCovering.N29.Lower.Classification.FifteenStar.flux e f)≤∑ _f∈F \ G,(26/10:ℝ)*ρ^2 at ho
  simp only [Finset.sum_const,other,nsmul_eq_mul,Nat.cast_ofNat] at ho
  let E := fun f : VoronoiFace e => directedEdges (positiveTriangle f)
  let g := fun a : Fin n × Fin n => cross (e a.1) (e a.2)
  have flux := sum_faces_eq_boundary F E g
    (fun f _ f' _ a hf hg => directed_edge_unique h f f' a hf hg) (fun a _ => by dsimp [g,cross]; ring)
  change (∑ f∈F,DiskCovering.N29.Lower.Classification.FifteenStar.flux e f)=(∑ a∈rim e (originalBlock root),g a) at flux
  rw [P.rim_complete,Finset.sum_image (fun i _ j _ he => P.vertex.injective (congrArg Prod.fst he))] at flux
  change (∑ f∈F,DiskCovering.N29.Lower.Classification.FifteenStar.flux e f)=(∑ i,cross (e (P.vertex i)) (e (P.vertex (finRotate P.size i)))) at flux
  rw [←flux]
  have part := Finset.sum_sdiff (f:=DiskCovering.N29.Lower.Classification.FifteenStar.flux e) sub
  unfold fourCost
  push_cast at hs
  linarith only [hs,ho,part]

def StarBound {n m : ℕ} (e : Fin n→Point) (ρ : ℝ) (v : Fin m→Fin n) :=
  (∑ i,cross (e (v i)) (e (v (finRotate m i))))≤2*ρ^2*fourCost

private theorem original {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
    (A : Autonomous d mark r D.labels Q) (hu : r≤(Root.cap:ℝ))
    (attach : n<(positiveOwners d).card+Q.card+4) (hb : (positiveOwners d).card=16)
    (nine : (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1).card=9)
    (size : (onBlock D.labels.1 Q).card=13) {x : Fin n} (no : x∉positiveOwners d)
    (whole : ∀ f∈D.labels.1,x∈f → f⊆Q) (deg : (neighbors D.labels.1 x).card=4) :
    ∃ (v o : Fin 9→Fin n) (a : Lifts 9), NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)
      (positiveOwners d) D.labels.1 v o ∧ NineGeometry d v a ∧ FaceArea d r Q.card v ∧
      (∀ i,0≤(a i).val) ∧ Function.Injective o ∧ StarBound d r v := by
  apply original_nine_positive_with A hu attach (by omega) nine
    (fun _ e ρ v o => Function.Injective o ∧ StarBound e ρ v)
  · intro v o
    by_cases ok : Function.Injective o
    · simp only [ok,true_and,StarBound]
      exact isClosed_le (by fun_prop [cross]) (by fun_prop)
    · simp [ok]
  intro ε e C root P ha small hF hQ hd _
  refine ⟨sixteen_nine_sample hb nine C root P ha small hF hQ hd,?_⟩
  have xr : x∉unitBoundaryCells e := by simpa only [ha.boundary_labels] using no
  have hr : r+2*ε<1/2 := by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at small; linarith
  have count : Fintype.card (IncidentFace e x)=4 := by
    rw [incident_card_eq_neighbor_card ha.normalized xr,←deg]
    congr 1
    ext i
    rw [Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors,mem_neighbors,←hF,normalized_edges C ha.normalized hr]
    exact (pair_mem_voronoiEdges_iff _ x i).symm
  apply sample ha.normalized root P x xr _ _ count
  · have bind : (faces e (originalBlock root)).image Subtype.val=onBlock D.labels.1 Q := by
      ext f
      constructor
      · rintro hf
        obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
        exact Finset.mem_filter.mpr ⟨hF ▸ g.property,hQ ▸ (Finset.mem_filter.mp hg).2⟩
      · intro hf
        obtain ⟨hm,sub⟩ := Finset.mem_filter.mp hf
        exact Finset.mem_image.mpr ⟨⟨f,hF.symm ▸ hm⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hQ.symm ▸ sub⟩,rfl⟩
    rw [←bind,Finset.card_image_of_injective _ Subtype.val_injective] at size
    exact size
  · intro f
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hQ.symm ▸ whole f.val.val (hF ▸ f.val.property) f.property⟩

theorem contradiction {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (B : (positiveOwners d).card=16) (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)
      (positiveOwners d) D.labels.1 v o) (G : NineGeometry d v a)
    (forward : ∀ i,0≤(a i).val) (inj : Function.Injective o) (cap : StarBound d r v) : False := by
  let A := fun i => radial d (v i)*radial d (v (finRotate 9 i))*Real.sin (a i).val
  have hqr : (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)*r≤1 := by norm_num [Root.cap] at hu; norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q]; linarith
  have hq : (0:ℝ)≤DiskCovering.N29.Lower.Classification.EightPrice.q := by norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q]
  have scaled : ((DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)*r)^2≤1 := by simpa using pow_le_pow_left₀ (mul_nonneg hq M.covering.1) hqr 2
  have cost : 0≤2*fourCost := by unfold fourCost; norm_num [B15.Classification.FifteenStarPrice.ceiling]; linarith [Real.pi_lt_d4]
  have upper : ∑ i,A i≤2*fourCost := calc
    _ = ∑ i,(DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)^2*cross (d (v i)) (d (v (finRotate 9 i))) := by
      apply Finset.sum_congr rfl; intro i _
      rw [G.2.1 i]; dsimp [A,radial]; ring
    _ = (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)^2*∑ i,cross (d (v i)) (d (v (finRotate 9 i))) := by rw [Finset.mul_sum]
    _ ≤ (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)^2*(2*r^2*fourCost) := mul_le_mul_of_nonneg_left cap (sq_nonneg _)
    _ = (2*fourCost)*((DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)*r)^2 := by ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left scaled cost
  have tar := DiskCovering.N29.Lower.Classification.SignedShellArea.distinct_budget M hqr L.2.2.1 inj
  rw [B] at tar
  have loc (i : Fin 9) :
      footprint d (o i)+(6/11:ℝ)*(a i).val-(1/33:ℝ)*A i≤(2236/10000:ℝ)+(369/100)/(33/2) := by
    obtain ⟨x,U,xx,_,F⟩ := DiskCovering.N29.Lower.Classification.SignedShellArea.face (D:=D) L G M hqr i
    have h := run_sound (P:=positive) (by norm_num [positive]) (by norm_num [positive]) 24 checked
      (by simpa [vDomain,Exact.Interval.Contains] using owner_domain M hqr (L.2.2.1 i))
      (by
        unfold Exact.Interval.Contains dDomain
        push_cast
        exact ⟨forward i, by linarith only [(abs_le.mp (step_limit (D:=D) M W hu L G
          (DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos (D:=D) L M W hu) i)).2]⟩) F
    unfold DiskCovering.N29.Lower.Classification.EightPrice.Price.Charge at h
    rw [xx] at h
    change DiskCovering.N29.Lower.Classification.TenInnerRadial.beta DiskCovering.N29.Lower.Classification.EightPrice.q _ + _ - _ ≤ _
    dsimp only [A]
    norm_num [positive] at h ⊢
    linarith only [h]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => loc i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,G.1] at total
  unfold fourCost at upper
  norm_num [B15.Classification.FifteenStarPrice.ceiling] at upper
  norm_num at tar total
  linarith only [upper,total,tar,Real.pi_gt_d6]

theorem five_or_more {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
    (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (attach : n<(positiveOwners d).card+Q.card+4)
    (hb : (positiveOwners d).card=16) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (block : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (nine : P.size=9) (size : Q.card=12)
    {z : Fin n} (hz : z∈B15.Classification.FifteenOuter.deep D Q) : 5≤(neighbors D.labels.1 z).card := by
  obtain ⟨four,degree,_⟩ := block.star z hz
  by_contra! low
  have deg : (neighbors D.labels.1 z).card=4 := by omega
  have fcnt := P.face_count
  have central : (onBlock D.labels.1 Q).card=13 := by omega
  have no := Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp hz).1
  have inside (f) (hf : f∈D.labels.1) (zmem : z∈f) : f⊆Q := block.incident_in A hz hf zmem
  obtain ⟨v,o,a,L,G,_,forward,inj,cap⟩ := original A hu attach hb (P.size_eq ▸ nine) central no inside deg
  exact contradiction (D:=D) M W hu hb L G forward inj cap

end
end DiskCovering.N29.Lower.B16.Classification.SixteenStar
