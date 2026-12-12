module

public import DiskCovering.N30.Lower.B15.PositiveCells.BandBudget
meta import DiskCovering.N30.Lower.B15.PositiveCells.BandBudget

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.Radial.BoundaryFaceOrientation DiskCovering.N30.Lower.B15.Annulus
open scoped BigOperators

theorem band_identity : ∀ i : Fin 176,
    let w:=(DiskCovering.N30.Lower.B15.Annulus.entry i).word
    cancels (outerCycle++(cutCycle w).map Prod.swap) (band w)=true ∧
    (band w).length+DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.remaining w=43 := by native_decide

noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

def OwnerTags {r : Row} (S : Source M r) : Prop :=
  ∀ j : Fin 15,let k:=S.pins.number j
    let a:=(original M).val.boundary.owner k
    let b:=(original M).val.boundary.owner ((original M).val.boundary.next k)
    if S.reversed then S.name (DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.right j)=.site a ∧ S.name (DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.left j)=.site b
    else S.name (DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.left j)=.site a ∧ S.name (DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.right j)=.site b

private theorem outer_pairs : outerCycle=(List.finRange 15).map (fun j=>(DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.left j,DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.right j)) := by
  decide +kernel

theorem full_original_area {r : Row} (S : Source M r) (tags : OwnerTags M S) :
    area outerCycle (Z M S.reversed S.name)=∑ f,originalArea M f := by
  rw [←all_face_area M]
  let D:=(original M).val
  let C (k : Fin D.B):=originalCenter M (D.boundary.owner k)
  let v (i : Fin D.B):=cross (C i) (C (D.boundary.next i))
  let z:=Z M S.reversed S.name
  have per (j : Fin 15) : cross (z (DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.left j)) (z (DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.right j))=v (S.pins.number j) := by
    have t:=tags j
    rcases Bool.dichotomy S.reversed with rev|rev
    · simp [rev] at t
      dsimp only [z,Z,D];simp only [rev,t.1,t.2];dsimp [reflect,position,v,C,cross]
    · simp only [rev] at t
      dsimp only [z,Z,D];simp only [rev,t.1,t.2];dsimp [reflect,position,v,C,cross];ring
  rw [outer_pairs]
  change ((List.map (fun e => cross (z e.1) (z e.2))
      ((List.finRange 15).map (fun j=>(DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.left j,DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.right j)))).sum)/2=(1/2)*∑ i,v i
  simp only [List.map_map,Function.comp_def,per]
  rw [←Fin.sum_univ_def,Equiv.sum_comp S.pins.number v]
  ring

theorem face_count (hB : M.diagram.B=15) (hN : M.count≤30) : Fintype.card (original M).val.Face≤43 := by
  let D:=(original M).val
  have eqn:= (diagram_faces D).2
  have hBc : D.B=15:=(congrArg DiskCovering.Geometry.Radial.RadialStrictVoronoiCover.B M.trace_initial).trans hB
  have hcnt : D.m=M.count:=(original M).property
  have facecard : Fintype.card D.Face=D.faces.card:=Fintype.card_coe _
  change Fintype.card D.Face≤43
  omega

def unused {rev : Bool} {I : Site→N M} {w : List ℕ} (B : BandFaces M rev I w) : Finset (original M).val.Face :=
  Finset.univ \ (Finset.univ.image B.index)

/-- The remaining budget uses the signed areas of the actual complementary faces. -/
theorem cut_faces (hB : M.diagram.B=15) (hN : M.count≤30) {r : Row} (S : Source M r)
    (owners : OwnerTags M S) (B : BandFaces M S.reversed S.name r.word) {n : ℕ}
    (hb : cancels (outerCycle++(cutCycle r.word).map Prod.swap) (band r.word)=true)
    (hn : (band r.word).length+n=43) :
    area (cutCycle r.word) (Z M S.reversed S.name)=∑ f∈unused M B,originalArea M f ∧
    (unused M B).card≤n := by
  let D:=(original M).val
  let z:=Z M S.reversed S.name
  let A:=(Finset.univ : Finset (Fin (band r.word).length)).image B.index
  have cost : area outerCycle z=∑ f: D.Face,originalArea M f:=full_original_area M S owners
  have bandArea : area ((band r.word).flatMap boundary) z=∑ f∈A,originalArea M f := by
    rw [band_sum M B]
    dsimp only [A]
    rw [Finset.sum_image]
    intro a _ b _ he;exact B.index.injective he
  have id:=cancellation hb z
  rw [area_add,area_swap,bandArea,cost] at id
  have apart:=Finset.sum_sdiff (Finset.subset_univ A) (f:=originalArea M)
  have ca : A.card=(band r.word).length := by simp [A,Finset.card_image_of_injective _ B.index.injective]
  have remain : (Finset.univ\A).card≤n := by
    have ct:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    rw [Finset.card_univ,ca] at ct
    have allcount : Fintype.card (original M).val.Face≤43:=face_count M hB hN
    omega
  change area (cutCycle r.word) z=∑ f∈Finset.univ\A,originalArea M f ∧ _
  exact ⟨by linarith only [id,apart],remain⟩

theorem cut_upper (hB : M.diagram.B=15) (hN : M.count≤30) {r : Row} (S : Source M r)
    (owners : OwnerTags M S) (B : BandFaces M S.reversed S.name r.word) {n : ℕ}
    (hb : cancels (outerCycle++(cutCycle r.word).map Prod.swap) (band r.word)=true)
    (hn : (band r.word).length+n=43) :
    area (cutCycle r.word) (Z M S.reversed S.name)≤(n:ℝ)*(tri:ℝ)*(radiusCap:ℝ)^2 := by
  obtain ⟨eq,count⟩:=cut_faces M hB hN S owners B hb hn
  have lt : optimalRadius M.count<(radiusCap:ℝ):=radius_bound M
  have le : (optimalRadius M.count)^2≤(radiusCap:ℝ)^2 :=
    sq_le_sq' (by linarith [lt,M.above_fifth]) lt.le
  let G:=(tri:ℝ)*(radiusCap:ℝ)^2
  have cost (f : (original M).val.Face) : originalArea M f≤G:=(face_upper_precise M f).trans
    (mul_le_mul_of_nonneg_left le (by norm_num [tri]))
  have final : ((unused M B).card:ℝ)≤n:=by exact_mod_cast count
  rw [eq,mul_assoc]
  exact le_trans (by simpa using Finset.sum_le_sum (s:=unused M B) (fun f _=>cost f))
    (mul_le_mul_of_nonneg_right final (show 0≤G from mul_nonneg (by norm_num [tri]) (sq_nonneg _)))

/-- An outer ring or a strip needs only the distinct, correctly oriented
original faces of that band. The possibly unknown central patch is paid by
summing the actual unused faces of the same frozen triangulated disk. -/
theorem actual_band_excluded (hB : M.diagram.B=15) (hN : M.count≤30)
    {w : Leg (original M).val→ℝ} (H : Balanced (scaled M) w) (r : Row)
    (hr : checkRow r=true) (paid : DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.affordable r=true)
    (hb : cancels (outerCycle++(cutCycle r.word).map Prod.swap) (band r.word)=true)
    (hn : (band r.word).length+DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.remaining r.word=43)
    (S : Source M r) (owners : OwnerTags M S) (B : BandFaces M S.reversed S.name r.word) : False := by
  let D:=(original M).val
  let z:=Z M S.reversed S.name
  let A:=(Finset.univ : Finset (Fin (band r.word).length)).image B.index
  let G:=(DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.triangleLimit:ℝ)*(radiusCap:ℝ)^2
  have Gpos : 0≤G:=mul_nonneg (by norm_num [DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.triangleLimit]) (sq_nonneg _)
  have lim (f : D.Face) : originalArea M f≤G := by
    have lt : optimalRadius M.count<(radiusCap:ℝ):=radius_bound M
    exact (face_upper M f).trans (mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [M.above_fifth]) lt.le) (by norm_num [DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.triangleLimit]))
  have sumBound (F : Finset D.Face) : (∑ f∈F,originalArea M f)≤F.card*G := by
    simpa using Finset.sum_le_sum (s:=F) (fun f _=>lim f)
  have allcount:=face_count M hB hN
  have cost:=full_original_area M S owners
  obtain ⟨cut,remain⟩:=cut_faces M hB hN S owners B hb hn
  obtain ⟨_,_,_,_,_,hd,_,_⟩:=of_decide_eq_true (Bool.and_eq_true_iff.mp hr).1
  apply DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.exclude r hr paid z
  · intro e he;exact rod_cost M hB H _ _ e (S.incidence e he)
  · intro j hj; have hh:=List.snd_lt_of_mem_zipIdx hj; exact unit M S.pins _ (by omega)
  · rw [cost]
    have h:=sumBound Finset.univ
    rw [Finset.card_univ] at h
    have k : (Fintype.card D.Face:ℝ)≤43:=by exact_mod_cast allcount
    simpa [G,DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.outerLimit,mul_assoc] using h.trans (mul_le_mul_of_nonneg_right k Gpos)
  · have k : ((Finset.univ\A).card:ℝ)≤(DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.remaining r.word:ℝ):=by exact_mod_cast remain
    have bound:=(sumBound (Finset.univ\A)).trans (mul_le_mul_of_nonneg_right k Gpos)
    have bound' : (∑ f∈unused M B,originalArea M f)≤(DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.remaining r.word:ℝ)*G:=by
      simpa only [unused,A,D] using bound
    rw [cut]
    simpa [G,DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.cutLimit,mul_assoc] using bound'
  · exact floor M hB S.pins

theorem actual_annulus_excluded (hB : M.diagram.B=15) (hN : M.count≤30)
    {w : Leg (original M).val→ℝ} (H : Balanced (scaled M) w) (i : Fin 176)
    (S : Source M (DiskCovering.N30.Lower.B15.Annulus.entry i)) (owners : OwnerTags M S)
    (B : BandFaces M S.reversed S.name (DiskCovering.N30.Lower.B15.Annulus.entry i).word) : False :=
  actual_band_excluded M hB hN H _ (DiskCovering.N30.Lower.B15.Annulus.table.property (i.cast DiskCovering.N30.Lower.B15.Annulus.table_size.symm))
    (DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.annulus_affordable i) (band_identity i).1 (band_identity i).2 S owners B

end
end DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows
