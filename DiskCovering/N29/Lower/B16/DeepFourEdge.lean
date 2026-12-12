module

public import DiskCovering.N29.Lower.B17.K10.PairPrice
public import DiskCovering.N29.Lower.Classification.OriginalScaledTariff
public import DiskCovering.N29.Lower.B16.RingDegree
meta import DiskCovering.N29.Lower.B17.K10.PairPrice
meta import DiskCovering.N29.Lower.B16.RingDegree

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Four
open DiskCovering.N29.Lower.Classification (CappedMinimum FaceSet Orientation PhysicalDiagram Rim cover_radius_pos positiveOwners tripleArea)
open Geometry.Basic (length_nonneg length_sq vsmul)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea B17.K10.Classification.SeventeenTen Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped Classical BigOperators
noncomputable section
variable {n:ℕ} {r:ℝ} {d:Fin n→Point} {mark:Fin n→Rim} {D:PhysicalDiagram d mark r}

theorem raw_edge (M:CappedMinimum 29 n r d) (T:Orientation D.labels) (pos:∀ f,0<tripleArea d (T.val f))
    {g:Finset (Fin n)} (known:g∈D.labels.1) {j k:Fin n} (jmem:j∈g) (kmem:k∈g) (jk:j≠k) :
    sqDist (d j) (d k)/4+raw T d g < (4301/2000)*r^2 := by
  let b:Finset (Fin n):={j,k}
  have remaining:¬g⊆b:=by
    intro sub;have h:=Finset.card_le_card sub;rw [(D.incidences.faces _ known).1,show b.card=2 from Finset.card_pair jk] at h;omega
  obtain ⟨x,xm,rest⟩:=Finset.not_subset.mp remaining
  have ne:x≠j ∧ x≠k:=by simpa [b] using rest
  have rp:=cover_radius_pos M.covering
  have p:=apex_four_edge (DiskCovering.N29.Lower.Classification.OriginalScaled.physical (inv_pos.mpr rp) (by simp [rp.ne']) M T pos known xm jmem kmem ne.1 ne.2 jk)
  have eq:sqDist (DiskCovering.N29.Lower.Classification.OriginalScaled.site r⁻¹ d j) (DiskCovering.N29.Lower.Classification.OriginalScaled.site r⁻¹ d k)=(r⁻¹)^2*sqDist (d j) (d k):=by
    dsimp [sqDist,DiskCovering.N29.Lower.Classification.OriginalScaled.site,vsmul];ring
  rw [eq,DiskCovering.N29.Lower.Classification.OriginalScaled.value] at p
  have product:=mul_lt_mul_of_pos_right p (sq_pos_of_pos rp)
  convert product using 1; field_simp [rp.ne']

def starAt {x:Fin n} (J:DiskCovering.N29.Lower.Classification.FourLink.Ordered D.labels.1 x) (i:Fin 4) : ↥(StarSet D x):=
  ⟨DiskCovering.N29.Lower.Classification.FourLink.faceAt J i,Finset.mem_filter.mpr ⟨J.face i,by simp [DiskCovering.N29.Lower.Classification.FourLink.faceAt]⟩⟩
def adjacentRow {x:Fin n} (J:DiskCovering.N29.Lower.Classification.FourLink.Ordered D.labels.1 x) (S:PairedStar D x) (i:Fin 4):=S.opposite (starAt (D:=D) J i)

theorem paired {x:Fin n} (S:PairedStar D x) (M:CappedMinimum 29 n r d) (T:Orientation D.labels)
    (pos:∀ f,0<tripleArea d (T.val f)) (no:x∉positiveOwners d) (deg:(neighbors D.labels.1 x).card=4)
    (J:DiskCovering.N29.Lower.Classification.FourLink.Ordered D.labels.1 x) (picks:Finset (Fin 4)) :
    (∑ f∈StarSet D x ∪ picks.image (adjacentRow J S),raw T d f)≤
      (4+(2301/2000:ℝ)*picks.card)*r^2 := by
  let z:=fun i:Fin 4=>sqDist (d (J.label i)) (d (J.label (i+1)))/4
  have star : (∑ f∈StarSet D x,raw T d f)≤∑ i,z i:=by
    simpa only [z,←Finset.sum_div] using DiskCovering.N29.Lower.Classification.FourLink.star_links D T d no deg J
  have inj:Function.Injective (adjacentRow J S):=by
    intro i j eq
    have same:=S.opposite.injective eq
    exact (DiskCovering.N29.Lower.Classification.FourLink.ordered_faces D no deg J).1 (congrArg Subtype.val same)
  have diff (i:Fin 4):J.label i≠J.label (i+1):=J.label.injective.ne ((by native_decide:∀ i:Fin 4,i≠i+1) i)
  have xc (i:Fin 4):J.label i≠x:=fun eq=>not_self _ x (eq ▸ J.adjacent i)
  have present (i:Fin 4):J.label i∈adjacentRow J S i ∧ J.label (i+1)∈adjacentRow J S i:=by
    constructor <;> apply S.shared (starAt (D:=D) J i) <;> simp [starAt,DiskCovering.N29.Lower.Classification.FourLink.faceAt,xc]
  have both (i:Fin 4):z i+raw T d (adjacentRow J S i)≤(4301/2000)*r^2:=
    (raw_edge M T pos (S.actual _) (present i).1 (present i).2 (diff i)).le
  have single (i:Fin 4):z i≤r^2:=by
    have ed:=adjacent_of_face (J.face i) (diff i) (by simp) (by simp)
    have h:=pow_le_pow_left₀ (length_nonneg _) (edge_length D M.covering ed) 2
    rw [length_sq] at h
    change sqDist (d (J.label i)) (d (J.label (i+1))) ≤ (2*r)^2 at h
    dsimp [z]
    linarith only [h]
  have cut:=Finset.sum_le_sum (s:=picks) (fun i _=>both i)
  have rest:=Finset.sum_le_sum (s:=Finset.univ \ picks) (fun i _=>single i)
  have cutz:=Finset.sum_sdiff (f:=z) (Finset.subset_univ picks)
  have count:(((Finset.univ \ picks).card:ℕ):ℝ)+(picks.card:ℝ)=4:=by
    exact_mod_cast (by simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ picks) :
      (Finset.univ \ picks).card+picks.card=4)
  have cardr:=congrArg (fun a:ℝ=>a*r^2) count
  have dis:Disjoint (StarSet D x) (picks.image (adjacentRow J S)):=by
    apply Finset.disjoint_left.mpr
    intro f inStar h;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
    exact S.outside _ (Finset.mem_filter.mp inStar).2
  rw [Finset.sum_union dis,Finset.sum_image inj.injOn]
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at cut rest
  nlinarith only [star,cut,rest,cutz,cardr]

theorem original_subset {x:Fin n} (S:PairedStar D x) (M:CappedMinimum 29 n r d) (T:Orientation D.labels)
    (pos:∀ f,0<tripleArea d (T.val f)) (no:x∉positiveOwners d) (deg:(neighbors D.labels.1 x).card=4)
    (J:DiskCovering.N29.Lower.Classification.FourLink.Ordered D.labels.1 x) (picks:Finset (Fin 4)) (G:FaceSet n) (actual:G⊆D.labels.1)
    (paid:StarSet D x ∪ picks.image (adjacentRow J S)⊆G) :
    (∑ f∈G,raw T d f)≤
      ((G.card:ℝ)*(faceCap:ℝ)-(4*(faceCap:ℝ)-4)-picks.card*((faceCap:ℝ)-2301/2000))*r^2 := by
  let U:=StarSet D x ∪ picks.image (adjacentRow J S)
  have rows:=paired S M T pos no deg J picks
  have inj:Function.Injective (adjacentRow J S):=by
    intro i j h;exact (DiskCovering.N29.Lower.Classification.FourLink.ordered_faces D no deg J).1 (congrArg Subtype.val (S.opposite.injective h))
  have dis:Disjoint (StarSet D x) (picks.image (adjacentRow J S)):=by
    apply Finset.disjoint_left.mpr;rintro f m h;obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp h;exact S.outside _ (Finset.mem_filter.mp m).2
  have size:U.card=4+picks.card:=by
    dsimp only [U]
    rw [Finset.card_union_of_disjoint dis,S.degree,deg,Finset.card_image_of_injective _ inj]
  have rest:=Finset.sum_le_sum (s:=G \ U) (fun f h=>raw_cap T M.covering (actual (Finset.mem_sdiff.mp h).1))
  simp only [Finset.sum_const,nsmul_eq_mul] at rest
  have total:=Finset.sum_sdiff (f:=raw T d) paid
  change (∑ f∈G \ U,raw T d f)+(∑ f∈U,raw T d f)=_ at total
  have count:(((G \ U).card:ℕ):ℝ)+(4+picks.card)=(G.card:ℝ):=by
    exact_mod_cast (by simpa only [←size] using Finset.card_sdiff_add_card_eq_card paid :
      (G \ U).card+(4+picks.card)=G.card)
  have scale:=congrArg (fun v:ℝ=>v*(faceCap:ℝ)*r^2) count
  change (∑ f∈U,raw T d f)≤_ at rows
  nlinarith only [total,rows,rest,scale]
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Four
