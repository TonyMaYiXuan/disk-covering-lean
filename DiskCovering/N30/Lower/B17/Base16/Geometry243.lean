module

public import DiskCovering.N30.Lower.B17.Base16.Geometry234
public import DiskCovering.N30.Lower.B17.Base16.Geometry240
public import DiskCovering.N30.Lower.B17.Base16.Geometry242
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenReduced
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Classical
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=11)

include T in
/-- The original K11 disk belongs to the 2297-model catalogue after excluding
all 2869 supplemental graphs on their actual deep stars and maximal cuts. -/
theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=16) :
    ∃j:Fin 2297,Nonempty (DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk (.original j)) := by
  obtain ⟨C⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.chart M P T hk hm hb
  obtain ⟨k,⟨S⟩⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.physical M P T hk C hm hb
  cases k with
  | original j=>exact ⟨j,⟨S⟩⟩
  | residual j=>
    have one:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourMount.at_most_one M P T hk S hm hb
    obtain ⟨c,align⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadModels.matches j one
    obtain ⟨H⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenAnnulusFrame.physical M P T hk S (DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadModels.table c) align.1 (DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadModels.valid c).1
    exact (DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadPlacement.impossible M P T hk S c H hm hb align).elim

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenReduced
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenQuadBill
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length_sq)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars.Fan DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan
open DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels (V Edge R embed edge core)
open DiskCovering.N30.Lower.B17.Base16.B16.TenBinding (deep)
open DiskCovering.N30.Lower.B17.Base16.B16.TenQuadModels
open scoped BigOperators Classical
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=10)
variable {k:DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.Mdl} (S:DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.Placement M P hk k)
variable (c:Case) (H:DiskCovering.N30.Lower.B17.Base16.B16.TenAnnulusFrame.Reading M P hk S (table c))

theorem labels (i:R) : (H.F i).val={H.v (triple c i).1,H.v (triple c i).2.1,H.v (triple c i).2.2} := by
  rw [H.tags];simp only [table,Finset.image_insert,Finset.image_singleton]

def dist (e:Edge) := DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (H.v e.1) (H.v e.2)

theorem rodEq (x y:V) : dist M P hk S c H (edge x y)=DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.rod D (H.v x) (H.v y) := by
  have e:dist M P hk S c H (edge x y)=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (H.v x) (H.v y):=by
    by_cases h:x≤y
    · simp [dist,edge,min_eq_left h,max_eq_right h]
    · have u:=le_of_not_ge h
      simpa [dist,edge,min_eq_right u,max_eq_left u] using DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.comm D (H.v y) (H.v x)
  rw [e,DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq,div_pow,length_sq]
  rfl

private theorem sideEq (x y:V) : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (H.v x) (H.v y)=dist M P hk S c H (edge x y) := by
  rw [rodEq,DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq,div_pow,length_sq];rfl

include T in
private theorem four (matchRow:agrees k c) :
    (∑i:Fin 4,area (H.F (starRow i)) upperRadius)≤(1/4:ℝ)*∑i:Fin 4,dist M P hk S c H (side c i) := by
  let z:=S.point (deep (center c))
  have inside:=S.inside (center c)
  have n:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.star_degree M P T S.point S.point.injective (DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.faces k) S.originalFaces (deep (center c)) inside
  have degree:DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z=4:=n.symm.trans matchRow.2
  have original:=mem_interiorSites.mp (Finset.mem_sdiff.mp inside).1
  have hstar (j:Fin 4) : (H.F (starRow j)).val={z,H.v (triple c (starRow j)).2.1,H.v (triple c (starRow j)).2.2} := by
    rw [labels,(valid c).2.1 j,H.coreNames]
  have inj : Function.Injective (fun i:Fin 4=>H.F (starRow i)):=H.injective.comp (fun _ _ eq=>Fin.ext (by simpa only [starRow,Fin.val_castAdd] using congrArg Fin.val eq))
  have all : Finset.univ.image (fun i:Fin 4=>H.F (starRow i))=DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center z := by
    apply Finset.eq_of_subset_of_card_le
    · intro f h;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h;rw [mem_star,hstar];simp
    · rw [star_card M.diagram.normalizedCover original,show (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center z).card=4 from degree,
        Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  have each (j:Fin 4) : DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.rod D z (H.F (starRow j))=dist M P hk S c H (side c j) := by
    have n:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourBill.neq ((hstar j) ▸ (H.F (starRow j)).card)
    rw [DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.named D (hstar j) n.1 n.2.1 n.2.2,side,sideEq]
  have price:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.physical D original degree
  rw [←all,Finset.sum_image inj.injOn,Finset.sum_image inj.injOn] at price
  dsimp only [z] at each
  simpa only [each] using price

private theorem each (j:Fin 17) : area (H.F (payRow c j)) upperRadius+
    payment c j (dist M P hk S c H)≤((fee c j).cap:ℝ) := by
  let t:=triple c (payRow c j)
  let f:=H.F (payRow c j)
  have ids:=labels M P hk S c H (payRow c j)
  have n:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourBill.neq (ids ▸ (H.F (payRow c j)).card)
  have props:=((valid c).2.2.2.2.2.2.2.2.1 j)
  have h:=DiskCovering.N30.Lower.B16.K12.TwelveAreaPriceFast.physicalFast D (M.diagram.rho_lt.trans radius_lt_upperRadius) (fee c j)
    (by rw [props.1]) (by rw [props.2.1]) props.2.2.1 (scalar c j) f (x:=H.v t.1) (y:=H.v t.2.1) (z:=H.v t.2.2)
    (by rw [show f.val=_ from ids];simp [t]) (by rw [show f.val=_ from ids];simp [t]) (by rw [show f.val=_ from ids];simp [t])
    n.1 n.2.1 n.2.2
  rw [props.1,props.2.1] at h
  dsimp only [t,f] at h
  simp only [Rat.cast_zero,zero_mul,add_zero,sideEq M P hk S c H] at h
  simp only [payment,DiskCovering.N30.Lower.B17.Base16.B16.TenQuadModels.dot,corners,weights,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one]
  linarith only [h]

include T in
theorem ceiling (matchRow:agrees k c) (baseBound:dist M P hk S c H (base c)≤4) :
    (∑i∈paid c,area (H.F i) upperRadius)+(q:ℝ)*DiskCovering.N30.Lower.B17.Base16.B16.TenQuadModels.dot (fun j=>dist M P hk S c H (cut c j))<34.335 := by
  let d:=dist M P hk S c H
  have valid:=DiskCovering.N30.Lower.B17.Base16.B16.TenQuadModels.valid c
  have n0:0≤(missing c:ℝ):=Rat.cast_nonneg.mpr valid.2.2.2.2.2.2.2.2.2.1
  have miss:=mul_le_mul_of_nonneg_left baseBound n0
  have exactPrice:=charge_sum c d
  have pay:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>each M P hk S c H j)
  rw [Finset.sum_add_distrib] at pay
  have star:=four M P T hk S c H matchRow
  have cap:(∑j:Fin 17,((fee c j).cap:ℝ))+4*(missing c:ℝ)<34.335 := by
    have h:=(Rat.cast_lt (K:=ℝ)).mpr valid.2.2.2.2.2.2.2.2.2.2
    push_cast at h
    linarith only [h]
  have si : Function.Injective starRow:=fun _ _ h=>Fin.ext (by simpa only [starRow,Fin.val_castAdd] using congrArg Fin.val h)
  rw [paid,Finset.sum_union valid.2.2.2.2.1,Finset.sum_image si.injOn,Finset.sum_image (pay_inj c).injOn]
  change _+(q:ℝ)*DiskCovering.N30.Lower.B17.Base16.B16.TenQuadModels.dot (fun j=>d (cut c j))<34.335
  change (∑j:Fin 17,area (H.F (payRow c j)) upperRadius)+(∑j:Fin 17,payment c j d)≤_ at pay
  change _≤(1/4:ℝ)*∑i:Fin 4,d (side c i) at star
  change (missing c:ℝ)*d (base c)≤_ at miss
  linarith only [miss,exactPrice,pay,star,cap]

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenQuadBill
end
