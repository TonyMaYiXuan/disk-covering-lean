module

public import DiskCovering.N30.Lower.B17.Base16.Geometry215
meta import DiskCovering.N30.Lower.B17.Base16.Geometry215
public import DiskCovering.N30.Lower.B17.Base16.Geometry234
meta import DiskCovering.N30.Lower.B17.Base16.Geometry234
public import DiskCovering.N30.Lower.B17.Base16.Geometry240
meta import DiskCovering.N30.Lower.B17.Base16.Geometry240
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadBill
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length_sq)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars.Fan DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels (V Edge R embed edge core)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (deep)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadModels
open scoped BigOperators
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=11)
variable {k:DiskCovering.N30.Lower.B17.Base16.B16.ElevenResidual.Model} (S:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk k)
variable (c:Case) (H:DiskCovering.N30.Lower.B17.Base16.B16.ElevenAnnulusFrame.Reading M P hk S (table c))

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
  have n:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.star_degree M P T S.point S.point.injective k.faces S.originalFaces (deep (center c)) inside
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
  simp [payment,DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadModels.dot,corners,weights]
  linarith only [h]

include T in
theorem ceiling (matchRow:agrees k c) (baseBound:dist M P hk S c H (base c)≤4) :
    (∑i∈paid c,area (H.F i) upperRadius)+(q:ℝ)*DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadModels.dot (fun j=>dist M P hk S c H (cut c j))<34.335 := by
  let d:=dist M P hk S c H
  have valid:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadModels.valid c
  have n0:0≤(missing c:ℝ):=Rat.cast_nonneg.mpr valid.2.2.2.2.2.2.2.2.2.1
  have miss:=mul_le_mul_of_nonneg_left baseBound n0
  have exactPrice:=charge_sum c d
  have pay:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>each M P hk S c H j)
  rw [Finset.sum_add_distrib] at pay
  have star:=four M P T hk S c H matchRow
  have cap:(∑j:Fin 17,((fee c j).cap:ℝ))+4*(missing c:ℝ)<34.335 := by
    have h:=(Rat.cast_lt (K:=ℝ)).mpr valid.2.2.2.2.2.2.2.2.2.2;push_cast at h;linarith only [h]
  have si : Function.Injective starRow:=fun _ _ h=>Fin.ext (by simpa only [starRow,Fin.val_castAdd] using congrArg Fin.val h)
  unfold paid
  rw [Finset.sum_union valid.2.2.2.2.1,Finset.sum_image si.injOn,Finset.sum_image (pay_inj c).injOn]
  change _+(q:ℝ)*DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadModels.dot (fun j=>d (cut c j))<34.335
  change (∑j:Fin 17,area (H.F (payRow c j)) upperRadius)+(∑j:Fin 17,payment c j d)≤_ at pay
  change _≤(1/4:ℝ)*∑i:Fin 4,d (side c i) at star
  change (missing c:ℝ)*d (base c)≤_ at miss
  linarith only [miss,exactPrice,pay,star,cap]

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadBill
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenAnnulusFrame
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.B16.StarFaceGeometry Separator.SmallSide
open DiskCovering.N30.Lower.B17.Base16.B16.TenBinding (I Z shell deep slot)
open DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels
open scoped BigOperators
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=10)
variable {k:DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.Mdl} (S:DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.Placement M P hk k)

def ownerIndex (j:I) : Fin P.size :=
  if (S.action)%2=1 then (slot S.start S.action (j+1)).cast hk.symm else (slot S.start S.action j).cast hk.symm

structure Reading (table:R→Finset V) where
  v : V→Fin M.diagram.m
  F : R→M.diagram.Face
  tags : ∀i,(F i).val=(table i).image v
  injective : Function.Injective F
  central : Finset.univ.image (fun j:Fin 16=>F (core j))=layer D (Q D) 3
  collar : Finset.univ.image (fun j:I=>F (rim j))=layer D (Q D) 2
  owner : ∀j:I,sector D (Finset.univ\Q D) (F (rim j))=angleAt (v (DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.owner j)) (F (rim j))
  coreNames : ∀j:Z,v (embed j)=S.point j
  outerNames : ∀j:I,v (DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.owner j)=P.support (ownerIndex M P hk S j)
  coreUnique : ∀j:Z,∀a:V,v a=v (embed j) ↔ a=embed j

include T S in
theorem physical (table:R→Finset V)
    (align:(Finset.univ:Finset (Fin 16)).image (fun i=>table (core i))=(DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.faces k).image (Finset.image embed))
    (outer:∀j:I,table (rim j)={owner j,embed (shell j),embed (shell (j+1))}) :
    Nonempty (Reading M P hk S table) := by
  let idx:=fun j:I=>(slot S.start S.action j).cast hk.symm
  let rev:=decide ((S.action)%2=1)
  let id:=fun j:I=>if rev then idx (j+1) else idx j
  let O:=fun j:I=>P.outsideFace (id j)
  let ow:=fun j:I=>P.support (id j)
  let sh:=fun j:I=>S.point (shell j)
  let v:=fun j:V=>if h:j.val<14 then S.point ⟨j.val,h⟩ else ow ⟨(j.val-14)%10, Nat.mod_lt _ (by decide)⟩
  have firstV (j:Z) : v (embed j)=S.point j:=dite_eq_left j.isLt
  have lastV (j:I) : v (DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.owner j)=ow j := by
    simp [v,DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.owner,Fin.val_natAdd,Nat.mod_eq_of_lt j.isLt]
  have si (j:I) : sh j=P.vertex (idx j):=S.rim_order j
  have rotate (a:I) : finRotate P.size (a.cast hk.symm)=((a+1).cast hk.symm) := by
    apply Fin.ext
    simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,Fin.val_add,Fin.val_one,hk]
  have io : Function.Injective idx := by
    intro a b eq
    have same:=(si a).trans ((congrArg P.vertex eq).trans (si b).symm)
    exact Fin.ext (by simpa only [shell,Fin.val_castAdd] using congrArg Fin.val (S.point.injective same))
  have id_inj:Function.Injective id := by
    intro i j eq
    by_cases back:rev=true
    · exact add_right_cancel (io (show idx (i+1)=idx (j+1) by simpa [id,back] using eq))
    · exact io (by simpa [id,back] using eq)
  have id_on := (Fintype.bijective_iff_injective_and_card id).mpr ⟨id_inj,by simp [hk]⟩
  have step (j:I) : if rev then finRotate P.size (id j)=idx j else finRotate P.size (id j)=idx (j+1) := by
    by_cases c : (S.action)%2=1
    · simp only [id,rev,decide_eq_true c,↓reduceIte,idx,rotate,TenBinding.slot,ite_eq_left c]
      apply congrArg (fun t:I=>t.cast hk.symm)
      abel
    · simp only [id,rev,decide_eq_false c,Bool.false_eq_true,↓reduceIte,idx,rotate,TenBinding.slot,ite_eq_right c]
      apply congrArg (fun t:I=>t.cast hk.symm)
      abel
  have extFaces (j:I) : (O j).val={ow j,sh j,sh (j+1)} := by
    rw [show (O j).val=_ from P.outside_vertices (id j),si,si]
    have rel:=step j
    by_cases back:rev=true
    · simp only [back,↓reduceIte] at rel
      rw [rel];simp only [id,back,↓reduceIte,ow];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
    · simp only [back,Bool.false_eq_true,↓reduceIte] at rel
      rw [rel];simp only [ow,id,back,Bool.false_eq_true,↓reduceIte];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
  have original : ((Finset.univ:Finset (Fin 16)).image (fun i=>table (core i))).image (Finset.image v)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root) := by
    rw [align,Finset.image_image]
    have eq : (Finset.image v) ∘ (Finset.image embed)=Finset.image S.point := by
      funext f;rw [Function.comp_apply,Finset.image_image];apply Finset.image_congr;intro j _;exact firstV j
    rw [eq,S.originalFaces]
  have has (j:Fin 16) : (table (core j)).image v∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root) :=
    original ▸ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let inner:=fun j:Fin 16=>(⟨(table (core j)).image v,(Finset.mem_filter.mp (has j)).1⟩:M.diagram.Face)
  let F:=fun i:R=>if h:i.val<16 then inner ⟨i.val,h⟩ else O ⟨(i.val-16)%10, Nat.mod_lt _ (by decide)⟩
  have first (j:Fin 16) : F (core j)=inner j:=dite_eq_left j.isLt
  have last (j:I) : F (DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.rim j)=O j := by
    have hlt : ¬(DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.rim j).val<16 := by change ¬(16+j.val<16);omega
    dsimp only [F];rw [dite_eq_right hlt];congr 1;ext
    change ((16+j.val)-16)%10=j.val;simp [Nat.mod_eq_of_lt j.isLt]
  have ids (i:R) : (F i).val=(table i).image v := by
    by_cases h:i.val<16
    · have eq : i=core ⟨i.val,h⟩:=Fin.ext rfl
      rw [eq,first]
    · let j:I:=⟨i.val-16,by have := i.isLt;omega⟩
      have eq:i=DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.rim j:=Fin.ext (by change i.val=16+(i.val-16);omega)
      rw [eq,last,extFaces,outer j]
      simp only [Finset.image_insert,Finset.image_singleton,firstV,lastV,sh]
  have central : Finset.univ.image (fun j:Fin 16=>F (core j))=layer D (Q D) 3 := by
    ext f
    rw [core_iff]
    have inc : f.val∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root) ↔ f.val⊆Q D := by
      simp only [DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets,Finset.mem_filter,f.prop,true_and,T.full]
    rw [←inc,←original,Finset.image_image]
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
    exact ⟨fun ⟨j,e⟩=>⟨j,(ids _).symm.trans (congrArg Subtype.val e)⟩,fun ⟨j,e⟩=>⟨j,Subtype.ext ((ids _).trans e)⟩⟩
  have collar : Finset.univ.image (fun j:I=>F (rim j))=layer D (Q D) 2 := by
    ext f
    simp only [Finset.mem_image,Finset.mem_univ,true_and,layer,Finset.mem_filter]
    change (∃ a, F (rim a) = f) ↔ (f.val ∩ interiorSites M.diagram.center).card = 2
    rw [←T.full,two_iff_rim M P T.full f]
    exact ⟨fun ⟨j,e⟩=>⟨id j,(last j ▸ e).symm⟩,fun ⟨j,e⟩=>by obtain ⟨t,rfl⟩:=id_on.2 j;exact ⟨t,(last t).trans e.symm⟩⟩
  have sz:=T.marked.shape.faces
  have census:=T.marked.shape.partition
  have split:=T.partition
  rw [←DiskCovering.N30.Lower.B16.Individual.RimFlux.count_eq D] at sz
  have szC : (layer D (Q D) 3).card=16 := by
    rw [show layer D (Q D) 3=faces M.diagram.center (originalBlock M.root) by ext f;simp only [core_iff,faces,Finset.mem_filter,Finset.mem_univ,true_and,T.full]]
    omega
  have szR : (layer D (Q D) 2).card=10 := by
    change (Finset.univ.filter (fun f:M.diagram.Face=>(f.val∩interiorSites M.diagram.center).card=2)).card=10
    rw [←T.full,two_count M P T.full,hk]
  have all : Finset.univ.image F=layer D (Q D) 3∪layer D (Q D) 2 := by
    rw [←central,←collar,show (Finset.univ:Finset R)=Finset.univ.image core∪Finset.univ.image rim by decide,
      Finset.image_union,Finset.image_image,Finset.image_image]
    rfl
  have count : (Finset.univ.image F).card=(Finset.univ:Finset R).card := by
    rw [all,Finset.card_union_of_disjoint (by
      apply Finset.disjoint_left.mpr
      intro f hi ho
      have c:=(Finset.mem_filter.mp hi).2
      have r:=(Finset.mem_filter.mp ho).2
      omega),szC,szR]
    decide
  have inj:Function.Injective F:=fun i j e=>Finset.card_image_iff.mp count (Finset.mem_univ i) (Finset.mem_univ j) e
  have unique (x:Z) (j:V) : v j=v (embed x) ↔ j=embed x := by
    classical
    constructor
    · intro eq
      rw [firstV] at eq
      by_cases z:j.val<14
      · let u:Z:=⟨j.val,z⟩
        have ju:j=embed u:=Fin.ext rfl
        rw [ju,firstV] at eq
        exact ju.trans (congrArg embed (S.point.injective eq))
      · have outside:v j∈unitBoundaryCells M.diagram.center:=by
          dsimp only [v];rw [dite_eq_right z];exact P.support_outer _
        have all:∀a:Z,(∃j:I,a=shell j) ∨ ∃j:Fin 4,a=deep j:=by decide
        rcases all x with ⟨a,rfl⟩|⟨a,rfl⟩
        · have mem:=Finset.mem_filter.mp (site_mem M P hk (slot S.start S.action a))
          exact (mem_interiorSites.mp mem.1 (S.rim_order a ▸ eq ▸ outside)).elim
        · exact (mem_interiorSites.mp (Finset.mem_sdiff.mp (S.inside a)).1 (eq ▸ outside)).elim
    · rintro rfl;rfl
  have own (j:I) : sector D (Finset.univ\Q D) (F (rim j))=angleAt (v (owner j)) (F (rim j)) := by
    rw [last,lastV,sector_on,extFaces]
    have int (i:I) : sh i∈Q D:=show sh i∈interiorSites M.diagram.center from T.full ▸ (si i).symm ▸ (Finset.mem_inter.mp (P.vertex_mem (idx i))).1
    have out:ow j∉Q D:=fun h=>mem_interiorSites.mp h (P.support_outer _)
    have single : ({ow j,sh j,sh (j+1)}:Finset _)∩(Finset.univ\Q D)={ow j} := by
      ext u
      simp only [Finset.mem_inter,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨e|e|e,h⟩
        · exact e
        · exact (h (e.symm ▸ int j)).elim
        · exact (h (e.symm ▸ int (j+1))).elim
      · rintro rfl;exact ⟨Or.inl rfl,out⟩
    rw [single,Finset.sum_singleton]
  refine ⟨⟨v,F,ids,inj,central,collar,own,firstV,?_,unique⟩⟩
  intro j;rw [lastV];by_cases cho:(S.action)%2=1 <;> simp [ownerIndex,ow,id,rev,idx,cho]

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenAnnulusFrame
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenRecognition
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Base16.B16.TenForm (I J Form Label colorAt around ends)
open DiskCovering.N30.Lower.B17.Base16.B16.TenCore (Kind)
open DiskCovering.N30.Lower.B17.Base16.B16.TenGeometry (degree fours)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell (bands ears)
open DiskCovering.N30.Lower.B17.Base16.Separator.SmallSide (middle)
open DiskCovering.N30.Lower.B17.Base16.B16.TenRidges (slots shared)
open scoped BigOperators

def baseOK (A:Finset I) : Prop := (bands A).image Prod.fst=A ∧
  ((bands A).filter (fun u=>u.2.val=3)).card≤1
instance (A:Finset I) : Decidable (baseOK A):=by unfold baseOK;infer_instance

def viable (F:Form) : Prop :=
  (∀e∈slots F.kind,(ends F e).card=2-(shared F.kind e.1 e.2).card) ∧
  (∀j:J,4≤degree F j ∧ degree F j≤9) ∧ (fours F).card≤2 ∧
  (∀e∈slots F.kind,e.1∈fours F → e.2∉fours F) ∧ (TenForm.code F).card=16
instance (F:Form) : Decidable (viable F):=by unfold viable;infer_instance

def checkForm (F:Form) : Bool := TenIndex.verifies F || !decide (viable F)

def setMask (A : Finset I) : ℕ := ∑ i ∈ A, 2 ^ i.val
def rotSet (A : Finset I) (k : I) : Finset I := A.image (· - k)
def isCanon (A : Finset I) : Bool :=
  (List.finRange 10).all fun k => decide (setMask A ≤ setMask (rotSet A k))

def pop10 (x : ℕ) : ℕ :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1) + ((x >>> 4) &&& 1) +
  ((x >>> 5) &&& 1) + ((x >>> 6) &&& 1) + ((x >>> 7) &&& 1) + ((x >>> 8) &&& 1) + ((x >>> 9) &&& 1)

def slotsData : Kind → List (J × J × ℕ)
  | .diamond => [(0,1,1),(0,2,0),(0,3,1),(1,2,1),(2,3,1)]
  | .paw => [(0,1,1),(0,2,1),(1,2,1),(2,3,2)]
  | .path => [(0,1,2),(1,2,2),(2,3,2)]
  | .claw => [(0,1,2),(0,2,2),(0,3,2)]

def baseDeg : Kind → ℕ × ℕ × ℕ × ℕ
  | .diamond => (4, 3, 4, 3)
  | .paw => (3, 3, 5, 2)
  | .path => (2, 4, 4, 2)
  | .claw => (6, 2, 2, 2)

def baseDegAt (t : Kind) (d : J) : ℕ :=
  let (d0, d1, d2, d3) := baseDeg t
  match d.val with | 0 => d0 | 1 => d1 | 2 => d2 | _ => d3

def modelArr : Kind → Array J
  | .diamond => #[0,1,2,3]
  | .paw => #[0,1,2,3,2]
  | .path => #[0,1,2,3,2,1]
  | .claw => #[0,1,0,2,0,3]

def setBit4 (bit : ℕ) (c : J) (p : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match c.val with
  | 0 => (p.1 ||| bit, p.2.1, p.2.2.1, p.2.2.2)
  | 1 => (p.1, p.2.1 ||| bit, p.2.2.1, p.2.2.2)
  | 2 => (p.1, p.2.1, p.2.2.1 ||| bit, p.2.2.2)
  | _ => (p.1, p.2.1, p.2.2.1, p.2.2.2 ||| bit)

def get4 (c : J) (p : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  match c.val with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | _ => p.2.2.2

def stepViable (t : Kind) (actMask : ℕ) (b : ℕ) (rev : Bool) :
    ℕ → ℕ → List J → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | _, _, [], m0, m1, m2, m3, c0, c1, c2, c3 =>
    if c0 < 4 || c0 > 9 || c1 < 4 || c1 > 9 || c2 < 4 || c2 > 9 || c3 < 4 || c3 > 9 then false
    else
      let f0 := if c0 == 4 then 1 else 0
      let f1 := if c1 == 4 then 1 else 0
      let f2 := if c2 == 4 then 1 else 0
      let f3 := if c3 == 4 then 1 else 0
      if f0 + f1 + f2 + f3 > 2 then false
      else
        let getF (c : J) : Bool := match c.val with | 0 => c0 == 4 | 1 => c1 == 4 | 2 => c2 == 4 | _ => c3 == 4
        let getM (c : J) : ℕ := get4 c (m0, m1, m2, m3)
        (slotsData t).all fun (e1, e2, need) =>
          !(getF e1 && getF e2) && (pop10 (getM e1 &&& getM e2) == need)
  | idx, pref, h :: rest, m0, m1, m2, m3, c0, c1, c2, c3 =>
    let hv := h.val
    if !actMask.testBit idx then
      stepViable t actMask b rev (idx + 1) (pref + hv) rest m0 m1 m2 m3 c0 c1 c2 c3
    else
      let len := TenContour.length t
      let mod := modelArr t
      let bit := 1 <<< idx
      let colAt (j : ℕ) : J :=
        let pos := (pref + j) % len
        let k := (if rev then b + len - pos else b + pos) % len
        mod.getD k 0
      let lastCol := colAt hv
      let c0' := if lastCol.val == 0 then c0 + 1 else c0
      let c1' := if lastCol.val == 1 then c1 + 1 else c1
      let c2' := if lastCol.val == 2 then c2 + 1 else c2
      let c3' := if lastCol.val == 3 then c3 + 1 else c3
      let p0 := setBit4 bit (colAt 0) (m0, m1, m2, m3)
      let p1 := if hv ≥ 1 then setBit4 bit (colAt 1) p0 else p0
      let p2 := if hv ≥ 2 then setBit4 bit (colAt 2) p1 else p1
      let p3 := if hv ≥ 3 then setBit4 bit (colAt 3) p2 else p2
      stepViable t actMask b rev (idx + 1) (pref + hv) rest p3.1 p3.2.1 p3.2.2.1 p3.2.2.2 c0' c1' c2' c3'

def fastViable (t : Kind) (actMask : ℕ) (l : List J) (b : Fin 6) (rev : Bool) : Bool :=
  let (d0, d1, d2, d3) := baseDeg t
  stepViable t actMask b.val rev 0 0 l 0 0 0 0 d0 d1 d2 d3

def checkRow (t : Kind) (A : Finset I) (actMask : ℕ) (hasQuad : Bool) (l : List J) (b : Fin 6) (rev : Bool) : Bool :=
  if !fastViable t actMask l b rev then true
  else
    let h := TenLayouts.readDigits l
    checkForm ⟨t, A, h, b, rev, id, false⟩ &&
      (if hasQuad then checkForm ⟨t, A, h, b, rev, id, true⟩ else true)

def chart (t : Kind) (A : Finset I) : Bool :=
  if baseOK A ∧ isCanon A = true then
    let actMask := setMask A
    let hasQuad := decide ((bands A).filter (fun u => u.2.val = 3)).Nonempty
    (TenLayouts.layouts A (List.finRange 10) (TenContour.length t)).all
      (fun l : List J => ((Finset.univ : Finset (Fin 6)).filter (fun i => i.val < TenContour.length t)).checkAll
        (fun b => (Finset.univ : Finset Bool).checkAll (fun r => checkRow t A actMask hasQuad l b r)))
  else true

def atlas (t : Kind) := (Finset.univ : Finset I).powerset.checkAll (chart t)

set_option maxRecDepth 1000000 in
theorem diamonds : atlas .diamond=true := by native_decide

set_option maxRecDepth 1000000 in
theorem paws : atlas .paw=true := by native_decide

set_option maxRecDepth 1000000 in
theorem paths : atlas .path=true := by native_decide

set_option maxRecDepth 1000000 in
theorem claws : atlas .claw=true := by native_decide

theorem verified (t : Kind) : atlas t=true := by
  cases t
  · exact diamonds
  · exact paws
  · exact paths
  · exact claws

private theorem add_eq_or_of_disj_bits (a b : ℕ) (h : ∀ k, (a.testBit k && b.testBit k) = false) :
    a + b = (a ||| b) := by
  induction ha : a + b using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    subst ha
    by_cases h0 : a = 0
    · subst h0; simp
    by_cases hb0 : b = 0
    · subst hb0; simp
    have hk0 := h 0
    simp only [Nat.testBit_zero, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hk0
    have hdiv : a / 2 + b / 2 < a + b := by omega
    have hrec : a / 2 + b / 2 = (a / 2 ||| b / 2) := ih (a / 2 + b / 2) hdiv (a / 2) (b / 2) (fun k => by
      have hk := h (k + 1)
      simpa only [Nat.testBit_succ] using hk) rfl
    have hor_div : (a ||| b) / 2 = (a / 2 ||| b / 2) := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_div_two, Nat.testBit_or, Nat.testBit_or, Nat.testBit_div_two, Nat.testBit_div_two]
    have hor_mod : (a ||| b) % 2 = a % 2 + b % 2 := by
      have hm : decide ((a ||| b) % 2 = 1) = (decide (a % 2 = 1) || decide (b % 2 = 1)) := by
        simpa only [Nat.testBit_zero] using Nat.testBit_or a b 0
      have ha2 : a % 2 < 2 := Nat.mod_lt _ (by decide)
      have hb2 : b % 2 < 2 := Nat.mod_lt _ (by decide)
      have ho2 : (a ||| b) % 2 < 2 := Nat.mod_lt _ (by decide)
      rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with hma | hma <;>
        rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hmb | hmb <;>
        rcases (by omega : (a ||| b) % 2 = 0 ∨ (a ||| b) % 2 = 1) with hmo | hmo <;>
        simp_all
    have hstep1 : a + b = 2 * (a / 2 + b / 2) + (a % 2 + b % 2) := by omega
    have hstep2 : (a ||| b) = 2 * ((a ||| b) / 2) + (a ||| b) % 2 := by omega
    rw [hstep1, hstep2, hor_div, hor_mod, hrec]

private theorem testBit_one_shiftLeft (k j : ℕ) : (1 <<< k).testBit j = decide (j = k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hjk : j = k
  · subst hjk; simp
  · by_cases hle : k ≤ j
    · cases hm : j - k with
      | zero => omega
      | succ m => simp [hle, hjk, Nat.testBit_succ]
    · simp [hle, hjk]

private theorem get4_setBit4_ne (k j : ℕ) (hne : j ≠ k) (c col : J) (p : ℕ × ℕ × ℕ × ℕ) :
    (get4 c (setBit4 (1 <<< k) col p)).testBit j = (get4 c p).testBit j := by
  rcases p with ⟨a0, a1, a2, a3⟩
  have hz : (1 <<< k).testBit j = false := by rw [testBit_one_shiftLeft]; exact decide_eq_false hne
  fin_cases c <;> fin_cases col <;> simp [get4, setBit4, Nat.testBit_or, hz]

private theorem get4_setBit4_eq (k : ℕ) (c col : J) (p : ℕ × ℕ × ℕ × ℕ) :
    (get4 c (setBit4 (1 <<< k) col p)).testBit k = ((get4 c p).testBit k || decide (col = c)) := by
  rcases p with ⟨a0, a1, a2, a3⟩
  have ho : (1 <<< k).testBit k = true := by rw [testBit_one_shiftLeft]; simp
  fin_cases c <;> fin_cases col <;> simp [get4, setBit4, Nat.testBit_or, ho]

private theorem get4_ite_setBit4_ne (k j : ℕ) (hne : j ≠ k) (cond : Prop) [Decidable cond]
    (c col : J) (p : ℕ × ℕ × ℕ × ℕ) :
    (get4 c (if cond then setBit4 (1 <<< k) col p else p)).testBit j = (get4 c p).testBit j := by
  by_cases hc : cond <;> simp [hc, get4_setBit4_ne k j hne]

private theorem setMask_testBit (A : Finset I) (i : I) :
    (setMask A).testBit i.val = decide (i ∈ A) := by
  have hsum : ∀ (s : Finset I) (j : I), (∑ x ∈ s, 2 ^ x.val).testBit j.val = decide (j ∈ s) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro j; simp
    | insert a s ha ih =>
      intro j
      rw [Finset.sum_insert ha]
      have hdisj : ∀ k, ((2 ^ a.val).testBit k && (∑ x ∈ s, 2 ^ x.val).testBit k) = false := by
        intro k
        by_cases hk : k = a.val
        · subst hk
          have h1 := ih a
          simp only [ha, decide_false] at h1
          simp [h1]
        · simp [Ne.symm hk]
      rw [add_eq_or_of_disj_bits _ _ hdisj, Nat.testBit_or, Nat.testBit_two_pow, ih j]
      by_cases hja : j = a
      · subst hja; simp
      · have hne : a.val ≠ j.val := fun h => hja (Fin.ext h.symm)
        simp [hja, hne]
  exact hsum A i

private theorem pop10_eq (m : ℕ) :
    pop10 m = ((Finset.univ : Finset I).filter fun i => m.testBit i.val = true).card := by
  have hbit : ∀ k, (m >>> k) &&& 1 = if m.testBit k then 1 else 0 := by
    intro k
    have h1 : (m >>> k) &&& 1 = (m >>> k) % 2 := Nat.and_one_is_mod _
    have hlt : (m >>> k) % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [Nat.testBit, h1]
    rcases (by omega : (m >>> k) % 2 = 0 ∨ (m >>> k) % 2 = 1) with hz | ho
    · simp [hz]
    · simp [ho]
  have hbit0 : m &&& 1 = if m.testBit 0 then 1 else 0 := by
    have := hbit 0; simpa using this
  have hsum : (∑ i : I, if m.testBit i.val = true then 1 else 0) =
      ((Finset.univ : Finset I).filter fun i => m.testBit i.val = true).card := by
    simp [Finset.sum_boole]
  rw [← hsum, Fin.sum_univ_def]
  have hlist : (List.finRange 10).map (fun i : I => if m.testBit i.val = true then 1 else 0) =
      ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℕ).map (fun i => if m.testBit i = true then 1 else 0) := rfl
  rw [hlist]
  simp only [pop10, hbit0, hbit, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  omega

private theorem modelArr_getD (t : Kind) (k : ℕ) :
    (modelArr t).getD k 0 = (TenTape.model t).getD k 0 := by
  cases t <;> rcases k with _ | _ | _ | _ | _ | _ | k <;> rfl

private theorem atModel_eq_col (t : Kind) (rev : Bool) (b pref j : ℕ) :
    let len := TenContour.length t
    let pos := (pref + j) % len
    (modelArr t).getD ((if rev then b + len - pos else b + pos) % len) 0 =
      TenTape.atModel t rev b ((pref + j) % len) := by
  dsimp only
  rw [modelArr_getD, TenTape.atModel]
  have hlen : 0 < TenContour.length t := by cases t <;> decide
  have hmod : ((pref + j) % TenContour.length t) % TenContour.length t = (pref + j) % TenContour.length t :=
    Nat.mod_eq_of_lt (Nat.mod_lt _ hlen)
  rw [hmod]

private theorem base_degree_eq (F : Form) (hA : baseOK F.active)
    (hports : ∀ e ∈ slots F.kind, (ends F e).card = 2 - (shared F.kind e.1 e.2).card)
    (d : J) :
    degree F d = baseDegAt F.kind d + (F.active.filter fun s => colorAt F s (F.hops s) = d).card := by
  have h_shell : ((TenForm.shellFaces F Sum.inl).filter fun f => Sum.inr d ∈ f) = ∅ := by
    ext f; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hf hd
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hd
    exact Sum.inl_ne_inr hx
  have h_disj_mi : Disjoint (TenForm.mixed F Sum.inl Sum.inr) (TenForm.inside F Sum.inl Sum.inr) := by
    apply Finset.disjoint_left.mpr
    intro f hm hi
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨e, he, hfe⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hfe
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2.1
    have hne : e.1 ≠ e.2 := ne_of_lt hlt
    have h1 : Sum.inr e.1 ∈ ({Sum.inl u.1, Sum.inl (u.1 + u.2), Sum.inr (colorAt F u.1 (F.hops u.1))} : Finset Label) := by
      rw [← hq]; simp
    have h2 : Sum.inr e.2 ∈ ({Sum.inl u.1, Sum.inl (u.1 + u.2), Sum.inr (colorAt F u.1 (F.hops u.1))} : Finset Label) := by
      rw [← hq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, false_or] at h1 h2
    exact hne (h1.trans h2.symm)
  have h_disj_sm : Disjoint ((TenForm.shellFaces F Sum.inl).filter fun f => Sum.inr d ∈ f)
      ((TenForm.mixed F Sum.inl Sum.inr).filter fun f => Sum.inr d ∈ f) := by
    rw [h_shell]; exact Finset.disjoint_empty_left _
  have h_split : degree F d =
      ((TenForm.mixed F Sum.inl Sum.inr).filter fun f => Sum.inr d ∈ f).card +
      ((TenForm.inside F Sum.inl Sum.inr).filter fun f => Sum.inr d ∈ f).card := by
    unfold degree TenForm.code TenForm.table
    rw [Finset.filter_union, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨by rw [h_shell]; exact Finset.disjoint_empty_left _, Finset.disjoint_filter_filter h_disj_mi⟩),
      Finset.card_union_of_disjoint h_disj_sm, h_shell, Finset.card_empty, zero_add]
  have h_band_fst : ∀ u ∈ bands F.active, ∀ v ∈ bands F.active, u.1 = v.1 → u = v := by
    intro u hu v hv heq
    have hu' := of_decide_eq_true (Finset.mem_filter.mp hu).2
    have hv' := of_decide_eq_true (Finset.mem_filter.mp hv).2
    rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
    dsimp only at heq; subst heq
    by_contra hne
    have h2ne : u2.val ≠ v2.val := fun h => hne (by congr 1; exact Fin.ext h)
    have hmid : ∀ (a b : I), 1 ≤ a.val → a.val < b.val → b.val ≤ 3 → a ∈ middle b := by
      decide
    rcases lt_or_gt_of_ne h2ne with hlt | hgt
    · exact hv'.2.2.2.2 u2 (hmid u2 v2 hu'.1 hlt hv'.2.1) hu'.2.2.2.1
    · exact hu'.2.2.2.2 v2 (hmid v2 u2 hv'.1 hgt hu'.2.1) hv'.2.2.2.1
  have h_mixed_inj : Set.InjOn (fun u : TenForm.Band =>
      ({Sum.inl u.1, Sum.inl (u.1 + u.2), Sum.inr (colorAt F u.1 (F.hops u.1))} : Finset Label)) (bands F.active) := by
    intro u hu v hv heq
    dsimp only at heq
    have hu' := of_decide_eq_true (Finset.mem_filter.mp hu).2
    have hv' := of_decide_eq_true (Finset.mem_filter.mp hv).2
    have hu1 : Sum.inl u.1 ∈ ({Sum.inl v.1, Sum.inl (v.1 + v.2), Sum.inr (colorAt F v.1 (F.hops v.1))} : Finset Label) := by
      rw [← heq]; simp
    have hu2 : Sum.inl (u.1 + u.2) ∈ ({Sum.inl v.1, Sum.inl (v.1 + v.2), Sum.inr (colorAt F v.1 (F.hops v.1))} : Finset Label) := by
      rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at hu1 hu2
    rcases hu1 with h1 | h1
    · exact h_band_fst u hu v hv h1
    · rcases hu2 with h2 | h2
      · have hsum0 : u.2 + v.2 = 0 := by
          have : u.1 + (u.2 + v.2) = u.1 + 0 := by rw [← add_assoc, h2, ← h1, add_zero]
          exact add_left_cancel this
        have hval := congrArg Fin.val hsum0
        have : (u.2.val + v.2.val) % 10 = 0 := hval
        omega
      · have : u.2 = 0 := by
          have : u.1 + u.2 = u.1 + 0 := by rw [add_zero]; exact h2.trans h1.symm
          exact add_left_cancel this
        have := congrArg Fin.val this; omega
  have h_mixed : ((TenForm.mixed F Sum.inl Sum.inr).filter fun f => Sum.inr d ∈ f).card =
      (F.active.filter fun s => colorAt F s (F.hops s) = d).card := by
    unfold TenForm.mixed
    rw [Finset.filter_image, Finset.card_image_of_injOn (h_mixed_inj.mono (Finset.filter_subset _ _))]
    have hpred : (bands F.active).filter (fun u => Sum.inr d ∈ ({Sum.inl u.1, Sum.inl (u.1 + u.2), Sum.inr (colorAt F u.1 (F.hops u.1))} : Finset Label)) =
        (bands F.active).filter (fun u => colorAt F u.1 (F.hops u.1) = d) := by
      ext u; simp [eq_comm]
    rw [hpred]
    have hfst_inj : Set.InjOn Prod.fst (bands F.active) := fun u hu v hv h => h_band_fst u hu v hv h
    rw [← Finset.card_image_of_injOn (hfst_inj.mono (Finset.filter_subset _ _))]
    congr 1
    ext s
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨hu, hcol⟩, rfl⟩
      exact ⟨hA.1 ▸ Finset.mem_image_of_mem Prod.fst hu, hcol⟩
    · rintro ⟨hs, hcol⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hA.1.symm ▸ hs)
      exact ⟨u, ⟨hu, hcol⟩, rfl⟩
  let ddd : Finset (Finset Label) :=
    (slots F.kind).biUnion fun e => (shared F.kind e.1 e.2).image fun q => ({Sum.inr e.1, Sum.inr e.2, Sum.inr q} : Finset Label)
  let dds : Finset (Finset Label) :=
    (slots F.kind).biUnion fun e => (ends F e).image fun s => ({Sum.inr e.1, Sum.inr e.2, Sum.inl s} : Finset Label)
  have h_in_eq : TenForm.inside F Sum.inl Sum.inr = ddd ∪ dds := by
    ext f; simp only [TenForm.inside, ddd, dds, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨e, he, q, hq, rfl⟩
      rcases hq with ⟨x, hx, rfl⟩ | ⟨s, hs, rfl⟩
      · exact Or.inl ⟨e, he, x, hx, rfl⟩
      · exact Or.inr ⟨e, he, s, hs, rfl⟩
    · rintro (⟨e, he, x, hx, rfl⟩ | ⟨e, he, s, hs, rfl⟩)
      · exact ⟨e, he, Sum.inr x, Or.inl ⟨x, hx, rfl⟩, rfl⟩
      · exact ⟨e, he, Sum.inl s, Or.inr ⟨s, hs, rfl⟩, rfl⟩
  have h_disj_dd : Disjoint ddd dds := by
    apply Finset.disjoint_left.mpr
    intro f h1 h2
    obtain ⟨e1, _, hf1⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hf1
    obtain ⟨e2, _, hf2⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨s, _, eq2⟩ := Finset.mem_image.mp hf2
    have hs : Sum.inl s ∈ ({Sum.inr e1.1, Sum.inr e1.2, Sum.inr q} : Finset Label) := by
      rw [← eq2]; simp
    simp at hs
  have h_dds_card : (dds.filter fun f => Sum.inr d ∈ f).card =
      ∑ e ∈ (slots F.kind).filter (fun e => e.1 = d ∨ e.2 = d), (ends F e).card := by
    have h_part : dds.filter (fun f => Sum.inr d ∈ f) =
        ((slots F.kind).filter (fun e => e.1 = d ∨ e.2 = d)).biUnion fun e =>
          (ends F e).image fun s => ({Sum.inr e.1, Sum.inr e.2, Sum.inl s} : Finset Label) := by
      ext f
      simp only [dds, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨e, he, s, hs, rfl⟩, hd⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, or_false] at hd
        exact ⟨e, ⟨he, hd.imp Eq.symm Eq.symm⟩, s, hs, rfl⟩
      · rintro ⟨e, ⟨he, hd⟩, s, hs, rfl⟩
        refine ⟨⟨e, he, s, hs, rfl⟩, ?_⟩
        rcases hd with rfl | rfl <;> simp
    rw [h_part, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro e _
      apply Finset.card_image_of_injOn
      intro s1 _ s2 _ heq
      dsimp only at heq
      have h1 : Sum.inl s1 ∈ ({Sum.inr e.1, Sum.inr e.2, Sum.inl s2} : Finset Label) := by rw [← heq]; simp
      simpa using h1
    · intro e1 he1 e2 he2 hne
      apply Finset.disjoint_left.mpr
      intro f hf1 hf2
      obtain ⟨s1, _, rfl⟩ := Finset.mem_image.mp hf1
      obtain ⟨s2, _, eq2⟩ := Finset.mem_image.mp hf2
      have h1lt : e1.1 < e1.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he1).1).2.1
      have h2lt : e2.1 < e2.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he2).1).2.1
      have ha : Sum.inr e1.1 ∈ ({Sum.inr e2.1, Sum.inr e2.2, Sum.inl s2} : Finset Label) := by rw [eq2]; simp
      have hb : Sum.inr e1.2 ∈ ({Sum.inr e2.1, Sum.inr e2.2, Sum.inl s2} : Finset Label) := by rw [eq2]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, or_false] at ha hb
      have : e1 = e2 := by
        rcases e1 with ⟨a1, b1⟩; rcases e2 with ⟨a2, b2⟩
        dsimp only at h1lt h2lt ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | omega
      exact hne this
  have h_inside : ((TenForm.inside F Sum.inl Sum.inr).filter fun f => Sum.inr d ∈ f).card = baseDegAt F.kind d := by
    rw [h_in_eq, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h_disj_dd), h_dds_card]
    have hsum : (∑ e ∈ (slots F.kind).filter (fun e => e.1 = d ∨ e.2 = d), (ends F e).card) =
        ∑ e ∈ (slots F.kind).filter (fun e => e.1 = d ∨ e.2 = d), (2 - (shared F.kind e.1 e.2).card) :=
      Finset.sum_congr rfl fun e he => hports e (Finset.mem_filter.mp he).1
    rw [hsum]
    change (((slots F.kind).biUnion fun e => (shared F.kind e.1 e.2).image fun q =>
        ({Sum.inr e.1, Sum.inr e.2, Sum.inr q} : Finset Label)).filter fun f => Sum.inr d ∈ f).card +
      (∑ e ∈ (slots F.kind).filter (fun e => e.1 = d ∨ e.2 = d), (2 - (shared F.kind e.1 e.2).card)) = baseDegAt F.kind d
    cases F.kind <;> fin_cases d <;> decide
  rw [h_split, h_mixed, h_inside, add_comm]

private theorem layouts_length {A : Finset I} {is : List I} {r : ℕ} {l : List J}
    (hl : l ∈ TenLayouts.layouts A is r) : l.length = is.length := by
  induction is generalizing r l with
  | nil =>
    unfold TenLayouts.layouts at hl
    split at hl <;> simp at hl
    subst hl; rfl
  | cons i is ih =>
    unfold TenLayouts.layouts at hl
    obtain ⟨x, _, h2⟩ := List.mem_flatMap.mp hl
    obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp h2
    simp [ih hxs]

private theorem fastViable_of_viable {t : Kind} {A : Finset I} {l : List J} {b : Fin 6} {rev flip : Bool}
    (hA : baseOK A) (hlen : l.length = 10)
    (hv : viable ⟨t, A, TenLayouts.readDigits l, b, rev, id, flip⟩) :
    fastViable t (setMask A) l b rev = true := by
  let F : Form := ⟨t, A, TenLayouts.readDigits l, b, rev, id, flip⟩
  have hports := hv.1
  have hdegs := hv.2.1
  have hfours := hv.2.2.1
  have hsep := hv.2.2.2.1
  let h := TenLayouts.readDigits l
  have hstep : ∀ (k : ℕ) (hk : k ≤ 10) (m0 m1 m2 m3 c0 c1 c2 c3 : ℕ),
      (∀ (c : J) (s : I), s.val < k →
        (match c.val with | 0 => m0 | 1 => m1 | 2 => m2 | _ => m3).testBit s.val = decide (c ∈ around F s)) →
      (∀ (c : J) (s : I), k ≤ s.val →
        (match c.val with | 0 => m0 | 1 => m1 | 2 => m2 | _ => m3).testBit s.val = false) →
      (∀ (d : J), (match d.val with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3) =
        baseDegAt t d + ((A.filter fun s => s.val < k ∧ colorAt F s (h s) = d)).card) →
      stepViable t (setMask A) b.val rev k (TenTape.prefix h k) (l.drop k) m0 m1 m2 m3 c0 c1 c2 c3 = true := by
    intro k hk
    have hrec : ∀ (n : ℕ) (hk : k + n = 10) (m0 m1 m2 m3 c0 c1 c2 c3 : ℕ),
        (∀ (c : J) (s : I), s.val < k →
          (get4 c (m0, m1, m2, m3)).testBit s.val = decide (c ∈ around F s)) →
        (∀ (c : J) (s : I), k ≤ s.val →
          (get4 c (m0, m1, m2, m3)).testBit s.val = false) →
        (∀ (d : J), (match d.val with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3) =
          baseDegAt t d + ((A.filter fun s => s.val < k ∧ colorAt F s (h s) = d)).card) →
        stepViable t (setMask A) b.val rev k (TenTape.prefix h k) (l.drop k) m0 m1 m2 m3 c0 c1 c2 c3 = true := by
      intro n
      induction n generalizing k with
      | zero =>
        intro hk m0 m1 m2 m3 c0 c1 c2 c3 hm_lt _ hc
        have hk10 : k = 10 := by omega
        subst hk10
        have hdrop : l.drop 10 = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop]
        unfold stepViable
        have hdeg_eq : ∀ d : J, (match d.val with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3) = degree F d := by
          intro d
          rw [hc d, base_degree_eq F hA hports d]
          congr 2; ext s; simp only [Finset.mem_filter, s.isLt, true_and]; rfl
        have hd0 := hdeg_eq 0; have hd1 := hdeg_eq 1; have hd2 := hdeg_eq 2; have hd3 := hdeg_eq 3
        dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hd0 hd1 hd2 hd3
        change c0 = degree F 0 at hd0; change c1 = degree F 1 at hd1
        change c2 = degree F 2 at hd2; change c3 = degree F 3 at hd3
        have hb0 : 4 ≤ degree F 0 ∧ degree F 0 ≤ 9 := hdegs 0
        have hb1 : 4 ≤ degree F 1 ∧ degree F 1 ≤ 9 := hdegs 1
        have hb2 : 4 ≤ degree F 2 ∧ degree F 2 ≤ 9 := hdegs 2
        have hb3 : 4 ≤ degree F 3 ∧ degree F 3 ≤ 9 := hdegs 3
        have hrange : (c0 < 4 || c0 > 9 || c1 < 4 || c1 > 9 || c2 < 4 || c2 > 9 || c3 < 4 || c3 > 9) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
        rw [hrange]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hfcount : (if c0 == 4 then 1 else 0) + (if c1 == 4 then 1 else 0) +
            (if c2 == 4 then 1 else 0) + (if c3 == 4 then 1 else 0) = (fours F).card := by
          have : (fours F).card = ∑ d : J, if degree F d = 4 then 1 else 0 := by
            simp [fours, Finset.sum_boole]
          rw [this, Fin.sum_univ_four]
          simp [hd0, hd1, hd2, hd3]
        have hfok : decide ((if c0 == 4 then 1 else 0) + (if c1 == 4 then 1 else 0) +
            (if c2 == 4 then 1 else 0) + (if c3 == 4 then 1 else 0) > 2) = false := by
          rw [hfcount]; exact decide_eq_false (Nat.not_lt_of_ge hfours)
        change (if ((if c0 == 4 then 1 else 0) + (if c1 == 4 then 1 else 0) +
            (if c2 == 4 then 1 else 0) + (if c3 == 4 then 1 else 0) > 2) then false else _) = true
        rw [ite_eq_right (of_decide_eq_false hfok)]
        apply List.all_eq_true.mpr
        intro ⟨e1, e2, need⟩ hmem
        have hslot : (e1, e2) ∈ slots t ∧ need = 2 - (shared t e1 e2).card := by
          cases t
          · simp only [slotsData, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
            rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
          · simp only [slotsData, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
            rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
          · simp only [slotsData, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
            rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
          · simp only [slotsData, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
            rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
        have hgf : ∀ c : J, (match c.val with | 0 => c0 == 4 | 1 => c1 == 4 | 2 => c2 == 4 | _ => c3 == 4) =
            decide (c ∈ fours F) := by
          intro c; fin_cases c
          · change (c0 == 4) = decide ((0 : J) ∈ fours F); exact Bool.eq_iff_iff.mpr (by simp [fours, hd0])
          · change (c1 == 4) = decide ((1 : J) ∈ fours F); exact Bool.eq_iff_iff.mpr (by simp [fours, hd1])
          · change (c2 == 4) = decide ((2 : J) ∈ fours F); exact Bool.eq_iff_iff.mpr (by simp [fours, hd2])
          · change (c3 == 4) = decide ((3 : J) ∈ fours F); exact Bool.eq_iff_iff.mpr (by simp [fours, hd3])
        have hnot4 : !((match e1.val with | 0 => c0 == 4 | 1 => c1 == 4 | 2 => c2 == 4 | _ => c3 == 4) &&
            (match e2.val with | 0 => c0 == 4 | 1 => c1 == 4 | 2 => c2 == 4 | _ => c3 == 4)) = true := by
          rw [hgf e1, hgf e2]
          by_cases h1 : e1 ∈ fours F
          · have h2 : e2 ∉ fours F := hsep (e1, e2) hslot.1 h1
            simp [h1, h2]
          · simp [h1]
        have hpop : pop10 (get4 e1 (m0, m1, m2, m3) &&&
            get4 e2 (m0, m1, m2, m3)) = (ends F (e1, e2)).card := by
          rw [pop10_eq]; congr 1; ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, Bool.and_eq_true,
            hm_lt e1 s s.isLt, hm_lt e2 s s.isLt, decide_eq_true_eq, ends]
        have hpe := hports (e1, e2) hslot.1
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨hnot4, by rw [hpop, hslot.2]; exact hpe⟩
      | succ n ih =>
        intro hk m0 m1 m2 m3 c0 c1 c2 c3 hm_lt hm_ge hc
        have hklt : k < 10 := by omega
        let sk : I := ⟨k, hklt⟩
        have hdrop : l.drop k = h sk :: l.drop (k + 1) := by
          have hk' : k < l.length := by omega
          rw [List.drop_eq_getElem_cons hk']
          have hget : l[k] = h sk := by
            simp only [h, TenLayouts.readDigits, sk, List.getD_eq_getElem _ _ hk']
          rw [hget]
        rw [hdrop]
        unfold stepViable
        have hpref_next : TenTape.prefix h k + (h sk).val = TenTape.prefix h (k + 1) := by
          rw [TenTape.prefix]
          have : (⟨k % 10, Nat.mod_lt _ (by decide)⟩ : I) = sk := Fin.ext (Nat.mod_eq_of_lt hklt)
          rw [this]
        have hbit : (setMask A).testBit k = decide (sk ∈ A) := setMask_testBit A sk
        by_cases hmem : sk ∈ A
        · have hbt : (!(setMask A).testBit k) = false := by rw [hbit, decide_eq_true hmem]; rfl
          simp only [hbt, Bool.false_eq_true, ↓reduceIte]
          apply Eq.mp (congrArg (fun p => stepViable t (setMask A) b.val rev (k + 1) p _ _ _ _ _ _ _ _ _ = true) hpref_next.symm)
          refine ih (k := k + 1) (by omega) (by omega) _ _ _ _ _ _ _ _ ?_ ?_ ?_
          · intro c s hs
            have hcol : ∀ (j : ℕ) (hj : j ≤ (h sk).val),
                (modelArr t).getD ((if rev then b.val + TenContour.length t - (TenTape.prefix h k + j) % TenContour.length t
                  else b.val + (TenTape.prefix h k + j) % TenContour.length t) % TenContour.length t) 0 =
                colorAt F sk ⟨j, lt_of_le_of_lt hj (h sk).isLt⟩ := by
              intro j hj
              rw [atModel_eq_col]
              rfl
            by_cases hsk : s.val < k
            · have hne : s.val ≠ k := by omega
              rw [get4_ite_setBit4_ne k s.val hne, get4_ite_setBit4_ne k s.val hne,
                get4_ite_setBit4_ne k s.val hne, get4_setBit4_ne k s.val hne]
              exact hm_lt c s hsk
            · have heq : s = sk := Fin.ext (by change s.val = k; omega)
              subst heq
              have hold := hm_ge c sk (le_refl k)
              have hhv := (h sk).isLt
              have h0 : (modelArr t).getD ((if rev then b.val + TenContour.length t - (TenTape.prefix h k + 0) % TenContour.length t
                  else b.val + (TenTape.prefix h k + 0) % TenContour.length t) % TenContour.length t) 0 = colorAt F sk 0 :=
                hcol 0 (Nat.zero_le _)
              have hval_cases : (h sk).val = 0 ∨ (h sk).val = 1 ∨ (h sk).val = 2 ∨ (h sk).val = 3 := by omega
              rcases hval_cases with hv0 | hv1 | hv2 | hv3
              · simp only [hv0, show ¬(0 ≥ 1) by omega, show ¬(0 ≥ 2) by omega, show ¬(0 ≥ 3) by omega, ↓reduceIte]
                rw [get4_setBit4_eq, hold, Bool.false_or, h0]
                apply Bool.eq_iff_iff.mpr
                simp only [decide_eq_true_eq, around, F, hmem, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro eq; exact ⟨0, by change (0 : ℕ) ≤ (h sk).val; omega, eq⟩
                · rintro ⟨j, hj, eq⟩
                  have hj0 : j = 0 := Fin.ext (by change j.val ≤ (h sk).val at hj; omega)
                  subst hj0; exact eq
              · have h1 := hcol 1 (by omega)
                simp only [hv1, show (1 ≥ 1) by omega, show ¬(1 ≥ 2) by omega, show ¬(1 ≥ 3) by omega, ↓reduceIte]
                rw [get4_setBit4_eq, get4_setBit4_eq, hold, Bool.false_or, h0, h1]
                apply Bool.eq_iff_iff.mpr
                simp only [Bool.or_eq_true, decide_eq_true_eq, around, F, hmem, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro (eq | eq)
                  · exact ⟨0, by change (0 : ℕ) ≤ (h sk).val; omega, eq⟩
                  · exact ⟨1, by change (1 : ℕ) ≤ (h sk).val; omega, eq⟩
                · rintro ⟨j, hj, eq⟩
                  change j.val ≤ (h sk).val at hj
                  have : j = 0 ∨ j = 1 := by fin_cases j <;> simp at hj ⊢ <;> omega
                  rcases this with rfl | rfl <;> simp [eq]
              · have h1 := hcol 1 (by omega); have h2 := hcol 2 (by omega)
                simp only [hv2, show (2 ≥ 1) by omega, show (2 ≥ 2) by omega, show ¬(2 ≥ 3) by omega, ↓reduceIte]
                rw [get4_setBit4_eq, get4_setBit4_eq, get4_setBit4_eq, hold, Bool.false_or, h0, h1, h2]
                apply Bool.eq_iff_iff.mpr
                simp only [Bool.or_eq_true, decide_eq_true_eq, around, F, hmem, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ((eq | eq) | eq)
                  · exact ⟨0, by change (0 : ℕ) ≤ (h sk).val; omega, eq⟩
                  · exact ⟨1, by change (1 : ℕ) ≤ (h sk).val; omega, eq⟩
                  · exact ⟨2, by change (2 : ℕ) ≤ (h sk).val; omega, eq⟩
                · rintro ⟨j, hj, eq⟩
                  change j.val ≤ (h sk).val at hj
                  have : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp at hj ⊢; omega
                  rcases this with rfl | rfl | rfl <;> simp [eq]
              · have h1 := hcol 1 (by omega); have h2 := hcol 2 (by omega); have h3 := hcol 3 (by omega)
                simp only [hv3, show (3 ≥ 1) by omega, show (3 ≥ 2) by omega, show (3 ≥ 3) by omega, ↓reduceIte]
                rw [get4_setBit4_eq, get4_setBit4_eq, get4_setBit4_eq, get4_setBit4_eq, hold, Bool.false_or, h0, h1, h2, h3]
                apply Bool.eq_iff_iff.mpr
                simp only [Bool.or_eq_true, decide_eq_true_eq, around, F, hmem, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro (((eq | eq) | eq) | eq)
                  · exact ⟨0, by change (0 : ℕ) ≤ (h sk).val; omega, eq⟩
                  · exact ⟨1, by change (1 : ℕ) ≤ (h sk).val; omega, eq⟩
                  · exact ⟨2, by change (2 : ℕ) ≤ (h sk).val; omega, eq⟩
                  · exact ⟨3, by change (3 : ℕ) ≤ (h sk).val; omega, eq⟩
                · rintro ⟨j, _, rfl⟩
                  fin_cases j <;> simp
          · intro c s hs
            have hne : s.val ≠ k := by omega
            rw [get4_ite_setBit4_ne k s.val hne, get4_ite_setBit4_ne k s.val hne,
              get4_ite_setBit4_ne k s.val hne, get4_setBit4_ne k s.val hne]
            exact hm_ge c s (by omega)
          · intro d
            have hlast : (modelArr t).getD ((if rev then b.val + TenContour.length t - (TenTape.prefix h k + (h sk).val) % TenContour.length t
                else b.val + (TenTape.prefix h k + (h sk).val) % TenContour.length t) % TenContour.length t) 0 =
                colorAt F sk (h sk) := by
              rw [atModel_eq_col]; rfl
            have hcard : (A.filter fun s => s.val < k + 1 ∧ colorAt F s (h s) = d).card =
                (A.filter fun s => s.val < k ∧ colorAt F s (h s) = d).card +
                (if colorAt F sk (h sk) = d then 1 else 0) := by
              by_cases hcd : colorAt F sk (h sk) = d
              · have heq : (A.filter fun s => s.val < k + 1 ∧ colorAt F s (h s) = d) =
                    insert sk (A.filter fun s => s.val < k ∧ colorAt F s (h s) = d) := by
                  ext s; simp only [Finset.mem_filter, Finset.mem_insert]
                  constructor
                  · rintro ⟨hsA, hlt, hc'⟩
                    by_cases hsk' : s.val < k
                    · exact Or.inr ⟨hsA, hsk', hc'⟩
                    · exact Or.inl (Fin.ext (by change s.val = k; omega))
                  · rintro (rfl | ⟨hsA, hlt, hc'⟩)
                    · exact ⟨hmem, by change k < k + 1; omega, hcd⟩
                    · exact ⟨hsA, by omega, hc'⟩
                rw [heq, Finset.card_insert_of_notMem (by simp [sk]), ite_eq_left hcd]
              · have heq : (A.filter fun s => s.val < k + 1 ∧ colorAt F s (h s) = d) =
                    (A.filter fun s => s.val < k ∧ colorAt F s (h s) = d) := by
                  ext s; simp only [Finset.mem_filter]
                  constructor
                  · rintro ⟨hsA, hlt, hc'⟩
                    refine ⟨hsA, ?_, hc'⟩
                    by_contra hge
                    have : s = sk := Fin.ext (by change s.val = k; omega)
                    subst this; exact hcd hc'
                  · rintro ⟨hsA, hlt, hc'⟩; exact ⟨hsA, by omega, hc'⟩
                rw [heq, ite_eq_right hcd, add_zero]
            have hcd := hc d
            rw [hcard, ← add_assoc, ← hcd]
            simp only [hlast]
            generalize colorAt F sk (h sk) = lc
            fin_cases d <;> fin_cases lc <;> rfl
        · have hbt : (!(setMask A).testBit k) = true := by rw [hbit, decide_eq_false hmem]; rfl
          simp only [hbt, ↓reduceIte]
          rw [hpref_next]
          refine ih (k := k + 1) (by omega) (by omega) _ _ _ _ _ _ _ _ ?_ ?_ ?_
          · intro c s hs
            by_cases hsk : s.val < k
            · exact hm_lt c s hsk
            · have heq : s = sk := Fin.ext (by change s.val = k; omega)
              subst heq
              rw [hm_ge c sk (le_refl k)]
              simp [around, F, hmem]
          · intro c s hs; exact hm_ge c s (by omega)
          · intro d
            rw [hc d]
            congr 2; ext s; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hsA, hlt, hc'⟩; exact ⟨hsA, by omega, hc'⟩
            · rintro ⟨hsA, hlt, hc'⟩
              refine ⟨hsA, ?_, hc'⟩
              by_contra hge
              have : s = sk := Fin.ext (by change s.val = k; omega)
              subst this; exact hmem hsA
    exact hrec (10 - k) (by omega)
  unfold fastViable
  exact hstep 0 (Nat.zero_le 10) 0 0 0 0 (baseDeg t).1 (baseDeg t).2.1 (baseDeg t).2.2.1 (baseDeg t).2.2.2
    (fun _ _ h => absurd h (Nat.not_lt_zero _))
    (fun c _ _ => by fin_cases c <;> simp)
    (fun d => by cases t <;> fin_cases d <;> simp [baseDeg, baseDegAt])

private theorem prefix_eq_sum (h : I → J) (n : ℕ) (hn : n ≤ 10) :
    TenTape.prefix h n = ∑ j ∈ Finset.range n, (h ⟨j % 10, Nat.mod_lt _ (by decide)⟩).val := by
  induction n with
  | zero => simp [TenTape.prefix]
  | succ n ih => rw [TenTape.prefix, Finset.sum_range_succ, ih (by omega)]

private theorem fin10_sub_val (u k : I) :
    (u - k).val = if k.val ≤ u.val then u.val - k.val else u.val + 10 - k.val := by
  fin_cases u <;> fin_cases k <;> decide

private theorem prefix_shift (h : I → J) (len : ℕ) (hspan : (∑ i : I, (h i).val) = len) (k i : I) :
    (TenTape.prefix h k.val + TenTape.prefix (fun u => h (u + k)) i.val) % len =
      TenTape.prefix h (i + k).val % len := by
  rw [prefix_eq_sum h k.val k.isLt.le, prefix_eq_sum (fun u => h (u + k)) i.val i.isLt.le,
    prefix_eq_sum h (i + k).val (i + k).isLt.le]
  have h1 : ∀ n, n ≤ 10 →
      (∑ j ∈ Finset.range n, (h ⟨j % 10, Nat.mod_lt _ (by decide)⟩).val) =
      ∑ u ∈ Finset.univ.filter (fun u : I => u.val < n), (h u).val := by
    intro n hn
    symm
    apply Finset.sum_nbij (fun u : I => u.val)
    · intro u hu; exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
    · intro a _ b _ eq; exact Fin.ext eq
    · intro j hj; exact ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩
    · intro u _; exact congrArg (fun x => (h x).val) (Fin.ext (Nat.mod_eq_of_lt u.isLt).symm)
  have h2 : (∑ j ∈ Finset.range i.val, (h (⟨j % 10, Nat.mod_lt _ (by decide)⟩ + k)).val) =
      ∑ u ∈ Finset.univ.filter (fun u : I => (u - k).val < i.val), (h u).val := by
    symm
    apply Finset.sum_nbij (fun u : I => (u - k).val)
    · intro u hu; exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
    · intro a _ b _ eq; exact sub_left_inj.mp (Fin.ext eq)
    · intro j hj
      let x : I := ⟨j, lt_trans (Finset.mem_range.mp hj) i.isLt⟩
      refine ⟨x + k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa [x] using Finset.mem_range.mp hj
      · simp [x]
    · intro u _
      have hm : (⟨(u - k).val % 10, Nat.mod_lt _ (by decide)⟩ : I) = u - k :=
        Fin.ext (Nat.mod_eq_of_lt (u - k).isLt)
      rw [hm, sub_add_cancel]
  rw [h1 k.val k.isLt.le, h1 (i + k).val (i + k).isLt.le, h2]
  by_cases hlt : i.val + k.val < 10
  · have hik : (i + k).val = i.val + k.val := by change (i.val + k.val) % 10 = _; exact Nat.mod_eq_of_lt hlt
    have hdisj : Disjoint (Finset.univ.filter fun u : I => u.val < k.val)
        (Finset.univ.filter fun u : I => (u - k).val < i.val) := by
      apply Finset.disjoint_left.mpr
      intro u hu1 hu2
      have h1' := (Finset.mem_filter.mp hu1).2
      have h2' := (Finset.mem_filter.mp hu2).2
      rw [fin10_sub_val] at h2'
      split_ifs at h2' <;> omega
    have hunion : (Finset.univ.filter fun u : I => u.val < k.val) ∪
        (Finset.univ.filter fun u : I => (u - k).val < i.val) =
        Finset.univ.filter fun u : I => u.val < (i + k).val := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hik, fin10_sub_val]
      have hu := u.isLt; have hk := k.isLt; have hi := i.isLt
      split_ifs <;> omega
    rw [← Finset.sum_union hdisj, hunion]
  · have hik : (i + k).val = i.val + k.val - 10 := by
      change (i.val + k.val) % 10 = _
      have := i.isLt; have := k.isLt; omega
    have hcover : (Finset.univ.filter fun u : I => u.val < k.val) ∪
        (Finset.univ.filter fun u : I => (u - k).val < i.val) = Finset.univ := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, fin10_sub_val]
      have hu := u.isLt; have hk := k.isLt; have hi := i.isLt
      split_ifs <;> omega
    have hinter : (Finset.univ.filter fun u : I => u.val < k.val) ∩
        (Finset.univ.filter fun u : I => (u - k).val < i.val) =
        Finset.univ.filter fun u : I => u.val < (i + k).val := by
      ext u; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, hik, fin10_sub_val]
      have hu := u.isLt; have hk := k.isLt; have hi := i.isLt
      split_ifs <;> omega
    have hsum := Finset.sum_union_inter (s₁ := Finset.univ.filter fun u : I => u.val < k.val)
      (s₂ := Finset.univ.filter fun u : I => (u - k).val < i.val) (f := fun u => (h u).val)
    rw [hcover, hinter, hspan] at hsum
    rw [← hsum, Nat.add_mod_left]

private def shiftBase (t : Kind) (rev : Bool) (b : Fin 6) (p : ℕ) : Fin 6 :=
  let len := TenContour.length t
  ⟨(if rev then b.val + len - p % len else b.val + p) % len,
    lt_of_lt_of_le (Nat.mod_lt _ (by cases t <;> decide)) (by cases t <;> decide)⟩

private def shiftForm (F : Form) (k : I) : Form :=
  ⟨F.kind, rotSet F.active k, fun i => F.hops (i + k),
   shiftBase F.kind F.rev F.base (TenTape.prefix F.hops k.val), F.rev, F.rename, F.flip⟩

private theorem shiftForm_colorAt {F : Form} (hspan : (∑ i : I, (F.hops i).val) = TenContour.length F.kind)
    (k i : I) (j : J) :
    colorAt (shiftForm F k) i j = colorAt F (i + k) j := by
  unfold colorAt TenTape.atModel shiftForm shiftBase
  dsimp only
  congr 1
  have hlen : 0 < TenContour.length F.kind := by cases F.kind <;> decide
  set len := TenContour.length F.kind
  have hp := prefix_shift F.hops len hspan k i
  set pk := TenTape.prefix F.hops k.val
  set pi := TenTape.prefix (fun u => F.hops (u + k)) i.val
  set pik := TenTape.prefix F.hops (i + k).val
  cases F.rev
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hmod_add : ∀ x y : ℕ, (x % len + y % len) % len = (x + y) % len := fun x y => (Nat.add_mod x y len).symm
    have h1 : ((F.base.val + pk) % len + (pi + j.val) % len) % len = ((F.base.val + j.val) + (pk + pi)) % len := by
      rw [hmod_add]; congr 1; omega
    have h2 : (F.base.val + (pik + j.val) % len) % len = ((F.base.val + j.val) + pik) % len := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [h1, h2, Nat.add_mod (F.base.val + j.val) (pk + pi), hp, ← Nat.add_mod]
  · simp only [↓reduceIte]
    have hmod : (pi + j.val) % len % len = (pi + j.val) % len := Nat.mod_eq_of_lt (Nat.mod_lt _ hlen)
    have hmod2 : (pik + j.val) % len % len = (pik + j.val) % len := Nat.mod_eq_of_lt (Nat.mod_lt _ hlen)
    rw [hmod, hmod2]
    set a := pk % len
    set c := (pi + j.val) % len
    set d := (pik + j.val) % len
    have ha : a < len := Nat.mod_lt _ hlen
    have hc : c < len := Nat.mod_lt _ hlen
    have hd : d < len := Nat.mod_lt _ hlen
    have hac : (a + c) % len = d := by
      have h1 : (a + c) % len = (pk + (pi + j.val)) % len := (Nat.add_mod pk (pi + j.val) len).symm
      rw [h1, ← add_assoc, Nat.add_mod (pk + pi) j.val, hp, ← Nat.add_mod]
    have hq1 : ((F.base.val + len - a) % len + len - c) % len = (F.base.val + 2 * len - a - c) % len := by
      have hm1 : (F.base.val + len - a) % len + len - c = ((F.base.val + len - a) % len + (len - c)) := by omega
      have hm2 : F.base.val + 2 * len - a - c = (F.base.val + len - a) + (len - c) := by omega
      rw [hm1, hm2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hq1]
    by_cases hlt : a + c < len
    · have hdeq : d = a + c := by rw [← hac, Nat.mod_eq_of_lt hlt]
      have heq : F.base.val + 2 * len - a - c = len + (F.base.val + len - d) := by omega
      rw [heq, Nat.add_mod_left]
    · have hdeq : d = a + c - len := by
        rw [← hac]; have h1 : a + c = len + (a + c - len) := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have heq : F.base.val + 2 * len - a - c = F.base.val + len - d := by omega
      rw [heq]

private theorem bands_rotSet (A : Finset I) (k : I) :
    bands (rotSet A k) = (bands A).image (fun u => (u.1 - k, u.2)) := by
  ext ⟨s, w⟩
  simp only [bands, rotSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, ⟨a1, ha1, eq1⟩, ⟨a2, ha2, eq2⟩, hmid⟩
    refine ⟨(s + k, w), ⟨h1, h2, ?_, ?_, ?_⟩, by simp only [add_sub_cancel_right], rfl⟩
    · have : a1 = s + k := eq_add_of_sub_eq eq1; exact this ▸ ha1
    · have : a2 = s + k + w := by
        have := eq_add_of_sub_eq eq2; rw [this]; abel
      exact this ▸ ha2
    · intro j hj hmem
      exact hmid j hj ⟨s + k + j, hmem, by abel⟩
  · rintro ⟨⟨u1, u2⟩, ⟨h1, h2, hu1, hu2, hmid⟩, rfl, rfl⟩
    refine ⟨h1, h2, ⟨u1, hu1, rfl⟩, ⟨u1 + u2, hu2, by abel⟩, ?_⟩
    intro j hj ⟨a, ha, heq⟩
    have : a = u1 + j := by
      have := eq_add_of_sub_eq heq; rw [this]; abel
    exact hmid j hj (this ▸ ha)

private theorem shiftForm_code {F : Form} (hspan : (∑ i : I, (F.hops i).val) = TenContour.length F.kind) (k : I) :
    TenForm.code (shiftForm F k) = (TenForm.code F).image (Finset.image (Sum.map (· - k) id)) := by
  have haround : ∀ i : I, around (shiftForm F k) i = around F (i + k) := by
    intro i
    simp only [around, shiftForm, rotSet]
    have hmem : i ∈ F.active.image (· - k) ↔ i + k ∈ F.active := by
      simp only [Finset.mem_image]
      exact ⟨fun ⟨a, ha, eq⟩ => (eq_add_of_sub_eq eq) ▸ ha, fun h => ⟨i + k, h, add_sub_cancel_right i k⟩⟩
    by_cases hi : i + k ∈ F.active
    · simp only [hmem.mpr hi, hi, ↓reduceIte]
      apply Finset.image_congr; intro j _; exact shiftForm_colorAt hspan k i j
    · simp [hmem.not.mpr hi, hi]
  have hends : ∀ e, ends (shiftForm F k) e = (ends F e).image (· - k) := by
    intro e; ext i
    simp only [ends, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, haround]
    exact ⟨fun h => ⟨i + k, h, add_sub_cancel_right i k⟩, fun ⟨a, ha, eq⟩ => (eq_add_of_sub_eq eq) ▸ ha⟩
  have htriple : ∀ (u1 a b c : I), ElevenShell.triple (u1 - k) a b c = (ElevenShell.triple u1 a b c).image (· - k) := by
    intro u1 a b c
    simp only [ElevenShell.triple, Finset.image_insert, Finset.image_singleton]
    have h1 : u1 - k + a = u1 + a - k := by abel
    have h2 : u1 - k + b = u1 + b - k := by abel
    have h3 : u1 - k + c = u1 + c - k := by abel
    rw [h1, h2, h3]
  have hears : ∀ (u : TenForm.Band) (fl : Bool),
      ears (u.1 - k, u.2) fl = (ears u fl).image (Finset.image (· - k)) := by
    intro u fl
    unfold ears
    by_cases h2 : u.2 = 2
    · simp only [h2, ↓reduceIte, Finset.image_singleton, htriple]
    · by_cases h3 : u.2 = 3
      · cases fl <;> simp [h3, Finset.image_insert, Finset.image_singleton, htriple]
      · simp only [h2, h3, ↓reduceIte, Finset.image_empty]
  unfold TenForm.code TenForm.table
  rw [Finset.image_union, Finset.image_union]
  congr 1
  · congr 1
    · unfold TenForm.shellFaces
      simp only [shiftForm, bands_rotSet]
      ext f
      simp only [Finset.mem_image, Finset.mem_biUnion]
      constructor
      · rintro ⟨g, ⟨u, ⟨v, hv, rfl⟩, hg⟩, rfl⟩
        rw [hears] at hg
        obtain ⟨h', hh', rfl⟩ := Finset.mem_image.mp hg
        refine ⟨h'.image Sum.inl, ⟨h', ⟨v, hv, hh'⟩, rfl⟩, ?_⟩
        rw [Finset.image_image, Finset.image_image]; rfl
      · rintro ⟨_, ⟨h', ⟨v, hv, hh'⟩, rfl⟩, rfl⟩
        refine ⟨h'.image (· - k), ⟨(v.1 - k, v.2), ⟨v, hv, rfl⟩, ?_⟩, ?_⟩
        · rw [hears]; exact Finset.mem_image_of_mem _ hh'
        · rw [Finset.image_image, Finset.image_image]; rfl
    · unfold TenForm.mixed
      have hcol_v : ∀ v : TenForm.Band,
          colorAt (shiftForm F k) (v.1 - k) ((shiftForm F k).hops (v.1 - k)) = colorAt F v.1 (F.hops v.1) := by
        intro v
        have hc := shiftForm_colorAt hspan k (v.1 - k) (F.hops (v.1 - k + k))
        simp only [sub_add_cancel] at hc
        simpa only [shiftForm, sub_add_cancel] using hc
      ext f
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [show (shiftForm F k).active = rotSet F.active k from rfl, bands_rotSet] at hu
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
        refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
        simp only [Finset.image_insert, Finset.image_singleton, Sum.map_inl, Sum.map_inr, id_eq]
        rw [show (v.1 - k + v.2) = (v.1 + v.2 - k) by abel, hcol_v v]
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        refine ⟨(v.1 - k, v.2), ?_, ?_⟩
        · rw [show (shiftForm F k).active = rotSet F.active k from rfl, bands_rotSet]
          exact Finset.mem_image_of_mem _ hv
        · simp only [Finset.image_insert, Finset.image_singleton, Sum.map_inl, Sum.map_inr, id_eq]
          rw [show (v.1 - k + v.2) = (v.1 + v.2 - k) by abel, hcol_v v]
  · unfold TenForm.inside
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨e, he, q, hq, rfl⟩
      rcases hq with ⟨x, hx, rfl⟩ | ⟨s, hs, rfl⟩
      · refine ⟨_, ⟨e, he, Sum.inr x, Or.inl ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
        simp [Finset.image_insert, Finset.image_singleton]
      · rw [hends e] at hs
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
        refine ⟨_, ⟨e, he, Sum.inl a, Or.inr ⟨a, ha, rfl⟩, rfl⟩, ?_⟩
        simp [Finset.image_insert, Finset.image_singleton]
    · rintro ⟨_, ⟨e, he, q, hq, rfl⟩, rfl⟩
      rcases hq with ⟨x, hx, rfl⟩ | ⟨a, ha, rfl⟩
      · refine ⟨e, he, Sum.inr x, Or.inl ⟨x, hx, rfl⟩, ?_⟩
        simp [Finset.image_insert, Finset.image_singleton]
      · refine ⟨e, he, Sum.inl (a - k), Or.inr ⟨a - k, (hends e).symm ▸ Finset.mem_image_of_mem _ ha, rfl⟩, ?_⟩
        simp [Finset.image_insert, Finset.image_singleton]

private theorem shiftForm_profile {F : Form} (H : TenGeometry.Profile F) (k : I) :
    TenGeometry.Profile (shiftForm F k) := by
  have hcode := shiftForm_code H.span k
  have hinj : Function.Injective (Sum.map (· - k : I → I) (id : J → J)) :=
    Sum.map_injective.mpr ⟨sub_left_injective, Function.injective_id⟩
  have hdeg : ∀ d : J, degree (shiftForm F k) d = degree F d := by
    intro d
    unfold degree
    rw [hcode, Finset.filter_image, Finset.card_image_of_injOn (Finset.image_injective hinj).injOn]
    congr 1; ext f; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hf, ⟨x, hx, heq⟩⟩
      rcases x with a | b
      · simp at heq
      · simp only [Sum.map_inr, id_eq, Sum.inr.injEq] at heq; subst heq; exact ⟨hf, hx⟩
    · rintro ⟨hf, hd⟩; exact ⟨hf, ⟨Sum.inr d, hd, rfl⟩⟩
  have hfours : fours (shiftForm F k) = fours F := by ext d; simp [fours, hdeg]
  have haround : ∀ i : I, around (shiftForm F k) i = around F (i + k) := by
    intro i
    simp only [around, shiftForm, rotSet]
    have hmem : i ∈ F.active.image (· - k) ↔ i + k ∈ F.active := by
      simp only [Finset.mem_image]
      exact ⟨fun ⟨a, ha, eq⟩ => (eq_add_of_sub_eq eq) ▸ ha, fun h => ⟨i + k, h, add_sub_cancel_right i k⟩⟩
    by_cases hi : i + k ∈ F.active
    · simp only [hmem.mpr hi, hi, ↓reduceIte]
      apply Finset.image_congr; intro j _; exact shiftForm_colorAt H.span k i j
    · simp [hmem.not.mpr hi, hi]
  have hends : ∀ e, ends (shiftForm F k) e = (ends F e).image (· - k) := by
    intro e; ext i
    simp only [ends, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, haround]
    exact ⟨fun h => ⟨i + k, h, add_sub_cancel_right i k⟩, fun ⟨a, ha, eq⟩ => (eq_add_of_sub_eq eq) ▸ ha⟩
  refine ⟨?_, H.labels, H.shape, H.standard, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.mod_lt _ (by cases F.kind <;> decide)
  · rw [shiftForm, bands_rotSet, Finset.image_image]
    have : (Prod.fst ∘ fun u : TenForm.Band => (u.1 - k, u.2)) = (· - k) ∘ Prod.fst := rfl
    rw [this, ← Finset.image_image, H.active]; rfl
  · rw [shiftForm, bands_rotSet, Finset.filter_image]
    have hfinj : Function.Injective (fun u : TenForm.Band => (u.1 - k, u.2)) := by
      rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h; simp only [Prod.mk.injEq] at h
      exact Prod.ext (sub_left_injective h.1) h.2
    rw [Finset.card_image_of_injective _ hfinj]; exact H.quads
  · change (∑ i : I, (F.hops (i + k)).val) = TenContour.length F.kind
    rw [← H.span]; exact Equiv.sum_comp (Equiv.addRight k) (fun i => (F.hops i).val)
  · intro i hi
    apply H.cold
    intro hmem; exact hi (Finset.mem_image.mpr ⟨i + k, hmem, add_sub_cancel_right i k⟩)
  · intro e he; rw [hends e, Finset.card_image_of_injective _ sub_left_injective]; exact H.ports e he
  · rw [hcode, Finset.card_image_of_injective _ (Finset.image_injective hinj)]; exact H.count
  · intro f hf
    rw [hcode] at hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    rw [Finset.card_image_of_injective _ hinj]; exact H.triangle g hg
  · intro j; rw [hdeg j]; exact H.degrees j
  · rw [hfours]; exact H.few
  · intro e he; rw [hfours]; exact H.separate e he

private theorem exists_canon (A : Finset I) : ∃ k : I, isCanon (rotSet A k) = true := by
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image (Finset.univ : Finset I) (fun k => setMask (rotSet A k)) Finset.univ_nonempty
  refine ⟨k, List.all_eq_true.mpr fun j _ => decide_eq_true ?_⟩
  have hrot : rotSet (rotSet A k) j = rotSet A (k + j) := by
    ext x; simp only [rotSet, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by abel⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨a - k, ⟨a, ha, rfl⟩, by abel⟩
  rw [hrot]; exact hk (k + j) (Finset.mem_univ _)

private theorem noQuad_code_flip {t : Kind} {A : Finset I} {h : I → J} {b : Fin 6} {r : Bool}
    (hq : ¬((bands A).filter fun u => u.2.val = 3).Nonempty) :
    TenForm.code ⟨t, A, h, b, r, id, true⟩ = TenForm.code ⟨t, A, h, b, r, id, false⟩ := by
  unfold TenForm.code TenForm.table
  have hsh : TenForm.shellFaces ⟨t, A, h, b, r, id, true⟩ (Sum.inl : I → Label) =
      TenForm.shellFaces ⟨t, A, h, b, r, id, false⟩ (Sum.inl : I → Label) := by
    unfold TenForm.shellFaces
    apply congrArg (Finset.image (Finset.image Sum.inl))
    apply Finset.biUnion_congr rfl
    intro u hu
    have hne : u.2 ≠ 3 := fun eq => hq ⟨u, Finset.mem_filter.mpr ⟨hu, by rw [eq]; rfl⟩⟩
    simp [ears, hne]
  rw [hsh]; rfl

private theorem recognize_canon (F : Form) (H : TenGeometry.Profile F) (hc : isCanon F.active = true) :
    ∃ (m : TenCatalogue.Mdl) (s : I) (a : ℕ) (p : J → J), Function.Injective p ∧
      (TenBinding.faces m).image (Finset.image (TenBinding.move s a p)) = TenForm.code F := by
  have a := (Finset.checkAll_eq_true _ _).mp (verified F.kind) F.active (Finset.mem_powerset.mpr (Finset.subset_univ _))
  rw [chart, ite_eq_left (show baseOK F.active ∧ isCanon F.active = true from ⟨⟨H.active, H.quads⟩, hc⟩)] at a
  have hmem := TenLayouts.listed H
  have h := List.all_eq_true.mp a (List.ofFn F.hops) hmem
  have hb := (Finset.checkAll_eq_true _ _).mp h F.base (Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.origin⟩)
  have hr := (Finset.checkAll_eq_true _ _).mp hb F.rev (Finset.mem_univ _)
  change checkRow F.kind F.active (setMask F.active) (decide ((bands F.active).filter (fun u => u.2.val = 3)).Nonempty)
    (List.ofFn F.hops) F.base F.rev = true at hr
  have v : viable F := ⟨H.ports, H.degrees, H.few, H.separate, H.count⟩
  have hread : TenLayouts.readDigits (List.ofFn F.hops) = F.hops := TenLayouts.read_ofFn F.hops
  have hstd : F.rename = id := H.standard
  have hFeq : (⟨F.kind, F.active, TenLayouts.readDigits (List.ofFn F.hops), F.base, F.rev, id, F.flip⟩ : Form) = F := by
    rcases F with ⟨fk, fa, fh, fb, fr, fp, ffl⟩
    dsimp only at hread hstd; subst hstd; simp only [hread]
  have hfv : fastViable F.kind (setMask F.active) (List.ofFn F.hops) F.base F.rev = true :=
    fastViable_of_viable ⟨H.active, H.quads⟩ (by simp) (hFeq.symm ▸ v)
  unfold checkRow at hr
  rw [hfv] at hr
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hr
  cases hf : F.flip
  · have h0 := hr.1
    rw [hread] at h0
    have hEq : (⟨F.kind, F.active, F.hops, F.base, F.rev, id, false⟩ : Form) = F := by
      rcases F with ⟨fk, fa, fh, fb, fr, fp, ffl⟩
      dsimp only at hstd hf; subst hstd; subst hf; rfl
    have h0' : checkForm F = true := hEq ▸ h0
    exact TenIndex.sound (by simpa only [checkForm, decide_eq_true v, Bool.not_true, Bool.or_false] using h0')
  · by_cases hq : ((bands F.active).filter fun u => u.2.val = 3).Nonempty
    · have h1 := hr.2
      rw [decide_eq_true hq, ite_eq_left rfl, hread] at h1
      have hEq : (⟨F.kind, F.active, F.hops, F.base, F.rev, id, true⟩ : Form) = F := by
        rcases F with ⟨fk, fa, fh, fb, fr, fp, ffl⟩
        dsimp only at hstd hf; subst hstd; subst hf; rfl
      have h1' : checkForm F = true := hEq ▸ h1
      exact TenIndex.sound (by simpa only [checkForm, decide_eq_true v, Bool.not_true, Bool.or_false] using h1')
    · have h0 := hr.1
      rw [hread] at h0
      let F0 : Form := ⟨F.kind, F.active, F.hops, F.base, F.rev, id, false⟩
      have hFfalse : TenForm.code F0 = TenForm.code F := by
        have hEq : (⟨F.kind, F.active, F.hops, F.base, F.rev, id, true⟩ : Form) = F := by
          rcases F with ⟨fk, fa, fh, fb, fr, fp, ffl⟩
          dsimp only at hstd hf; subst hstd; subst hf; rfl
        rw [← hEq]; exact (noQuad_code_flip hq).symm
      have hv0 : viable F0 := by
        have heq_ar : ∀ i, around F0 i = around F i := fun i => by
          unfold around; dsimp only [F0]
          split_ifs
          · apply Finset.image_congr; intro j _; unfold colorAt; simp [hstd]
          · rfl
        have heq_en : ∀ e, ends F0 e = ends F e := fun e => by ext i; simp [ends, heq_ar]
        have heq_dg : ∀ j, degree F0 j = degree F j := fun j => by unfold degree; rw [hFfalse]
        have heq_fr : fours F0 = fours F := by ext j; simp [fours, heq_dg]
        exact ⟨fun e he => by rw [heq_en]; exact H.ports e he,
          fun j => by rw [heq_dg]; exact H.degrees j,
          by rw [heq_fr]; exact H.few,
          fun e he => by rw [heq_fr]; exact H.separate e he,
          by rw [hFfalse]; exact H.count⟩
      have h0' : TenIndex.verifies F0 = true := by
        change checkForm F0 = true at h0
        simpa only [checkForm, decide_eq_true hv0, Bool.not_true, Bool.or_false] using h0
      obtain ⟨m, s, act, p, pi, eq⟩ := TenIndex.sound h0'
      exact ⟨m, s, act, p, pi, eq.trans hFfalse⟩

theorem recognize (F:Form) (H:TenGeometry.Profile F) :
    ∃(m:TenCatalogue.Mdl)(s:I)(a:ℕ)(p:J→J),Function.Injective p ∧
      (TenBinding.faces m).image (Finset.image (TenBinding.move s a p))=TenForm.code F := by
  obtain ⟨k, hk⟩ := exists_canon F.active
  obtain ⟨m, s, a, p, pi, heq⟩ := recognize_canon (shiftForm F k) (shiftForm_profile H k) hk
  refine ⟨m, s + k, a, p, pi, ?_⟩
  have hmove : TenBinding.move (s + k) a p = (Sum.map (· + k) id) ∘ TenBinding.move s a p := by
    funext z
    by_cases hz : z.val < 10
    · simp only [Function.comp_apply, TenBinding.move, TenBinding.slot, hz, ↓reduceDIte, Sum.map_inl]
      congr 1; split_ifs <;> abel
    · simp only [Function.comp_apply, TenBinding.move, hz, ↓reduceDIte, Sum.map_inr, id_eq]
  rw [hmove]
  have himg : (TenBinding.faces m).image (Finset.image ((Sum.map (· + k) id) ∘ TenBinding.move s a p)) =
      ((TenBinding.faces m).image (Finset.image (TenBinding.move s a p))).image (Finset.image (Sum.map (· + k) id)) := by
    rw [Finset.image_image]
    apply Finset.image_congr; intro f _; exact Finset.image_image.symm
  rw [himg, heq, shiftForm_code H.span k, Finset.image_image]
  have hcomp : (Finset.image (Sum.map (· + k) (id : J → J)) ∘ Finset.image (Sum.map (· - k) (id : J → J))) = id := by
    funext f; rw [Function.comp_apply, Finset.image_image]
    have : (Sum.map (· + k) (id : J → J) ∘ Sum.map (· - k) (id : J → J)) = id := by
      funext x; rcases x with u | v <;> simp
    rw [this, Finset.image_id]; rfl
  rw [hcomp, Finset.image_id]

end DiskCovering.N30.Lower.B17.Base16.B16.TenRecognition
end
