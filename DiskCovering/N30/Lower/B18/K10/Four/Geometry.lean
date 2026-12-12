module

public import DiskCovering.N30.Lower.B18.K10.Four.Plan

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Four.B18Actual.TenFourGeometry
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.Four.B18Actual.TenFourPlan B17.FullStars B17.Whole.Nine K9.Shell.Ears.NinePath.Ring
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "J" => Pairs.B18Actual.TenPairChart.actual M T hb
local notation "O" => (Finset.univ\Q D)
local notation "sq" => TwoEars.Fan.Zero.sideSq D

def bill (f : M.diagram.Face) := area f upperRadius-(1/2)*sector D O f+B17.FullStars.FullStarLedger.line D T.x 0 1 (25001/100000) f
def bond (e : Tile) := (∑a∈e,∑b∈e,sq (J a) (J b))/2
def taxes (F : Finset Tile) (give : Tile→Site→Int) (t : Tile) := ∑x∈t,((edgeTotal F give t x:ℝ)/100000)*bond M T hb (t.erase x)
def tax (F : Finset Tile) := taxes M T hb F (pay F)

theorem bond_pair {v w : Site} (ne : v≠w) : bond M T hb {v,w}=sq (J v) (J w):=by
  have zero (x:Fin M.diagram.m) : sq x x=0:=by simp [TwoEars.Fan.Zero.sideSq,vsub,length,sqNorm]
  simp only [bond,Finset.sum_pair ne,zero,zero_add,add_zero]
  rw [Stars.B18Actual.TenStarCorners.squared_symm M (J w) (J v)];ring

theorem canceled_for (F : Finset Tile) (give : Tile→Site→Int) : (∑t∈F,taxes M T hb F give t)=0:=by
  let atom:=fun t x u y=>((posted give t x u y:ℝ)/100000)*bond M T hb (t.erase x)
  let both:=fun t u=>∑x∈t,∑y∈u,atom t x u y
  have flip (t : Tile) (x : Site) (u : Tile) (y : Site) : atom t x u y= -atom u y t x:=by
    by_cases e:t.erase x=u.erase y
    · dsimp only [atom]
      rw [reverse give t x u y,e,Int.cast_neg];ring
    · simp [atom,posted,e,Ne.symm e]
  have spread (t : Tile) : taxes M T hb F give t=∑u∈F,both t u:=by
    simp only [taxes,edgeTotal,Int.cast_sum,Finset.sum_div,Finset.sum_mul,both,atom]
    exact Finset.sum_comm
  simp_rw [spread]
  apply B17.DeepGeometry.Flux.DeepFluxScalar.exchange
  intro t _ u _
  calc
    _=∑y∈u,∑x∈t,atom t x u y:=Finset.sum_comm
    _=∑y∈u,∑x∈t,-atom u y t x:=Finset.sum_congr rfl (fun y _=>Finset.sum_congr rfl (fun x _=>flip t x u y))
    _= -both u t:=by simp only [both,Finset.sum_neg_distrib]

theorem canceled (F : Finset Tile) : (∑t∈F,tax M T hb F t)=0:=canceled_for M T hb F (pay F)

theorem deep_label (v : Site) : J v=T.x ↔ v=low:=by
  let I:=interpret M T.P T.ten hb T.x T.y
  have e : I low=T.x:=rfl
  have inj:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  change I (Pairs.B18Actual.TenPairChart.rename _ v)=T.x ↔ v=low
  rw [←e,inj.eq_iff]
  rcases v with j|val
  · simp [Pairs.B18Actual.TenPairChart.rename,low,own]
  · rfl

theorem outside (v : Site) : J v∈O ↔ owner v=true:=by
  have h:=Stars.B18Actual.TenStarGeometry.interior M T hb (Pairs.B18Actual.TenPairChart.rename (originalWord M T.P T.ten T.whole) v)
  change _∈Finset.univ\Q D ↔ _
  rw [Finset.mem_sdiff]
  change _∈Finset.univ ∧ ¬interpret M T.P T.ten hb T.x T.y (Pairs.B18Actual.TenPairChart.rename (originalWord M T.P T.ten T.whole) v)∈Q D ↔ _
  rw [h]
  rcases v with j|i <;> simp [owner,Pairs.B18Actual.TenPairChart.rename,inside,own]

theorem original_face (F : Finset Tile) (t : Tile) (f : M.diagram.Face) (face : f.val=t.image J)
    (shape : DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped t=true) : bill M T f+tax M T hb F t≤(DiskCovering.N30.Lower.B18.K10.Four.B18Actual.TenFourTariffs.price (recipe F t):ℝ):=by
  let x:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t 0;let y:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t 1;let z:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t 2
  obtain ⟨xy,xz,yz,src⟩:(x≠y ∧ x≠z ∧ y≠z ∧ t={x,y,z}):=of_decide_eq_true shape
  have phys:f.val={J x,J y,J z}:=by simpa only [src,Finset.image_insert,Finset.image_singleton] using face
  obtain ⟨XY,XZ,YZ⟩:=Pairs.B18Actual.TenPairSum.distinct3 D f phys
  have spin : T.x∈f.val ↔ low∈t:=by
    simp only [phys,src,Finset.mem_insert,Finset.mem_singleton]
    simp only [eq_comm (a:=T.x),deep_label M T hb,eq_comm (a:=low)]
  have turn (v : Site) : (corner v:ℝ)/100000*angleAt (J v) f=
      if J v∈O then -(1/2:ℝ)*angleAt (J v) f else 0:=by
    by_cases h:owner v=true
    · have ho : J v ∈ O := (outside M T hb v).mpr h
      simp only [ho,↓reduceIte,corner,h]; ring
    · have ho : J v ∉ O := fun p=>h ((outside M T hb v).mp p)
      simp [ho,corner,h]
  have a (v : Site) : ((initial v:ℝ)/100000)*B17.FullStars.FullStarLedger.side D (J v) f=
     if J v=T.x then (25001/100000:ℝ)*B17.FullStars.FullStarLedger.side D (J v) f else 0:=by
    by_cases h:v=low
    · have hj : J v = T.x := (deep_label M T hb v).mpr h
      dsimp only [initial]
      rw [ite_eq_left hj, ite_eq_left h]; norm_num
    · have hj : J v ≠ T.x := (deep_label M T hb v).not.mpr h
      dsimp only [initial]
      rw [ite_eq_right hj, ite_eq_right h]; simp
  let charge:=fun v : Fin M.diagram.m=>(if v∈O then -(1/2:ℝ)*angleAt v f else 0)+
    (if v=T.x then (25001/100000:ℝ)*B17.FullStars.FullStarLedger.side D v f else 0)
  have ledger : ((areaWeight t:ℝ)/100000)*area f upperRadius+(∑v∈f.val,charge v)=bill M T f:=by
    simp only [charge,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.sum_ite_eq',←Finset.mul_sum,←sector_on]
    by_cases k:T.x∈f.val
    · have kt:=spin.mp k
      simp [bill,areaWeight,kt,B17.FullStars.FullStarLedger.line,k]; ring
    · have kt:=spin.not.mp k
      simp [bill,areaWeight,kt,B17.FullStars.FullStarLedger.line,k]; ring
  have add3 (h : Site→ℝ) : (∑u∈t,h u)=h x+h y+h z:=by
    rw [src,Finset.sum_insert (by simp [xy,xz]),Finset.sum_pair yz];ring
  have ex:t.erase x={y,z}:=by rw [src,Finset.erase_insert (by simp [xy,xz])]
  have ey:t.erase y={x,z}:=by rw [src,Finset.insert_comm x y,Finset.erase_insert (by simp [xy.symm,yz])]
  have ez:t.erase z={x,y}:=by
    rw [src]; ext i; simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (h rfl).elim
    · rintro (rfl | rfl)
      · exact ⟨xz, Or.inl rfl⟩
      · exact ⟨yz, Or.inr (Or.inl rfl)⟩
  have p_yzx : ({J x,J y,J z} : Finset _) = {J y,J z,J x} := by
    rw [Finset.insert_comm (J x) (J y), Finset.pair_comm (J x) (J z)]
  have p_zxy : ({J x,J y,J z} : Finset _) = {J z,J x,J y} := by
    rw [p_yzx, Finset.insert_comm (J y) (J z), Finset.pair_comm (J y) (J x)]
  have dx:=Stars.B18Actual.TenStarCorners.corner_side M f (J x) (J y) (J z) phys
  have dy:=Stars.B18Actual.TenStarCorners.corner_side M f (J y) (J z) (J x) (phys.trans p_yzx)
  have dz:=Stars.B18Actual.TenStarCorners.corner_side M f (J z) (J x) (J y) (phys.trans p_zxy)
  have balance (v:Site): charge (J v)=(corner v:ℝ)/100000*angleAt (J v) f+(initial v:ℝ)/100000*B17.FullStars.FullStarLedger.side D (J v) f:=by
    rw [turn,a]
  rw [phys,Finset.sum_insert (by simp [XY,XZ]),Finset.sum_pair YZ,balance,balance,balance,dx,dy,dz] at ledger
  rw [←ledger,tax,taxes,add3,ex,ey,ez,bond_pair M T hb yz,bond_pair M T hb xz,bond_pair M T hb xy,
    Stars.B18Actual.TenStarCorners.squared_symm M (J y) (J z),Stars.B18Actual.TenStarCorners.squared_symm M (J x) (J y)]
  have out:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.paid D (M.diagram.rho_lt.trans radius_lt_upperRadius) (recipe F t) f
    (x:=J x) (y:=J y) (z:=J z) (by simp [phys]) (by simp [phys]) (by simp [phys]) XY XZ YZ
  have hi : (DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (recipe F t):ℝ)≤(DiskCovering.N30.Lower.B18.K10.Four.B18Actual.TenFourTariffs.price (recipe F t):ℝ):=
    by exact_mod_cast DiskCovering.N30.Lower.B18.K10.Four.B18Actual.TenFourTariffs.sound (recipe F t)
  have out := out.trans hi
  conv_lhs at out => dsimp only [recipe, correction]
  push_cast at out
  change _≤_
  dsimp only [x,y,z] at *
  linarith only [out]

end
end DiskCovering.N30.Lower.B18.K10.Four.B18Actual.TenFourGeometry
