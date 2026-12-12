module

public import DiskCovering.N30.Lower.B16.K10.SectorData
meta import DiskCovering.N30.Lower.B16.K10.SectorData
public import DiskCovering.N30.Lower.B17.Base16.Geometry002
meta import DiskCovering.N30.Lower.B17.Base16.Geometry002
public import DiskCovering.N30.Lower.B17.Base16.Geometry036
meta import DiskCovering.N30.Lower.B17.Base16.Geometry036
public import DiskCovering.N30.Lower.B17.Base16.Geometry215
meta import DiskCovering.N30.Lower.B17.Base16.Geometry215
public import DiskCovering.N30.Lower.B17.Base16.Geometry216
meta import DiskCovering.N30.Lower.B17.Base16.Geometry216
public import DiskCovering.N30.Lower.B17.Base16.Geometry221
meta import DiskCovering.N30.Lower.B17.Base16.Geometry221
public import DiskCovering.N30.Lower.B17.Base16.Geometry244
meta import DiskCovering.N30.Lower.B17.Base16.Geometry244
public import DiskCovering.N30.Lower.B17.Base16.Geometry245
meta import DiskCovering.N30.Lower.B17.Base16.Geometry245
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Rows
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Rows

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareBill
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length_vsub_swap)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open ElevenLow.ThreeStep DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (Z deep)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels (V R Edge edge core embed)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger (A J val unit plus minus times group area angle rod pi_lower)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareLedger
open scoped BigOperators
noncomputable section

variable {n:ℕ} {ρ:ℝ} (D:RadialStrictVoronoiCover n ρ) (k:K)

structure Frame where
  v : Z→Fin D.m
  F : Face ↪ D.Face
  tags : ∀i,(F i).val=(tri k i).image v
  interior : ∀j:J,v (deep j)∉unitBoundaryCells D.center
  links : ∀j:J,(inc k j).image F=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center (v (deep j))

variable (H:Frame D k)

def vx (u:V):=H.v ⟨u.val%14,Nat.mod_lt _ (by decide)⟩
def fx (i:R):=H.F ⟨i.val%15,Nat.mod_lt _ (by decide)⟩
def meter : A→ℝ:=Sum.elim (fun i=>DiskCovering.N30.Lower.B16.StarFaceGeometry.area (fx D k H i) D.rho)
  (Sum.elim (fun e:R×V=>DiskCovering.N30.Lower.B16.StarFaceGeometry.angleAt (vx D k H e.2) (fx D k H e.1))
    (fun e:Edge=>DiskCovering.N30.Lower.B17.Base16.B16.TenBareTriangle.sideSq D (vx D k H e.1) (vx D k H e.2)))
local notation "s" => meter D k H
local notation "Ev" => val s

private theorem vName (u:Z):vx D k H (embed u)=H.v u:=congrArg H.v (Fin.ext (Nat.mod_eq_of_lt u.isLt))
private theorem fName (i:Face):fx D k H (core i)=H.F i:=congrArg H.F (Fin.ext (Nat.mod_eq_of_lt i.isLt))

private theorem nn (u:A):0≤s u:=by
  rcases u with i|(⟨i,v⟩|⟨x,y⟩)
  · exact div_nonneg (abs_nonneg _) (by positivity)
  · change 0≤DiskCovering.N30.Lower.B16.StarFaceGeometry.angleAt _ _
    by_cases h:vx D k H v∈(fx D k H i).val
    · exact (DiskCovering.N30.Lower.B16.StarFaceGeometry.angle_domain h).1
    · simp [DiskCovering.N30.Lower.B16.StarFaceGeometry.angleAt,h]
  · exact sq_nonneg _

private theorem measuredRod (x y:Z):Ev (rod (embed x) (embed y))=DiskCovering.N30.Lower.B17.Base16.B16.TenBareTriangle.sideSq D (H.v x) (H.v y):=by
  rw [rod,unit]
  by_cases h:embed x≤embed y
  · simp [meter,edge,min_eq_left h,max_eq_right h,vName]
  · have r:embed y≤embed x:=le_of_not_ge h
    simp [meter,edge,min_eq_right r,max_eq_left r,vName,DiskCovering.N30.Lower.B17.Base16.B16.TenBareTriangle.sideSq,length_vsub_swap (D.center (H.v y)) (D.center (H.v x))]

private theorem names (i:Face):(H.F i).val={H.v (pt k i 0),H.v (pt k i 1),H.v (pt k i 2)}:=by
  simp only [H.tags,tri,Finset.image_insert,Finset.image_singleton]

private theorem one (live:0<debit k) (i:Face):Ev (quote k i)≤((r k i).fare:ℝ)/1000000:=by
  have eq:=names D k H i
  obtain ⟨xy,xz,yz⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourBill.neq (eq ▸ (H.F i).card)
  have chk:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareLedger.scalar ⟨ref k i,(verified k live).2.2.1 i⟩
  have q:=DiskCovering.N30.Lower.B17.Base16.B16.TenBareTriangle.paid D (r k i) chk (H.F i) (x:=H.v (pt k i 0)) (y:=H.v (pt k i 1)) (z:=H.v (pt k i 2))
    (by rw [eq];simp) (by rw [eq];simp) (by rw [eq];simp) xy xz yz
  simp only [quote,plus,times,area,angle,unit,measuredRod]
  dsimp only [meter,Sum.elim_inl,Sum.elim_inr,rate] at q ⊢
  simp only [vName,fName]
  push_cast
  linarith only [q]

private theorem collect (j:J) (g:D.Face→ℝ):(∑i∈inc k j,g (H.F i))=∑f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center (H.v (deep j)),g f:=by
  rw [←H.links,Finset.sum_image H.F.injective.injOn]

private theorem turnPaid (j:J):Ev (turn k j)=2*Real.pi:=by
  simp only [turn,group,angle,unit,meter,Sum.elim_inr,Sum.elim_inl,vName,fName]
  rw [collect]
  exact DiskCovering.N30.Lower.B16.StarFaceGeometry.all_angles D.normalizedCover (H.interior j) (Finset.Subset.refl _)

def across (z:Fin D.m) (f:D.Face):=DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.rod D z f*(upperRadius/D.rho)^2

private theorem named {x y z:Fin D.m} {f:D.Face} (tag:f.val={x,y,z}) (xy:x≠y) (xz:x≠z) (yz:y≠z):
    across D x f=DiskCovering.N30.Lower.B17.Base16.B16.TenBareTriangle.sideSq D y z:=by
  rw [across,DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.named D tag xy xz yz]
  dsimp only [DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq,DiskCovering.N30.Lower.B17.Base16.B16.TenBareTriangle.sideSq]
  field_simp [(Classification.OwnerAreaBudget.positive_radius D).ne',(by norm_num [upperRadius,upperRadiusQ] : upperRadius≠0)]

private theorem oppositePaid (j:J) (i:Face) (inside:i∈inc k j):
    Ev (opposite k i (deep j))=across D (H.v (deep j)) (H.F i):=by
  let x:=pt k i 0;let y:=pt k i 1;let z:=pt k i 2
  have eq:(H.F i).val={H.v x,H.v y,H.v z}:=names D k H i
  obtain ⟨xy,xz,yz⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourBill.neq (eq ▸ (H.F i).card)
  have h:deep j=x ∨ deep j=y ∨ deep j=z:=by simpa only [tri,Finset.mem_insert,Finset.mem_singleton,x,y,z] using (Finset.mem_filter.mp inside).2
  by_cases X:deep j=x
  · rw [opposite,ite_eq_left X,measuredRod,X];exact (named D eq xy xz yz).symm
  by_cases Y:deep j=y
  · rw [opposite,ite_eq_right X,ite_eq_left Y,measuredRod,Y]
    have et:(H.F i).val={H.v y,H.v x,H.v z}:=by rw [eq,Finset.insert_comm]
    exact (named D et xy.symm yz xz).symm
  · have Z:=(h.resolve_left X).resolve_left Y
    rw [opposite,ite_eq_right X,ite_eq_right Y,measuredRod,Z]
    have et:(H.F i).val={H.v z,H.v x,H.v y}:=by rw [eq];ext q;simp [or_comm,or_assoc]
    exact (named D et xz.symm yz.symm xy).symm

private theorem polyPaid (live:0<debit k) (j:J):Ev (polygon k j)≤0:=by
  let z:=H.v (deep j)
  have count:(neighbors D.center z).card=ElevenLow.ThreeStep.FullPolygon.degree (deg k j):=by
    rw [←DiskCovering.N30.Lower.B16.StarFaceGeometry.star_card D.normalizedCover (H.interior j),←H.links,Finset.card_image_of_injective _ H.F.injective]
    exact ((verified k live).2.1 j).2
  have iso:=ElevenLow.ThreeStep.FullPolygon.physical D.normalizedCover (H.interior j) (deg k j) count D.rho (Classification.OwnerAreaBudget.positive_radius D)
  have aff (f:IncidentFace D.center z):across D z f.val=oppositeLength f^2/D.rho^2:=by
    rw [named D (face_eq f) (other_ne f 0).symm (other_ne f 1).symm (other_distinct f),DiskCovering.N30.Lower.B17.Base16.B16.TenBareTriangle.sideSq,div_pow];rfl
  have ar:(∑i∈inc k j,Ev (area (core i)))=∑f:IncidentFace D.center z,DiskCovering.N30.Lower.B16.StarFaceGeometry.area f.val D.rho:=by
    simp only [area,unit,meter,Sum.elim_inl,fName]
    rw [collect D k H j (fun f=>DiskCovering.N30.Lower.B16.StarFaceGeometry.area f D.rho)];exact Finset.sum_subtype _ (fun f=>DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star f z) _
  have op:(∑i∈inc k j,Ev (opposite k i (deep j)))=(∑f:IncidentFace D.center z,oppositeLength f^2)/D.rho^2:=by
    rw [Finset.sum_congr rfl (fun i hi=>oppositePaid D k H j i hi),collect,
      Finset.sum_subtype _ (fun f=>DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star f z) (across D z),Finset.sum_div]
    exact Finset.sum_congr rfl (fun f _=>aff f)
  simp only [polygon,minus,times,group,ar,op,coeff,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
  rw [mul_div_assoc'];linarith only [iso]

theorem budget (live:0<debit k) : (∑i:Face,DiskCovering.N30.Lower.B16.StarFaceGeometry.area (H.F i) D.rho)≤15*(DiskCovering.N30.Lower.B16.Individual.triangleCap:ℝ)-(debit k:ℝ)/1000:=by
  have rep:=verified k live
  have rem:0≤Ev (residue k):=Finset.sum_nonneg (fun u _=>mul_nonneg (by exact_mod_cast rep.2.2.2.1 u) (nn D k H u))
  have qb:(∑i:Face,(scale k i:ℝ)*Ev (quote k i))≤(fare k:ℝ):=by
    dsimp only [fare];push_cast
    apply Finset.sum_le_sum
    intro i _
    have pos:0≤(scale k i:ℝ):=by exact_mod_cast le_trans (by decide : (0:ℚ)≤1) (le_max_left 1 _)
    linarith only [mul_le_mul_of_nonneg_left (one D k H live i) pos]
  have pol:(∑j:J,(p k j:ℝ)*Ev (polygon k j))≤0:=Finset.sum_nonpos (fun j _=>
    mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast (rep.2.1 j).1) (polyPaid D k H live j))
  have turns' : (∑j:J,(a k j:ℝ)*Ev (turn k j))=(turns k:ℝ)*(2*Real.pi):=by simp [turnPaid,←Finset.sum_mul,turns]
  have tar: Ev target=(∑i:Face,DiskCovering.N30.Lower.B16.StarFaceGeometry.area (H.F i) D.rho):=by simp only [target,group,area,unit,meter,Sum.elim_inl,fName]
  have lim:(fare k:ℝ)-2*(DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger.piFloor (turns k):ℝ)≤100000*(15*(DiskCovering.N30.Lower.B16.Individual.triangleCap:ℝ)-(debit k:ℝ)/1000):=by
    have h:=(Rat.cast_le (K:=ℝ)).mpr rep.2.2.2.2
    push_cast at h
    linarith only [h]
  simp only [residue,minus,plus,times,group,Rat.cast_ofNat,tar,turns'] at rem
  linarith only [rem,qb,pol,lim,pi_lower (turns k)]

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareBill
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell (I)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (Z shell deep decode)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels (slot)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers (shellMove)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit (ordered reflection read)
open DiskCovering.N30.Lower.B16.Individual DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles B15.PositiveCells.ShellFan
open scoped BigOperators
noncomputable section

def name (g:I) (b:Bool) (d:Fin 4→Z) (j:ℕ) : Z:=
  if h:j<11 then shell (shellMove g b ⟨j,h⟩) else d (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.deepSlot 11 j)

def Clear (k:Fin 2297) (w:I→ℕ) : Prop :=
  ∀p:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price,p∈DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.rows → p.ring.k=11 →
    ∀(g:I)(b:Bool)(d:Fin 4→Z),digits 11 p.ring.code=ordered w g b → p.matches (name g b d) (decode k)=false

def Caps (k:Fin 2297) (w:I→ℕ) : Prop :=
  ∀p:DiskCovering.N30.Lower.B16.SingleCap.Price,p∈DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.rows → p.ring.k=11 → DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.permitted k p.ring.debit →
    ∀(g:I)(b:Bool),digits 11 p.ring.code=ordered w g b →
      ({name g b (fun _=>11) p.a,name g b (fun _=>11) p.b,name g b (fun _=>11) p.c}:Finset Z)∉decode k

theorem align (s g:I) (n:ℕ) (b:Bool) : ∃(a:I)(back:Bool),
    ∀j:I,slot s n (shellMove g b j)=a+reflection back j := by
  obtain ⟨a,back,h⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.align (s+⟨(n/12)%11,Nat.mod_lt _ (by decide)⟩) g (decide ((n/6)%2=1)) b
  refine ⟨a,back,fun j=>?_⟩
  by_cases rev:(n/6)%2=1 <;> simpa [ElevenOriginalModels.slot,shellMove,rev] using h j

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "Q" => originalBlock M.root
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=11)
variable {k:Fin 2297} (S:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk (.original k))

private theorem rotate (a i : I) :
    rotateAt (a.cast hk.symm) (i.cast hk.symm)=(a+i).cast hk.symm := by
  apply Fin.ext
  simp only [rotateAt,finRotate_iterate_val,Fin.val_cast,Fin.val_add,hk]

theorem shell_position (g a : I) (b back : Bool)
    (sync : ∀j:I,slot S.start S.action (shellMove g b j)=a+reflection back j) (j : ℕ) (h : j<11) :
    let R:=Individual.CyclicPlacement.patch P (a.cast hk.symm)
    R.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot 11 back j))=
      S.point (shell (shellMove g b ⟨j,h⟩)) := by
  let start:=a.cast hk.symm
  let R:=Individual.CyclicPlacement.patch P start
  let u:I:=⟨j,h⟩
  have idx : DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot 11 back j)=(reflection back u).cast hk.symm := by
    apply Fin.ext
    change (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot 11 back j)%P.size=(reflection back u).val
    rw [hk]
    cases back
    · exact Nat.mod_eq_of_lt h
    · change (11-1-j)%11=11-(j+1)
      omega
  change P.vertex (rotateAt start (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot 11 back j)))=_
  rw [idx,show rotateAt start ((reflection back u).cast hk.symm)=_ from rotate M P hk a (reflection back u)]
  rw [S.rim_order]
  exact congrArg (fun x:I=>P.vertex (x.cast hk.symm)) (sync u).symm

include T in
theorem placed (hm:M.diagram.m=30) (hb:M.diagram.B=16) (p:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price) (size:p.ring.k=11) (g:I) (b:Bool) (chosen:Fin 4→Z)
    (word:digits 11 p.ring.code=ordered (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk S.start S.action) g b)
    (restriction:∀(a:Fin P.size)(back:Bool),let R:=Individual.CyclicPlacement.patch P a
       digits p.ring.k p.ring.code=(if back then (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M R T.full).reverse else DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M R T.full) →
       ∀d:Fin 4→Fin M.diagram.m,p.matches (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.label M.diagram R p.ring.k back d) (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q)=false) :
    p.matches (name g b chosen) (decode k)=false := by
  let v:=S.point
  have actual:(decode k).image (Finset.image v)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q:=S.originalFaces
  let s:=S.start
  let n:=S.action
  obtain ⟨a,back,aligns⟩:=align s g n b
  let start:=a.cast hk.symm
  let R:=Individual.CyclicPlacement.patch P start
  let d:=fun j:Fin 4=>v (chosen j)
  have sync : ∀j:I,slot s n (shellMove g b j)=a+reflection back j := aligns
  have spoken:=word.trans (read M P T hk hm hb s g a n b back sync)
  have bound:=restriction start back (by simpa only [size] using spoken) d
  have labels (j:ℕ) : DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.label M.diagram R p.ring.k back d j=v (name g b chosen j) := by
    rw [size]
    by_cases h:j<11
    · simp only [DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.label,ite_eq_left h,name,dite_eq_left h]
      exact shell_position M P hk S g a b back sync j h
    · simp only [DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.label,ite_eq_right h,name,dite_eq_right h,d]
  cases ok:p.matches (name g b chosen) (decode k) with
  | false => rfl
  | true =>
    have bad : p.matches (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.label M.diagram R p.ring.k back d) (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q)=true := by
      apply List.all_eq_true.mpr
      intro f used
      have h:=of_decide_eq_true (List.all_eq_true.mp ok f used)
      apply decide_eq_true
      rw [←actual]
      have placed:=Finset.mem_image_of_mem (Finset.image v) h
      simpa only [DeepPatch.Triangle.sites,Finset.image_insert,Finset.image_singleton,labels] using placed
    exact (Bool.false_ne_true (bound.symm.trans bad)).elim

include T in
theorem clear (hm:M.diagram.m=30) (hb:M.diagram.B=16) (restriction:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Restrictions M P T.full) :
    Clear k (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk S.start S.action) := by
  intro p mem size g b chosen word
  apply placed M P T hk S hm hb p size g b chosen word
  intro a back _ spoken d
  exact restriction a back p mem (size.trans hk.symm) spoken d

include T in
theorem caps (hm:M.diagram.m=30) (hb:M.diagram.B=16) (restriction:DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.Restrictions M P T.full) :
    Caps k (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk S.start S.action) := by
  intro p mem size debit g b word inside
  let v:=S.point
  have actual:(decode k).image (Finset.image v)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q:=S.originalFaces
  let s:=S.start
  let n:=S.action
  obtain ⟨a,back,sync⟩:=align s g n b
  let start:=a.cast hk.symm
  let R:=Individual.CyclicPlacement.patch P start
  have spoken:=word.trans (read M P T hk hm hb s g a n b back sync)
  have call:=restriction start back p mem (size.trans hk.symm) (by simpa only [size] using spoken)
  have eq (j:ℕ) (small:j<11) : R.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R (DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.Price.slot p back j))=v (name g b (fun _=>11) j) := by
    rw [name,dite_eq_left small]
    change R.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot p.ring.k back j))=_
    rw [size]
    exact shell_position M P hk S g a b back sync j small
  let corners:Finset Z:={name g b (fun _=>11) p.a,name g b (fun _=>11) p.b,name g b (fun _=>11) p.c}
  have h : corners.image v∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q := actual ▸ Finset.mem_image_of_mem _ inside
  let f:M.diagram.Face:=⟨corners.image v,(Finset.mem_filter.mp h).1⟩
  have shape:=(DiskCovering.N30.Lower.B16.SingleCap.conditions (DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.accepted mem)).face
  rw [size] at shape
  have seen : Individual.MinimumPlacement.Incides (D:=M.diagram) R (DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.Price.slot p back p.a) (DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.Price.slot p back p.b) (DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.Price.slot p back p.c) := by
    refine ⟨f,?_,?_,?_⟩
    · rw [eq p.a (shape.1.trans (shape.2.1.trans shape.2.2))]
      exact Finset.mem_image_of_mem _ (by simp [corners])
    · rw [eq p.b (shape.2.1.trans shape.2.2)]
      exact Finset.mem_image_of_mem _ (by simp [corners])
    · rw [eq p.c shape.2.2]
      exact Finset.mem_image_of_mem _ (by simp [corners])
  exact call seen (DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.credit M P T hk k S p.ring.debit debit)

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorExit
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels (R)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger
open scoped BigOperators
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=11)

include T in
theorem impossible (hm:M.diagram.m=30) (hb:M.diagram.B=16) (c:C) (S:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk (.original (src c))) : False := by
  obtain ⟨H⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenAnnulusFrame.physical M P T hk S (tri c) (verified c).1 (verified c).2.1
  let s:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorMount.meter M P hk c S H
  let Ev:=val s
  have remainder:0≤Ev (residue c):=Finset.sum_nonneg (fun u _=>
    mul_nonneg (by exact_mod_cast (verified c).2.2.2.2.1 u) (DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorMount.nonneg M P hk c S H u))
  have quoteBound : (∑i:R,(scale c i:ℝ)*Ev (quote c i))≤(fare c:ℝ):=by
    dsimp only [fare];push_cast
    apply Finset.sum_le_sum
    intro i _
    have pos:0≤(scale c i:ℝ):=by exact_mod_cast le_trans (by decide : (0:ℚ)≤1) (le_max_left 1 _)
    have paid:=mul_le_mul_of_nonneg_left (DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorMount.scalar M P hk c S H i) pos
    linarith only [paid]
  have pol : (∑j:J,(p c j:ℝ)*Ev (polygon c j))≤0:=Finset.sum_nonpos (fun j _=>
    mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast ((verified c).2.2.1 j).1) (DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorMount.polyPaid M P hk c S H j))
  have turnsVal:(∑j:J,(a c j:ℝ)*Ev (turn c j))=(turns c:ℝ)*(2*Real.pi):=by
    dsimp only [Ev,s]
    simp [DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorMount.turnPaid,←Finset.sum_mul,turns]
  have lim:(fare c:ℝ)-2*(piFloor (turns c):ℝ)<100000*24.827:=by
    have h:=(Rat.cast_lt (K:=ℝ)).mpr (verified c).2.2.2.2.2
    push_cast at h
    linarith only [h]
  have pi:=pi_lower (turns c)
  have floor:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorMount.targetPaid M P hk c S H T hm hb
  change 24.827<Ev target at floor
  change 0≤val s (residue c) at remainder
  simp only [residue,minus,plus,times,group,Rat.cast_ofNat] at remainder
  change 0≤(∑i:R,(scale c i:ℝ)*Ev (quote c i))+(∑j:J,(p c j:ℝ)*Ev (polygon c j))-
    (∑j:J,(a c j:ℝ)*Ev (turn c j))-100000*Ev target at remainder
  rw [turnsVal] at remainder
  linarith only [pi,lim,floor,remainder,pol,quoteBound]

include T in
/-- The twenty-six original faces and all three original deep stars exclude
each paid triangulation for every physical boundary support word. -/
theorem survives (hm:M.diagram.m=30) (hb:M.diagram.B=16) (m:Fin 2297) (S:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk (.original m)) :
    loc m=0 := by
  by_contra! live
  obtain ⟨c,e⟩:=mounted m (by omega)
  subst m
  exact impossible M P T hk hm hb c S

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorExit
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.TwoFanJunctions
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator Separator.SmallSide
open DiskCovering.N30.Lower.B17.Base16.B16.TenForm (I)
open DiskCovering.N30.Lower.B17.Base16.B16.TenBinding (Z shell deep)
open scoped BigOperators Fin.NatCast
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk : P.size=10)
open DiskCovering.N30.Lower.B17.Base16.B16.TenBinding (slot)

def shellMove (g:I) (b:Bool) (j:I) := g+(if b then -j else j)
def widthOf (quad : Bool) : I := if quad then 3 else 2

def shellArc (i : I) (quad : Bool) : List I :=
  (List.range ((widthOf quad).val+1)).map (fun j : ℕ=>i+(j:I))

def arcRoot (g : I) (b : Bool) (i : I) (quad : Bool) :=
  shellMove g b (if b then i+widthOf quad else i)

theorem moved_arc : ∀(g : I) (b : Bool) (i : I) (quad : Bool),
    let d:=arcRoot g b i quad
    let k:=widthOf quad
    let v:=shellMove g b
    (d=if b then v (i+k) else v i) ∧
    (d+k=if b then v i else v (i+k)) ∧
    (shellArc i quad).map v=(if b then (shellArc d quad).reverse else shellArc d quad) := by
  native_decide

def decode (k:Fin 3205) := DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.faces (DiskCovering.N30.Lower.B17.Base16.B16.TenReduced.lift k)

def star (k:Fin 3205) (z:Z):=(decode k).filter (fun f=>z∈f)
def valence (k:Fin 3205) (w:I→ℕ) (z:Z) := (star k z).card+(if h:z.val<10 then w ⟨z.val,h⟩+2 else 0)
def word (s:I) (n:ℕ) (j:I):=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full ((slot s n j).cast hk.symm)

structure Admitted (k:Fin 3205) (w:I→ℕ) : Prop where
  total : (∑j:I,w j)=16
  ceiling : ∀j,w j≤3
  floor : ∀j:Z,4≤valence k w j
  separated : ∀f∈decode k,∀i j:Z,i≠j → i∈f → j∈f → valence k w i=4 → valence k w j≠4
  chord : ∀f∈decode k,∀(i:I)(quad:Bool),shell i∈f → shell (i+widthOf quad)∈f → ((shellArc i quad).map w).sum≤5
  starBudget : ∀A:Finset Z,
    (∀i∈A,∀j∈A,i≠j → ∀f∈decode k,i∈f → j∉f) →
    (∑i∈A,Individual.MinimumPlacement.siteCredit (valence k w i))≤4387
include T in
private theorem paid (hm : M.diagram.m=30) (hb : M.diagram.B=16) {s i : I} {p : ℕ} (quad : Bool)
    (link : VoronoiAdjacent M.diagram.center (site M P hk (slot s p i)) (site M P hk (slot s p (i+widthOf quad)))) :
    ((shellArc i quad).map (word M P T hk s p)).sum≤5 := by
  let b:=decide ((p)%2=1)
  let g:=s
  let d:=arcRoot g b i quad
  let k:=widthOf quad
  let w:=fun j:I=>DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full (j.cast hk.symm)
  obtain ⟨u,v,t⟩:=moved_arc g b i quad
  have same : shellMove g b=slot s p := by
    funext j
    by_cases h:(p)%2=1 <;> simp [shellMove,g,b,TenBinding.slot,h]
  rw [same] at u v t
  change d=(if b then slot s p (i+k) else slot s p i) at u
  change d+k=(if b then slot s p i else slot s p (i+k)) at v
  have edge : VoronoiAdjacent M.diagram.center (site M P hk (d+0)) (site M P hk (d+k)) := by
    rw [add_zero,v,u]
    cases b
    · exact link
    · exact link.symm
  have width : k.val=2 ∨ k.val=3 := by cases quad <;> decide
  have cap:=DiskCovering.N30.Lower.B17.Base16.B16.ChordSix.inclusive M P T hk hm hb d k width edge
  have eq : ((shellArc d quad).map w).sum=DiskCovering.N30.Lower.B17.Base16.B16.ChordSix.chunk M P T hk d (k.val+1) := by
    let weight:=fun j:ℕ=>w (d+(j:I))
    have total (n:ℕ) : ((List.range n).map weight).sum=∑j∈Finset.range n,weight j := by
      induction n with
      | zero => simp
      | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]
    simpa only [shellArc,DiskCovering.N30.Lower.B17.Base16.B16.ChordSix.chunk,List.map_map,Function.comp_def,weight,w,k] using total (k.val+1)
  have turn:=congrArg (fun l : List I=>(l.map w).sum) t
  simp only [List.map_map] at turn
  change (((shellArc i quad).map (word M P T hk s p)).sum)=_ at turn
  rw [turn]
  rw [←eq] at cap
  dsimp only [d] at cap
  by_cases hb : b=true
  · simp [hb,List.map_reverse] at cap ⊢; exact cap
  · simp [hb] at cap ⊢; exact cap

include T in
theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=16) (k:Fin 3205) (S:DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.Placement M P hk (DiskCovering.N30.Lower.B17.Base16.B16.TenReduced.lift k)) :
    Admitted k (word M P T hk S.start S.action) := by
  let s:=S.start
  let p:=S.action
  let ix:=fun j:I=>(slot s p j).cast hk.symm
  let v:=S.point
  have actual:(decode k).image (Finset.image v)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q:=S.originalFaces
  have vs (j:I) : v (shell j)=P.vertex (ix j):=S.rim_order j
  have inj:Function.Injective v:=S.point.injective
  have shinj : Function.Injective shell := fun i j h=>Fin.ext (by simpa only [shell,Fin.val_castAdd] using congrArg Fin.val h)
  have ixi : Function.Injective ix := by
    intro i j e
    exact shinj (inj ((vs i).trans ((congrArg P.vertex e).trans (vs j).symm)))
  have prior:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.bounded M P T.full hb hm.le T.ears_le_one
  have shellDegree (j:I) : (star k (shell j)).card+word M P T hk s p j+2=
      (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center (P.vertex (ix j))).card := by
    have eq : (star k (shell j)).image (Finset.image v)=
        (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q).filter (fun f=>P.vertex (ix j)∈f) := by
      ext f
      constructor
      · intro hit
        obtain ⟨g,inG,rfl⟩:=Finset.mem_image.mp hit
        obtain ⟨valid,inc⟩:=Finset.mem_filter.mp inG
        exact Finset.mem_filter.mpr ⟨actual ▸ Finset.mem_image_of_mem _ valid,
          vs j ▸ Finset.mem_image_of_mem _ inc⟩
      · intro hit
        obtain ⟨real,inc⟩:=Finset.mem_filter.mp hit
        rw [←actual] at real
        obtain ⟨g,inG,rfl⟩:=Finset.mem_image.mp real
        rw [←vs j] at inc
        obtain ⟨u,gu,ue⟩:=Finset.mem_image.mp inc
        exact Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨inG,inj ue ▸ gu⟩,rfl⟩
    have c:=congrArg Finset.card eq
    rw [Finset.card_image_of_injective _ (Finset.image_injective inj),DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.shell_card M P T] at c
    change (star k (shell j)).card+DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full (ix j)+2=_
    rw [c]
    exact DiskCovering.N30.Lower.B17.Base16.B16.CentralFan.measured_count M P T hm.le hb (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb) (ix j)
  have split : ∀j:Z,(∃i:I,j=shell i) ∨ ∃d:Fin 4,j=deep d:=by decide
  have inside (j:Z) : v j∈Q := by
    rcases split j with ⟨i,rfl⟩|⟨d,rfl⟩
    · rw [vs];exact (Finset.mem_inter.mp (P.vertex_mem _)).1
    · rw [T.full];exact (Finset.mem_sdiff.mp (S.inside d)).1
  have exactDegree (j:Z) : valence k (word M P T hk s p) j=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (v j) := by
    rcases split j with ⟨i,rfl⟩|⟨d,rfl⟩
    · change (star k (shell i)).card+(if h:i.val<10 then word M P T hk s p ⟨i.val,h⟩+2 else 0)=_
      rw [dite_eq_left i.isLt,vs,←add_assoc];exact shellDegree i
    · have h:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.star_degree M P T v inj (decode k) actual (deep d) (S.inside d)
      have no:¬(deep d).val<10:=by fin_cases d <;> decide
      simpa only [valence,star,dite_eq_right no,add_zero] using h
  refine ⟨?_,fun j=>prior.cap (ix j),?_,?_,?_,?_⟩
  · let e:=Equiv.ofBijective ix ((Fintype.bijective_iff_injective_and_card _).mpr ⟨ixi,by simp [hk]⟩)
    exact (e.sum_comp (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full)).trans prior.word
  · intro j;rw [exactDegree]
    exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points _
      (mem_interiorSites.mp (originalBlock_subset M.root (inside j)))
  · intro f member i j ne fi fj d e
    have h:f.image v∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q:=actual ▸ Finset.mem_image_of_mem _ member
    let g:M.diagram.Face:=⟨f.image v,(Finset.mem_filter.mp h).1⟩
    have adjacent:=Classification.NineShellEars.face_adjacent D g (inj.ne ne) (Finset.mem_image_of_mem _ fi) (Finset.mem_image_of_mem _ fj)
    rw [exactDegree] at d e
    exact Classification.Quadrilateral.no_adjacent_four M (originalBlock_subset M.root (inside i)) (originalBlock_subset M.root (inside j)) d e adjacent
  · intro f member i quad fi fj
    let j:=i+widthOf quad
    have ne : i≠j := (show ∀ i:I,∀q:Bool,i≠i+widthOf q by decide) i quad
    have h : f.image v∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q := actual ▸ Finset.mem_image_of_mem _ member
    let g : M.diagram.Face:=⟨f.image v,(Finset.mem_filter.mp h).1⟩
    have adjacent:=Classification.NineShellEars.face_adjacent D g (inj.ne (shinj.ne ne))
      (Finset.mem_image_of_mem _ fi) (Finset.mem_image_of_mem _ fj)
    rw [vs,vs] at adjacent
    exact paid M P T hk hm hb quad adjacent
  · intro A independent
    have separate (i:Z) (hi:i∈A) (j:Z) (hj:j∈A) (ne:i≠j) (f:Finset (Fin M.diagram.m))
        (hf:f∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q) (fi:v i∈f) (fj:v j∈f) : False := by
      rw [←actual] at hf
      obtain ⟨g,real,rfl⟩:=Finset.mem_image.mp hf
      obtain ⟨x,gx,ex⟩:=Finset.mem_image.mp fi
      obtain ⟨y,gy,ey⟩:=Finset.mem_image.mp fj
      exact independent i hi j hj ne g real (inj ex ▸ gx) (inj ey ▸ gy)
    have budget:=DiskCovering.N30.Lower.B17.Base16.B16.IndependentStars.budget M hm hb T.full A v inj (fun i _=>inside i) separate
    dsimp only [s,p] at exactDegree
    simpa only [exactDegree] using budget

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger
open DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels (V R Edge edge embed core rim owner)
open DiskCovering.N30.Lower.B17.Base16.B16.TenBinding (I deep shell)
open ElevenLow.ThreeStep
open DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open scoped BigOperators

def ms:=DiskCovering.N30.Lower.B16.K10.TenSectorData.models.decode.getD #[]
abbrev C:=Fin ms.size
abbrev J:=Fin 4
abbrev Corner:=Fin 3
def idxData:=DiskCovering.N30.Lower.B16.K10.TenSectorData.index.decode.getD #[]
def degData:=DiskCovering.N30.Lower.B16.K10.TenSectorData.degrees.decode.getD #[]
def angData:=DiskCovering.N30.Lower.B16.K10.TenSectorData.angles.decode.getD #[]
def polyData:=DiskCovering.N30.Lower.B16.K10.TenSectorData.polygons.decode.getD #[]
def src (c:C) : Fin 3205:=⟨(ms[c.val]?.getD 0).toNat%3205,Nat.mod_lt _ (by decide)⟩
def loc (m:Fin 3205):=(idxData[m.val]?.getD 0).toNat
def entries:=DiskCovering.N30.Lower.B16.K10.TenSectorData.entries.decode.getD #[]
def raw (c:C) (i:R):=(entries[4*(26*c.val+i.val)]?.getD 0).toNat
def pt (c:C) (i:R) (t:Corner) : V:=⟨(raw c i/24^t.val)%24,Nat.mod_lt _ (by decide)⟩
def tri (c:C) (i:R):Finset V:={pt c i 0,pt c i 1,pt c i 2}
def dd (j:J):=embed (deep j)
def inc (c:C) (j:J):=Finset.univ.filter fun i:R=>dd j∈tri c i
def deg (c:C) (j:J):ElevenLow.ThreeStep.FullPolygon.Key:=
  ⟨((degData[4*c.val+j.val]?.getD 0).toNat-4)%10,Nat.mod_lt _ (by decide)⟩
def a (c:C) (j:J):ℚ:=(angData[4*c.val+j.val]?.getD 0:ℤ)
def p (c:C) (j:J):ℚ:=(polyData[4*c.val+j.val]?.getD 0:ℤ)
def coeff (c:C) (j:J):ℚ:=(ElevenLow.ThreeStep.FullPolygon.coefficient (deg c j):ℚ)/100000
def scale (c:C) (i:R):ℚ:=max 1 (100000-∑j:J,if dd j∈tri c i then p c j else 0)
def priceData:=DiskCovering.N30.Lower.B16.K10.TenSectorData.prices.decode.getD #[]
def price (n:ℕ):DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Row:=
  let v:=fun i:ℕ=>priceData[8*n+i]?.getD 0
  ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7⟩
def ref (c:C) (i:R):=raw c i/13824
def r (c:C) (i:R):=price (ref c i)

abbrev A:=R ⊕ ((R×V) ⊕ Edge)
abbrev Form:=A→ℚ
def basis (a:A):Form:=fun u=>if u=a then 1 else 0
def area (i:R):Form:=basis (.inl i)
def angle (i:R) (x:V):Form:=basis (.inr (.inl (i,x)))
def rod (x y:V):Form:=basis (.inr (.inr (edge x y)))
def side (c:C) (i:R) (v:V):Form:=
  let x:=pt c i 0;let y:=pt c i 1;let z:=pt c i 2
  if v=x then rod y z else if v=y then rod x z else rod x y

def quote (c:C) (i:R):Form:=
  let f:=r c i;let x:=pt c i 0;let y:=pt c i 1;let z:=pt c i 2
  area i+((f.wx:ℚ)/10000) • angle i x+((f.wy:ℚ)/10000) • angle i y+((f.wz:ℚ)/10000) • angle i z+
    ((f.kx:ℚ)/40000) • rod z y+((f.ky:ℚ)/40000) • rod x z+((f.kz:ℚ)/40000) • rod y x

def turn (c:C) (j:J):Form:=∑i∈inc c j,angle i (dd j)
def polygon (c:C) (j:J):Form:=(∑i∈inc c j,area i)-coeff c j • ∑i∈inc c j,side c i (dd j)
def target : Form:=(∑i:R,area i)-(0.6:ℚ) • ∑j:I,angle (rim j) (owner j)
def residue (c:C):Form:=(∑i:R,scale c i • quote c i)+(∑j:J,p c j • polygon c j)-
    (∑j:J,a c j • turn c j)-(100000:ℚ) • target
def fare (c:C):ℚ:=∑i:R,scale c i*((r c i).fare:ℚ)/1000000
def turns (c:C):ℚ:=∑j:J,a c j
def piFloor (t:ℚ):ℚ:=if 0≤t then 3.141592*t else 3.141593*t
def Match (c:C):Prop:=
  Finset.univ.image (fun i:Fin 16=>tri c (core i))=(DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.faces (DiskCovering.N30.Lower.B17.Base16.B16.TenReduced.lift (src c))).image (Finset.image embed) ∧
  (∀j:I,tri c (rim j)={owner j,embed (shell j),embed (shell (j+1))}) ∧
  (∀j:J,0≤p c j ∧ (inc c j).card=ElevenLow.ThreeStep.FullPolygon.degree (deg c j)) ∧
  (∀i:R,ref c i<priceData.size/8) ∧
  (∀u:A,0≤residue c u) ∧ fare c-2*piFloor (turns c)<100000*24.827

instance (c:C):Decidable (Match c):=by unfold Match;infer_instance

def scaleInt (c:C) (i:R):ℤ:=max 1 (100000-∑j:J,if dd j∈tri c i then polyData[4*c.val+j.val]?.getD 0 else 0)

private theorem scaleInt_cast (c:C) (i:R) : (scaleInt c i:ℚ)=scale c i := by
  simp only [scaleInt,scale,p,Int.cast_max,Int.cast_one,Int.cast_sub,Int.cast_ofNat,Int.cast_sum]
  congr 2
  apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp

def quoteTerms (c:C) (i:R):List (A×ℤ):=
  let f:=r c i;let x:=pt c i 0;let y:=pt c i 1;let z:=pt c i 2
  let s:=scaleInt c i
  [(.inl i,200000*s),
   (.inr (.inl (i,x)),20*s*f.wx),
   (.inr (.inl (i,y)),20*s*f.wy),
   (.inr (.inl (i,z)),20*s*f.wz),
   (.inr (.inr (edge z y)),5*s*f.kx),
   (.inr (.inr (edge x z)),5*s*f.ky),
   (.inr (.inr (edge y x)),5*s*f.kz)]

def polyTurnTerms (c:C) (j:J):List (A×ℤ):=
  let pj:=polyData[4*c.val+j.val]?.getD 0
  let aj:=angData[4*c.val+j.val]?.getD 0
  let cj:ℤ:=(ElevenLow.ThreeStep.FullPolygon.coefficient (deg c j):ℤ)
  (List.finRange 26).flatMap fun i=>
    if dd j∈tri c i then
      let x:=pt c i 0;let y:=pt c i 1;let z:=pt c i 2
      let opp:=if dd j=x then edge y z else if dd j=y then edge x z else edge x y
      [(.inl i,200000*pj),(.inr (.inr opp),-(2*pj*cj)),(.inr (.inl (i,dd j)),-(200000*aj))]
    else []

def targetTerms : List (A×ℤ):=
  ((List.finRange 26).map fun i=>(.inl i,-20000000000))++
  ((List.finRange 10).map fun j=>(.inr (.inl (rim j,owner j)),12000000000))

def residueTerms (c:C):List (A×ℤ):=
  ((List.finRange 26).flatMap (quoteTerms c))++
  ((List.finRange 4).flatMap (polyTurnTerms c))++
  targetTerms

private theorem evalTerms_residue (c:C) (u:A) :
    LedgerFast.evalTerms (residueTerms c) u = 200000 * residue c u := by
  have hb (a:A) : basis a u = LedgerFast.ind u a := rfl
  have hq (i:R) : LedgerFast.evalTerms (quoteTerms c i) u = 200000 * (scale c i • quote c i) u := by
    simp only [quoteTerms,LedgerFast.evalTerms_cons_ind,LedgerFast.evalTerms_nil,
      quote,area,angle,rod,hb,Pi.smul_apply,Pi.add_apply,smul_eq_mul,←scaleInt_cast]
    push_cast; ring
  have hpt (j:J) : LedgerFast.evalTerms (polyTurnTerms c j) u =
      200000 * ((p c j • polygon c j) u - (a c j • turn c j) u) := by
    unfold polyTurnTerms
    rw [LedgerFast.evalTerms_finRange]
    have hstep (i:R) : LedgerFast.evalTerms
        (if dd j∈tri c i then
          let x:=pt c i 0;let y:=pt c i 1;let z:=pt c i 2
          let opp:=if dd j=x then edge y z else if dd j=y then edge x z else edge x y
          [(.inl i,200000*(polyData[4*c.val+j.val]?.getD 0)),
           (.inr (.inr opp),-(2*(polyData[4*c.val+j.val]?.getD 0)*(ElevenLow.ThreeStep.FullPolygon.coefficient (deg c j):ℤ))),
           (.inr (.inl (i,dd j)),-(200000*(angData[4*c.val+j.val]?.getD 0)))]
        else []) u =
        if dd j∈tri c i then
          200000 * (p c j * (area i u - coeff c j * side c i (dd j) u) - a c j * angle i (dd j) u)
        else 0 := by
      split_ifs with hmem
      · simp only [LedgerFast.evalTerms_cons_ind,LedgerFast.evalTerms_nil,
          area,angle,side,rod,hb,p,a,coeff]
        by_cases h1 : dd j = pt c i 0
        · simp only [ite_eq_left h1,hb]; push_cast; ring
        · by_cases h2 : dd j = pt c i 1
          · simp only [ite_eq_right h1,ite_eq_left h2,hb]; push_cast; ring
          · simp only [ite_eq_right h1,ite_eq_right h2,hb]; push_cast; ring
      · rfl
    simp_rw [hstep]
    rw [←Finset.sum_filter]
    simp only [polygon,turn,inc,Pi.smul_apply,Pi.sub_apply,Finset.sum_apply,smul_eq_mul]
    simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.mul_sum]
  have ht : LedgerFast.evalTerms targetTerms u = -(200000 * ((100000:ℚ) • target) u) := by
    simp only [targetTerms,LedgerFast.evalTerms_append,LedgerFast.evalTerms_map_finRange_ind,
      target,area,angle,hb,Pi.smul_apply,Pi.sub_apply,Finset.sum_apply,smul_eq_mul]
    rw [←Finset.mul_sum,←Finset.mul_sum]
    push_cast; ring
  simp only [residueTerms,LedgerFast.evalTerms_append,LedgerFast.evalTerms_finRange,hq,hpt,ht,
    residue,Pi.add_apply,Pi.sub_apply,Finset.sum_apply]
  rw [←Finset.mul_sum,←Finset.mul_sum,Finset.sum_sub_distrib]
  ring

def MatchFast (c:C):Prop:=
  Finset.univ.image (fun i:Fin 16=>tri c (core i))=(DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.faces (DiskCovering.N30.Lower.B17.Base16.B16.TenReduced.lift (src c))).image (Finset.image embed) ∧
  (∀j:I,tri c (rim j)={owner j,embed (shell j),embed (shell (j+1))}) ∧
  (∀j:J,0≤p c j ∧ (inc c j).card=ElevenLow.ThreeStep.FullPolygon.degree (deg c j)) ∧
  (∀i:R,ref c i<priceData.size/8) ∧
  LedgerFast.accumNonneg (LedgerFast.slotSize 26 24) LedgerFast.encA (residueTerms c)=true ∧
  fare c-2*piFloor (turns c)<100000*24.827

instance (c:C):Decidable (MatchFast c):=by unfold MatchFast;infer_instance

set_option maxRecDepth 100000 in
private theorem verifiedFast : ∀c:C,MatchFast c := by native_decide

theorem verified : ∀c:C,Match c := fun c => by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩:=verifiedFast c
  refine ⟨h1,h2,h3,h4,fun u=>?_,h6⟩
  have hge := LedgerFast.evalTerms_nonneg_of_accum (LedgerFast.slotSize 26 24) LedgerFast.encA LedgerFast.encA_injective (residueTerms c) h5 u
  rw [evalTerms_residue] at hge
  linarith

set_option maxRecDepth 100000 in
theorem scalar : ∀n:Fin (priceData.size/8),DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.check (price n.val)=true := by native_decide

theorem mounted : ∀m:Fin 3205,0<loc m → ∃c:C,src c=m := by native_decide

noncomputable section

def val (s:A→ℝ) (f:Form):ℝ:=∑u:A,(f u:ℝ)*s u

theorem plus (s:A→ℝ) (f g:Form):val s (f+g)=val s f+val s g:=by
  simp [val,add_mul,Finset.sum_add_distrib]

theorem minus (s:A→ℝ) (f g:Form):val s (f-g)=val s f-val s g:=by
  simp [val,sub_mul,Finset.sum_sub_distrib]

theorem times (s:A→ℝ) (q:ℚ) (f:Form):val s (q • f)=(q:ℝ)*val s f:=by
  simp [val,mul_add,Finset.mul_sum,mul_assoc]

theorem group {α:Type*} [DecidableEq α] (s:A→ℝ) (js:Finset α) (f:α→Form):
    val s (∑j∈js,f j)=∑j∈js,val s (f j):=by
  induction js using Finset.induction_on with
  | empty=>simp [val]
  | insert j js hj ih=>simp [hj,plus,ih]

theorem unit (s:A→ℝ) (u:A):val s (basis u)=s u:=by
  classical
  rcases u with r | rv | e <;> simp [val,basis,apply_ite (Rat.cast : ℚ → ℝ),ite_mul]

theorem pi_lower (t:ℚ) : (piFloor t:ℝ)≤Real.pi*(t:ℝ):=by
  by_cases h:0≤t
  · simp only [piFloor,ite_eq_left h];push_cast
    exact mul_le_mul_of_nonneg_right Real.pi_gt_d6.le (by exact_mod_cast h)
  · simp only [piFloor,ite_eq_right h];push_cast
    exact mul_le_mul_of_nonpos_right Real.pi_lt_d6.le (by exact_mod_cast le_of_not_ge h)

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger
end
