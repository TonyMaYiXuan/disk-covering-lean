module

public import DiskCovering.N30.Lower.B17.Base16.Geometry036
meta import DiskCovering.N30.Lower.B17.Base16.Geometry036
public import DiskCovering.N30.Lower.B17.Base16.Geometry037
meta import DiskCovering.N30.Lower.B17.Base16.Geometry037
public import DiskCovering.N30.Lower.B17.Base16.Geometry218
meta import DiskCovering.N30.Lower.B17.Base16.Geometry218
public import DiskCovering.N30.Lower.B17.Base16.Geometry246
meta import DiskCovering.N30.Lower.B17.Base16.Geometry246
public import DiskCovering.N30.Lower.B17.Base16.Geometry247
meta import DiskCovering.N30.Lower.B17.Base16.Geometry247
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingPlacement
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open B15.PositiveCells DiskCovering.N30.Lower.B16.LongCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.Individual Individual.MinimumPlacement DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell (I)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit (ordered)
open scoped BigOperators
noncomputable section

def funded (m:Fin 2297) (d:ℕ):Prop:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.permitted m d ∨ d≤DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareLedger.debit m
def Clear (m:Fin 2297) (v:I→ℕ):Prop:=
  (∀(g:I)(b:Bool)(d:ℕ),funded m d → (11,Nat.ofDigits 4 (ordered v g b).reverse,d)∉originalHeaders) ∧
  ∀p∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenNewRings.rows,funded m p.debit → ∀(g:I)(b:Bool),digits 11 p.code≠ordered v g b

def Joint (m:Fin 2297) (v:I→ℕ):Prop:=
  ∀p:DiskCovering.N30.Lower.B16.Individual.Row,((∃i:Fin 6513,p=DiskCovering.N30.Lower.B16.Individual.entry i) ∨ p∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenNewRings.rows ∨ p∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenJointRings.rows) → p.k=11 →
  ∀d:ℕ,funded m d → p.debit*p.corePrice≤d*(p.ownerPrice+p.corePrice) →
    ∀(g:I)(b:Bool),digits 11 p.code≠ordered v g b

def Split (m:Fin 2297) (v:I→ℕ):Prop:=
  ∀p:DiskCovering.N30.Lower.B16.Individual.Row,((∃i:Fin 6513,p=DiskCovering.N30.Lower.B16.Individual.entry i) ∨ p∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenNewRings.rows ∨ p∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenJointRings.rows) → p.k=11 →
  ∀(G:Finset (Fin 14))(d:ℕ),funded m d →
    (∀i∈G,∀j∈G,i≠j → ∀f∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.decode m,i∈f → j∉f) →
    p.debit*p.corePrice≤(∑i∈G,Individual.MinimumPlacement.siteCredit (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.valence m v i))*p.ownerPrice+d*p.corePrice →
    ∀(g:I)(b:Bool),digits 11 p.code≠ordered v g b

private theorem newRings_k : DiskCovering.N30.Lower.B17.Base16.B16.ElevenNewRings.rows.all (fun r => decide (r.k = 11)) = true := by native_decide

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=11)

theorem clear (hm:M.diagram.m=30) (hb:M.diagram.B=16) (m:Fin 2297) (V:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk (.original m))
    {w:Leg (original M).val→ℝ} (S:DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A:Anchors M w) (empty:originalRuns M w=∅) :
    Clear m (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk V.start V.action) := by
  have credit (d:ℕ) (h:funded m d):PhysicalCredit M d:=by
    rcases h with old|area
    · exact DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.credit M P T hk m V d old
    · obtain ⟨F,r,proof,le⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareTransfer.credit M P T hk m V
      exact ⟨F,r,proof,area.trans le⟩
  have zero:=DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb
  constructor
  · intro g b d bill
    obtain ⟨a,back,aligned⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.align V.start g V.action b
    have talked:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.read M P T hk hm hb V.start g a V.action b back aligned
    rw [Individual.CyclicPlacement.source_rotates M P T.full hm.le hb zero] at talked
    have cleared:=Individual.ReflectedPlacement.physical_dihedral M hm.le hb P T.full zero (a.cast hk.symm) back S A empty (credit d bill)
    rw [talked]
    cases back <;> simpa [hk] using cleared
  · intro p mem bill g b matchWord
    have ok:=List.all_eq_true.mp DiskCovering.N30.Lower.B17.Base16.B16.ElevenNewRings.verified.2 p mem
    have size : p.k = 11 := of_decide_eq_true (List.all_eq_true.mp newRings_k p mem)
    obtain ⟨a,back,aligned⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.align V.start g V.action b
    have spoken:=matchWord.trans (DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.read M P T hk hm hb V.start g a V.action b back aligned)
    exact DiskCovering.N30.Lower.B17.Base16.B16.TenRoleBill.physical M (j:=11) (by decide) hm.le hb (Individual.CyclicPlacement.patch P (a.cast hk.symm)) T.full zero
      S A empty p ok (size.trans hk.symm) back (by simpa only [size] using spoken) (credit p.debit bill)

theorem joint (hm:M.diagram.m=30) (hb:M.diagram.B=16) (m:Fin 2297) (V:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk (.original m))
    {w:Leg (original M).val→ℝ} (S:DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A:Anchors M w) (empty:originalRuns M w=∅) :
    Joint m (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk V.start V.action) := by
  have credit (d:ℕ) (h:funded m d):PhysicalCredit M d:=by
    rcases h with old|area
    · exact DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.credit M P T hk m V d old
    · obtain ⟨F,r,proof,le⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareTransfer.credit M P T hk m V
      exact ⟨F,r,proof,area.trans le⟩
  have zero:=DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb
  intro p member size d bill rate g b matchWord
  have ok:DiskCovering.N30.Lower.B17.Base16.B16.TenRoleBill.checkAt 11 p=true:=by
    rcases member with ⟨i,rfl⟩|new|joined
    · exact size ▸ DiskCovering.N30.Lower.B17.Base16.B16.TenRoleBill.entry_checked i
    · exact List.all_eq_true.mp DiskCovering.N30.Lower.B17.Base16.B16.ElevenNewRings.verified.2 p new
    · exact List.all_eq_true.mp DiskCovering.N30.Lower.B17.Base16.B16.ElevenJointRings.verified.2 p joined
  obtain ⟨a,back,aligned⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.align V.start g V.action b
  have spoken:=matchWord.trans (DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.read M P T hk hm hb V.start g a V.action b back aligned)
  exact DiskCovering.N30.Lower.B17.Base16.B16.TenRoleBill.physical_joint M (j:=11) (by decide) hm.le hb (Individual.CyclicPlacement.patch P (a.cast hk.symm)) T.full zero
    S A empty p ok (size.trans hk.symm) back (by simpa only [size] using spoken) d rate (credit d bill)

theorem split (hm:M.diagram.m=30) (hb:M.diagram.B=16) (m:Fin 2297) (V:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk (.original m))
    {w:Leg (original M).val→ℝ} (S:DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A:Anchors M w) (empty:originalRuns M w=∅)
    (owners:DiskCovering.N30.Lower.B17.Base16.B16.IndependentStars.OwnerProfile M (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.decode m) (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.valence m (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk V.start V.action))) :
    Split m (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk V.start V.action) := by
  have credit (d:ℕ) (h:funded m d):PhysicalCredit M d:=by
    rcases h with old|area
    · exact DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.credit M P T hk m V d old
    · obtain ⟨F,r,proof,le⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareTransfer.credit M P T hk m V
      exact ⟨F,r,proof,area.trans le⟩
  have zero:=DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb
  intro p member size vertices d bill independent rate g b matchWord
  have ok:DiskCovering.N30.Lower.B17.Base16.B16.TenRoleBill.checkAt 11 p=true:=by
    rcases member with ⟨i,rfl⟩|new|joined
    · exact size ▸ DiskCovering.N30.Lower.B17.Base16.B16.TenRoleBill.entry_checked i
    · exact List.all_eq_true.mp DiskCovering.N30.Lower.B17.Base16.B16.ElevenNewRings.verified.2 p new
    · exact List.all_eq_true.mp DiskCovering.N30.Lower.B17.Base16.B16.ElevenJointRings.verified.2 p joined
  obtain ⟨a,back,aligned⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.align V.start g V.action b
  have spoken:=matchWord.trans (DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.read M P T hk hm hb V.start g a V.action b back aligned)
  exact DiskCovering.N30.Lower.B17.Base16.B16.TenRoleBill.physical_split M (j:=11) (by decide) hm.le hb (Individual.CyclicPlacement.patch P (a.cast hk.symm)) T.full zero
    S A empty p ok (size.trans hk.symm) back (by simpa only [size] using spoken) _ d rate (owners vertices independent).2 (credit d bill)

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingPlacement
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenBareBill
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length_vsub_swap)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open ElevenLow.ThreeStep DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open DiskCovering.N30.Lower.B17.Base16.B16.TenBinding (Z deep)
open DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels (V R Edge edge core embed)
open DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger (A J val unit plus minus times group area angle rod pi_lower)
open DiskCovering.N30.Lower.B17.Base16.B16.TenBareLedger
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
def fx (i:R):=H.F ⟨i.val%16,Nat.mod_lt _ (by decide)⟩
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
  obtain ⟨xy,xz,yz⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenFourBill.neq (eq ▸ (H.F i).card)
  have chk:=DiskCovering.N30.Lower.B17.Base16.B16.TenBareLedger.scalar ⟨ref k i,(verified k live).2.2.1 i⟩
  have q:=DiskCovering.N30.Lower.B17.Base16.B16.TenBareTriangle.paid D (r k i) chk (H.F i) (x:=H.v (pt k i 0)) (y:=H.v (pt k i 1)) (z:=H.v (pt k i 2))
    (by rw [eq];simp) (by rw [eq];simp) (by rw [eq];simp) xy xz yz
  simp only [quote,plus,times,area,angle,unit]
  simp only [measuredRod]
  simp only [meter,Sum.elim_inl,Sum.elim_inr,vName,fName]
  dsimp only [rate] at q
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
  obtain ⟨xy,xz,yz⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenFourBill.neq (eq ▸ (H.F i).card)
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

theorem budget (live:0<debit k) : (∑i:Face,DiskCovering.N30.Lower.B16.StarFaceGeometry.area (H.F i) D.rho)≤16*(DiskCovering.N30.Lower.B16.Individual.triangleCap:ℝ)-(debit k:ℝ)/1000:=by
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
  have lim:(fare k:ℝ)-2*(DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.piFloor (turns k):ℝ)≤100000*(16*(DiskCovering.N30.Lower.B16.Individual.triangleCap:ℝ)-(debit k:ℝ)/1000):=by
    have h:=(Rat.cast_le (K:=ℝ)).mpr rep.2.2.2.2
    push_cast at h
    linarith only [h]
  simp only [residue,minus,plus,times,group,Rat.cast_ofNat,tar,turns'] at rem
  linarith only [rem,qb,pol,lim,pi_lower (turns k)]

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenBareBill
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenPatches
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator
open DiskCovering.N30.Lower.B17.Base16.B16.TenForm (I)
open DiskCovering.N30.Lower.B17.Base16.B16.TenBinding (Z shell deep)
open DiskCovering.N30.Lower.B17.Base16.B16.TenBinding (slot)
open DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers (shellMove decode)
open DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit (ordered reflection read)
open DiskCovering.N30.Lower.B16.Individual DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles B15.PositiveCells.ShellFan
open scoped BigOperators
noncomputable section

def name (g:I) (b:Bool) (d:Fin 4→Z) (j:ℕ) : Z:=
  if h:j<10 then shell (shellMove g b ⟨j,h⟩) else d (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.deepSlot 10 j)

def Clear (k:Fin 3205) (w:I→ℕ) : Prop :=
  ∀p:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price,p∈DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.rows → p.ring.k=10 →
    ∀(g:I)(b:Bool)(d:Fin 4→Z),digits 10 p.ring.code=ordered w g b → p.matches (name g b d) (decode k)=false

def Caps (k:Fin 3205) (w:I→ℕ) : Prop :=
  ∀p:DiskCovering.N30.Lower.B16.SingleCap.Price,p∈DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.rows → p.ring.k=10 → DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.permitted k p.ring.debit →
    ∀(g:I)(b:Bool),digits 10 p.ring.code=ordered w g b →
      ({name g b (fun _=>10) p.a,name g b (fun _=>10) p.b,name g b (fun _=>10) p.c}:Finset Z)∉decode k

theorem align (s g:I) (n:ℕ) (b:Bool) : ∃(a:I)(back:Bool),
    ∀j:I,slot s n (shellMove g b j)=a+reflection back j := by
  obtain ⟨a,back,h⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.align (s) g (decide ((n)%2=1)) b
  refine ⟨a,back,fun j=>?_⟩
  by_cases rev:(n)%2=1 <;> simpa [TenBinding.slot,shellMove,rev] using h j

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "Q" => originalBlock M.root
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=10)
variable {k:Fin 3205} (S:DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.Placement M P hk (DiskCovering.N30.Lower.B17.Base16.B16.TenReduced.lift k))

private theorem rotate (a i : I) :
    rotateAt (a.cast hk.symm) (i.cast hk.symm)=(a+i).cast hk.symm := by
  apply Fin.ext
  simp only [rotateAt,finRotate_iterate_val,Fin.val_cast,Fin.val_add,hk]

theorem shell_position (g a : I) (b back : Bool)
    (sync : ∀j:I,slot S.start S.action (shellMove g b j)=a+reflection back j) (j : ℕ) (h : j<10) :
    let R:=Individual.CyclicPlacement.patch P (a.cast hk.symm)
    R.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot 10 back j))=
      S.point (shell (shellMove g b ⟨j,h⟩)) := by
  let start:=a.cast hk.symm
  let R:=Individual.CyclicPlacement.patch P start
  let u:I:=⟨j,h⟩
  have idx : DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot 10 back j)=(reflection back u).cast hk.symm := by
    apply Fin.ext
    change (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot 10 back j)%P.size=(reflection back u).val
    rw [hk]
    cases back
    · exact Nat.mod_eq_of_lt h
    · change (10-1-j)%10=10-(j+1)
      omega
  change P.vertex (rotateAt start (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot 10 back j)))=_
  rw [idx,show rotateAt start ((reflection back u).cast hk.symm)=_ from rotate M P hk a (reflection back u)]
  rw [S.rim_order]
  exact congrArg (fun x:I=>P.vertex (x.cast hk.symm)) (sync u).symm

include T in
theorem placed (hm:M.diagram.m=30) (hb:M.diagram.B=16) (p:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price) (size:p.ring.k=10) (g:I) (b:Bool) (chosen:Fin 4→Z)
    (word:digits 10 p.ring.code=ordered (DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.word M P T hk S.start S.action) g b)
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
    by_cases h:j<10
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
    Clear k (DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.word M P T hk S.start S.action) := by
  intro p mem size g b chosen word
  apply placed M P T hk S hm hb p size g b chosen word
  intro a back _ spoken d
  exact restriction a back p mem (size.trans hk.symm) spoken d

include T in
theorem caps (hm:M.diagram.m=30) (hb:M.diagram.B=16) (restriction:DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.Restrictions M P T.full) :
    Caps k (DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.word M P T hk S.start S.action) := by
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
  have eq (j:ℕ) (small:j<10) : R.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R (DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.Price.slot p back j))=v (name g b (fun _=>10) j) := by
    rw [name,dite_eq_left small]
    change R.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot p.ring.k back j))=_
    rw [size]
    exact shell_position M P hk S g a b back sync j small
  let corners:Finset Z:={name g b (fun _=>10) p.a,name g b (fun _=>10) p.b,name g b (fun _=>10) p.c}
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
  exact call seen (DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.credit M P T hk k S p.ring.debit debit)

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenPatches
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenSectorExit
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels (R)
open DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger
open scoped BigOperators
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=10)

include T in
theorem impossible (hm:M.diagram.m=30) (hb:M.diagram.B=16) (c:C) (S:DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.Placement M P hk (DiskCovering.N30.Lower.B17.Base16.B16.TenReduced.lift (src c))) : False := by
  obtain ⟨H⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenAnnulusFrame.physical M P T hk S (tri c) (verified c).1 (verified c).2.1
  let s:=DiskCovering.N30.Lower.B17.Base16.B16.TenSectorMount.meter M P hk c S H
  let Ev:=val s
  have remainder:0≤Ev (residue c):=Finset.sum_nonneg (fun u _=>
    mul_nonneg (by exact_mod_cast (verified c).2.2.2.2.1 u) (DiskCovering.N30.Lower.B17.Base16.B16.TenSectorMount.nonneg M P hk c S H u))
  have quoteBound : (∑i:R,(scale c i:ℝ)*Ev (quote c i))≤(fare c:ℝ):=by
    dsimp only [fare];push_cast
    apply Finset.sum_le_sum
    intro i _
    have pos:0≤(scale c i:ℝ):=by exact_mod_cast le_trans (by decide : (0:ℚ)≤1) (le_max_left 1 _)
    have paid:=mul_le_mul_of_nonneg_left (DiskCovering.N30.Lower.B17.Base16.B16.TenSectorMount.scalar M P hk c S H i) pos
    linarith only [paid]
  have pol : (∑j:J,(p c j:ℝ)*Ev (polygon c j))≤0:=Finset.sum_nonpos (fun j _=>
    mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast ((verified c).2.2.1 j).1) (DiskCovering.N30.Lower.B17.Base16.B16.TenSectorMount.polyPaid M P hk c S H j))
  have turnsVal:(∑j:J,(a c j:ℝ)*Ev (turn c j))=(turns c:ℝ)*(2*Real.pi):=by
    dsimp only [Ev,s]
    simp [DiskCovering.N30.Lower.B17.Base16.B16.TenSectorMount.turnPaid,←Finset.sum_mul,turns]
  have lim:(fare c:ℝ)-2*(piFloor (turns c):ℝ)<100000*24.827:=by
    have h:=(Rat.cast_lt (K:=ℝ)).mpr (verified c).2.2.2.2.2
    push_cast at h
    linarith only [h]
  have pi:=pi_lower (turns c)
  have floor:=DiskCovering.N30.Lower.B17.Base16.B16.TenSectorMount.targetPaid M P hk c S H T hm hb
  change 24.827<Ev target at floor
  change 0≤val s (residue c) at remainder
  simp only [residue,minus,plus,times,group,Rat.cast_ofNat] at remainder
  change 0≤(∑i:R,(scale c i:ℝ)*Ev (quote c i))+(∑j:J,(p c j:ℝ)*Ev (polygon c j))-
    (∑j:J,(a c j:ℝ)*Ev (turn c j))-100000*Ev target at remainder
  rw [turnsVal] at remainder
  linarith only [pi,lim,floor,remainder,pol,quoteBound]

include T in
/-- The twenty-six original faces and all four original deep stars exclude
each paid triangulation for every physical boundary support word. -/
theorem survives (hm:M.diagram.m=30) (hb:M.diagram.B=16) (m:Fin 3205) (S:DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.Placement M P hk (DiskCovering.N30.Lower.B17.Base16.B16.TenReduced.lift m)) :
    loc m=0 := by
  by_contra! live
  obtain ⟨c,e⟩:=mounted m (by omega)
  subst m
  exact impossible M P T hk hm hb c S

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenSectorExit
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareBill
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length_vsub_swap)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open ElevenLow.ThreeStep DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue (Z)
open DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels (V R Edge edge embed)
open DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger (A val unit plus minus times group area angle rod pi_lower)
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareLedger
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
def fx (i:R):=H.F ⟨i.val%14,Nat.mod_lt _ (by decide)⟩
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
  obtain ⟨xy,xz,yz⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenFourBill.neq (eq ▸ (H.F i).card)
  have chk:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareLedger.scalar ⟨ref k i,(verified k live).2.2.1 i⟩
  have q:=DiskCovering.N30.Lower.B17.Base16.B16.TenBareTriangle.paid D (r k i) chk (H.F i) (x:=H.v (pt k i 0)) (y:=H.v (pt k i 1)) (z:=H.v (pt k i 2))
    (by rw [eq];simp) (by rw [eq];simp) (by rw [eq];simp) xy xz yz
  simp only [quote,plus,times,area,angle,unit]
  simp only [measuredRod]
  simp only [meter,Sum.elim_inl,Sum.elim_inr,vName,fName]
  dsimp only [rate] at q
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
  obtain ⟨xy,xz,yz⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenFourBill.neq (eq ▸ (H.F i).card)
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

theorem budget (live:0<debit k) : (∑i:Face,DiskCovering.N30.Lower.B16.StarFaceGeometry.area (H.F i) D.rho)≤14*(DiskCovering.N30.Lower.B16.Individual.triangleCap:ℝ)-(debit k:ℝ)/1000:=by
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
  have lim:(fare k:ℝ)-2*(DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.piFloor (turns k):ℝ)≤100000*(14*(DiskCovering.N30.Lower.B16.Individual.triangleCap:ℝ)-(debit k:ℝ)/1000):=by
    have h:=(Rat.cast_le (K:=ℝ)).mpr rep.2.2.2.2
    push_cast at h
    linarith only [h]
  simp only [residue,minus,plus,times,group,Rat.cast_ofNat,tar,turns'] at rem
  linarith only [rem,qb,pol,lim,pi_lower (turns k)]

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareBill
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareMount
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.TwoFanJunctions Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open ElevenLow.ThreeStep
open DiskCovering.N30.Lower.B16.StarFaceGeometry
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped BigOperators

abbrev I := Fin 12
abbrev V := Fin 26
abbrev R := Fin 26
def core (i : R) : Prop := i.val < 14
def rim (i : R) : Prop := 14 ≤ i.val
instance (i : R) : Decidable (core i) := by unfold core; infer_instance
instance (i : R) : Decidable (rim i) := by unfold rim; infer_instance

def cut (even : Bool) : I := if even then 6 else 5
def Count (even : Bool) (A : Finset I) : Prop :=
  if even then A.card=6 else A.card=5 ∨ A.card=7
instance (even : Bool) (A : Finset I) : Decidable (Count even A) := by unfold Count;infer_instance

def Ordered (even : Bool) (A : Finset I) : Prop := ∃ (origin : I) (swap : Bool),
  (∀j : I,origin+j∈A ↔ if swap then (cut even).val≤j.val else j.val<(cut even).val) ∧
  DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.changes A={origin,origin+cut even}
instance (even : Bool) (A : Finset I) : Decidable (Ordered even A) := by unfold Ordered;infer_instance

private theorem orders (even : Bool) : (Finset.univ : Finset I).powerset.checkAll (fun A=>
    decide (DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.arc A → Count even A → Ordered even A))=true := by
  cases even <;> native_decide

abbrev Slot := Fin 2 ⊕ (I ⊕ I)

def slot (i : R) : Slot :=
  if i.val<2 then .inl ⟨i.val%2,Nat.mod_lt _ (by decide)⟩ else if i.val<14 then
    .inr (.inl ⟨(i.val-2)%12,Nat.mod_lt _ (by decide)⟩) else
    .inr (.inr ⟨(i.val-14)%12,Nat.mod_lt _ (by decide)⟩)

def vertex {α : Type*} (shell owner : I→α) (x y : α) (j : V) : α :=
  if h : j.val<12 then shell ⟨j.val,h⟩ else if j=12 then x else if j=13 then y else owner ⟨(j.val-14)%12,Nat.mod_lt _ (by decide)⟩

private theorem core_slots : (Finset.univ.filter core).image slot =
    ({Sum.inl 0,Sum.inl 1}:Finset Slot)∪(Finset.univ.image fun j:I=>(Sum.inr (Sum.inl j):Slot)) := by decide
private theorem rim_slots : (Finset.univ.filter rim).image slot =
    (Finset.univ.image fun j:I=>(Sum.inr (Sum.inr j):Slot)) := by decide

def table (even : Bool) (i : R) : V × V × V :=
  if i.val = 0 then (12, 13, 0)
  else if i.val = 1 then (12, 13, ⟨(cut even).val, by omega⟩)
  else if h : i.val < 14 then
    let j := i.val - 2
    (if j < (cut even).val then 12 else 13, ⟨j, by omega⟩, ⟨(j + 1) % 12, by omega⟩)
  else
    let j := i.val - 14
    (⟨14 + j, by have := i.isLt; omega⟩, ⟨j, by have := i.isLt; omega⟩, ⟨(j + 1) % 12, by omega⟩)

def starX (even : Bool) : Finset R := Finset.univ.filter (fun i : R => i.val < (cut even).val + 2)
def starY (even : Bool) : Finset R := Finset.univ.filter (fun i : R => i.val < 2 ∨ ((cut even).val + 2 ≤ i.val ∧ i.val < 14))
def edge (a b : V) : V × V := if a ≤ b then (a, b) else (b, a)

def uniqueTrue : List DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Row := [
  ⟨-10391, 5452, -10391, 5451, 0, 0, 3, 72⟩,
  ⟨-10391, 1417, 0, -330, 0, -5451, 96, 159⟩,
  ⟨-10391, 2098, 0, 162, 0, 330, 541498, 541553⟩,
  ⟨-10391, 1877, 0, 0, 0, -162, 474602, 474656⟩,
  ⟨-10391, 1877, 0, -162, 0, 0, 474602, 474656⟩,
  ⟨-10391, 2098, 0, 330, 0, 162, 541498, 541553⟩,
  ⟨-10391, 1417, 0, -5451, 0, -330, 96, 159⟩,
  ⟨-10391, 1417, 0, -331, 0, -5452, 2, 65⟩,
  ⟨-10391, 2096, 0, 162, 0, 331, 541496, 541551⟩,
  ⟨-10391, 1875, 0, 0, 0, -162, 474512, 474566⟩,
  ⟨-10391, 1875, 0, -162, 0, 0, 474512, 474566⟩,
  ⟨-10391, 2096, 0, 331, 0, 162, 541496, 541551⟩,
  ⟨-10391, 1417, 0, -5452, 0, -331, 2, 65⟩,
  ⟨-6400, -1417, 0, 0, 0, 0, 634596, 634649⟩,
  ⟨-6400, -2098, 0, 0, 0, 0, 603296, 603350⟩,
  ⟨-6400, -1877, 0, 0, 0, 0, 613263, 613317⟩,
  ⟨-6400, -2096, 0, 0, 0, 0, 603386, 603440⟩,
  ⟨-6400, -1875, 0, 0, 0, 0, 613353, 613407⟩
]
def idxTrue : List ℕ := [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 15, 14, 13, 13, 16, 17, 17, 16, 13]

def uniqueFalse : List DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Row := [
  ⟨-5827, 3798, -15120, 7589, 0, -185, 35861, 36140⟩,
  ⟨-5827, 3798, -15120, 7589, 0, 185, 69255, 69534⟩,
  ⟨-5827, -368, 0, -1942, 0, -7589, 1961, 2229⟩,
  ⟨-5827, 938, 0, 1389, 0, 1942, 1082656, 1082886⟩,
  ⟨-5827, 147, 0, -1389, 0, -1389, 530317, 530538⟩,
  ⟨-5827, 938, 0, 1942, 0, 1389, 1082656, 1082886⟩,
  ⟨-5827, -368, 0, -7589, 0, -1942, 1961, 2229⟩,
  ⟨-15120, 4553, 0, 576, 0, -3798, 1852, 2113⟩,
  ⟨-15120, 4553, 0, -1693, 0, -576, 68967, 69214⟩,
  ⟨-15120, 5919, 0, 219, 0, 1693, 494964, 495218⟩,
  ⟨-15120, 4553, 0, 1174, 0, -219, 358257, 358498⟩,
  ⟨-15120, 4553, 0, -750, 0, -1174, 98810, 99055⟩,
  ⟨-15120, 4553, 0, -576, 0, 750, 287782, 288023⟩,
  ⟨-15120, 4553, 0, -3798, 0, 576, 1852, 2113⟩,
  ⟨-5000, 368, 0, 0, 0, 0, 843611, 843815⟩,
  ⟨-5000, -938, 0, 0, 0, 0, 769770, 769978⟩,
  ⟨-5000, -147, 0, 0, 0, 0, 813833, 814035⟩,
  ⟨-5000, -4553, 0, 0, 0, 0, 597942, 598174⟩,
  ⟨-5000, -5919, 0, 0, 0, 0, 545128, 545369⟩
]
def idxFalse : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 15, 14, 17, 17, 18, 17, 17, 17, 17]

def defaultRow : DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Row := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def rowFor (even : Bool) (i : R) : DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Row :=
  if even then uniqueTrue.getD (idxTrue.getD i.val 0) defaultRow
  else uniqueFalse.getD (idxFalse.getD i.val 0) defaultRow

def ticks384 (i : ℕ) : DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Bounds :=
  let t := (i : ℚ) / 384
  let s := DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds t
  let c := DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds t
  ⟨⌈1000000 * s.2⌉, ⌊1000000 * c.1⌋, ⌈1000000 * c.2⌉, ⌊3141592 * t⌋, ⌈3141593 * t⌉⟩

@[noinline] def table384 : Vector DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Bounds 385 := Vector.ofFn (fun i => ticks384 i.val)
def read384 (i : ℕ) : DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Bounds :=
  if h : i < 385 then table384.get ⟨i, h⟩ else ticks384 i

def grid384 (w u v k l m cap : ℤ) : Bool :=
  decide (∀ i j : Fin 385, i.val + j.val ≤ 384 →
    DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.charge w k (read384 i.val) +
      DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.charge u l (read384 j.val) +
      DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.charge v m (read384 (384 - i.val - j.val)) ≤ cap)

def check384 (r : DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Row) : Bool :=
  decide ((r.wx : ℚ) ≤ 0 ∧ (r.wy : ℚ) ≤ 0 ∧ (r.wz : ℚ) ≤ 0 ∧ 0 ≤ (r.raw : ℚ) ∧
    (r.raw : ℚ) / 1000000 +
      (3 + |(r.kx : ℚ) / 10000| + |(r.ky : ℚ) / 10000| + |(r.kz : ℚ) / 10000|) *
        ((3141593 : ℚ) / 1000000 / 384) ^ 2 / 4 ≤ (r.fare : ℚ) / 1000000) &&
  grid384 r.wx r.wy r.wz r.kx r.ky r.kz (20000 * r.raw)

private theorem rows_checked :
    uniqueTrue.all check384 = true ∧
    uniqueFalse.all DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.check = true := by native_decide

private theorem row_mem (even : Bool) :
    ∀ i : R, rowFor even i ∈ (if even then uniqueTrue else uniqueFalse) := by
  cases even <;> decide

private theorem row_ok_true (i : R) : check384 (rowFor true i) = true :=
  List.all_eq_true.mp rows_checked.1 _ (by simpa only [ite_true] using row_mem true i)

private theorem row_ok_false (i : R) : DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.check (rowFor false i) = true :=
  List.all_eq_true.mp rows_checked.2 _ (by simpa only [Bool.false_eq_true, ite_false] using row_mem false i)

def faceMass4 (_even : Bool) (_i : R) : ℤ := 4
def faceMass (_even : Bool) (_i : R) : ℚ := 1
def xRate10000 (even : Bool) : ℤ := if even then -10391 else -5827
def yRate10000 (even : Bool) : ℤ := if even then -10391 else -15120
def rimRate10000 (even : Bool) : ℤ := if even then -6400 else -5000
def xRate (even : Bool) : ℚ := (xRate10000 even : ℚ) / 10000
def yRate (even : Bool) : ℚ := (yRate10000 even : ℚ) / 10000
def rimRate (even : Bool) : ℚ := (rimRate10000 even : ℚ) / 10000

def edgeResidue (even : Bool) (e : V × V) : ℚ :=
  ∑ i : R,
    let t := table even i
    let r := rowFor even i
    ((1 : ℚ) / 40000) *
      ((if edge t.2.2 t.2.1 = e then (r.kx : ℚ) else 0) +
       (if edge t.1 t.2.2 = e then (r.ky : ℚ) else 0) +
       (if edge t.2.1 t.1 = e then (r.kz : ℚ) else 0))

def totalFare (even : Bool) : ℚ :=
  (∑ i : R, ((rowFor even i).fare : ℚ) / 1000000) -
    (xRate even + yRate even) * 2 * (3141593 / 1000000)

private theorem edges_nonneg (even : Bool) :
    ∀ e : V × V, 0 ≤ edgeResidue even e := by
  cases even <;> native_decide

private theorem bound_true : totalFare true < 2453 / 100 := by native_decide
private theorem bound_false : totalFare false < 2562 / 100 := by native_decide

private theorem row_wz (even : Bool) :
    ∀ i : R, (rowFor even i).wz = 0 := by cases even <;> decide
private theorem row_wy4 (even : Bool) :
    ∀ i : R, faceMass4 even i * (rowFor even i).wy = if i.val < 2 then 4 * yRate10000 even else 0 := by
  cases even <;> decide
private theorem row_wx4 (even : Bool) :
    ∀ i : R, faceMass4 even i * (rowFor even i).wx =
      if i.val < (cut even).val + 2 then 4 * xRate10000 even else if i.val < 14 then 4 * yRate10000 even else 4 * rimRate10000 even := by
  cases even <;> decide

private theorem tab_x_fst (even : Bool) :
    ∀ i : R, i ∈ starX even → (table even i).1 = 12 := by
  cases even <;> decide
private theorem tab_y_lt2 (even : Bool) :
    ∀ i : R, i.val < 2 → (table even i).2.1 = 13 := by
  cases even <;> decide
private theorem tab_y_rest (even : Bool) :
    ∀ i : R, (cut even).val + 2 ≤ i.val ∧ i.val < 14 → (table even i).1 = 13 := by
  cases even <;> decide
private theorem tab_x_iff (even : Bool) :
    ∀ i : R, core i → ((12 = (table even i).1 ∨ 12 = (table even i).2.1 ∨ 12 = (table even i).2.2) ↔ i ∈ starX even) := by
  cases even <;> decide
private theorem tab_y_iff (even : Bool) :
    ∀ i : R, core i → ((13 = (table even i).1 ∨ 13 = (table even i).2.1 ∨ 13 = (table even i).2.2) ↔ i ∈ starY even) := by
  cases even <;> decide
private theorem rim_disjoint_x (even : Bool) :
    ∀ i : R, rim i → i ∉ starX even ∧ i ∉ starY even ∧ ¬ i.val < 2 ∧ ¬ i.val < (cut even).val + 2 := by
  cases even <;> decide

noncomputable section

private theorem read384_eq {i : ℕ} (hi : i ≤ 384) : read384 i = ticks384 i := by
  simp only [read384, show i < 385 by omega, dite_true, table384, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn]

private theorem up384 (t : ℚ) : (t : ℝ) ≤ (⌈t⌉ : ℤ) := by exact_mod_cast Int.le_ceil t
private theorem down384 (t : ℚ) : ((⌊t⌋ : ℤ) : ℝ) ≤ t := by exact_mod_cast Int.floor_le t

private theorem encloses384 {i : ℕ} (hi : i ≤ 384) :
    let B := read384 i; let a := DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.node 384 i
    1000000 * Real.sin (2 * a) ≤ B.sHi ∧ (B.cLo : ℝ) ≤ 1000000 * Real.cos (2 * a) ∧
    1000000 * Real.cos (2 * a) ≤ B.cHi ∧ (B.aLo : ℝ) ≤ 1000000 * a ∧ 1000000 * a ≤ B.aHi := by
  rw [read384_eq hi]
  let t : ℚ := (i : ℚ) / 384
  have h0 : 0 ≤ t := by dsimp only [t]; positivity
  have h1 : t ≤ 1 := (div_le_one (by norm_num : (0 : ℚ) < 384)).mpr (by exact_mod_cast hi)
  have arg : 2 * Real.pi * (t : ℝ) = 2 * DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.node 384 i := by
    dsimp only [t, DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.node]; push_cast; ring
  have c := DiskCovering.Exact.Interval.RationalTrig.cosTurn_enclosed t ⟨h0, h1⟩
  have s := DiskCovering.Exact.Interval.RationalTrig.sinTurn_enclosed t ⟨h0, h1⟩
  rw [arg] at c s
  have hiS := up384 (1000000 * (DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds t).2)
  have loC := down384 (1000000 * (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds t).1)
  have hiC := up384 (1000000 * (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds t).2)
  have loA := down384 (3141592 * t); have hiA := up384 (3141593 * t)
  push_cast at hiS loC hiC loA hiA
  have tr : 0 ≤ (t : ℝ) := Rat.cast_nonneg.mpr h0
  have low := mul_le_mul_of_nonneg_right Real.pi_gt_d6.le tr
  have high := mul_le_mul_of_nonneg_right Real.pi_lt_d6.le tr
  change 1000000 * Real.sin (2 * DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.node 384 i) ≤ _ ∧ _ ≤ 1000000 * Real.cos (2 * DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.node 384 i) ∧
    1000000 * Real.cos (2 * DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.node 384 i) ≤ _ ∧ _ ≤ 1000000 * DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.node 384 i ∧ 1000000 * DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.node 384 i ≤ _
  exact ⟨le_trans (mul_le_mul_of_nonneg_left s.2 (by norm_num : (0 : ℝ) ≤ 1000000)) hiS,
    loC.trans (mul_le_mul_of_nonneg_left c.1 (by norm_num)),
    (mul_le_mul_of_nonneg_left c.2 (by norm_num : (0 : ℝ) ≤ 1000000)).trans hiC,
    by change ((⌊3141592 * t⌋ : ℤ) : ℝ) ≤ 1000000 * DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.node 384 i; linarith only [loA, low, arg],
    by change 1000000 * DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.node 384 i ≤ ((⌈3141593 * t⌉ : ℤ) : ℝ); linarith only [hiA, high, arg]⟩

private theorem tick_price384 (w k : ℤ) {i : ℕ} (hi : i ≤ 384) :
    DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.part (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate w) (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate k) (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.node 384 i) ≤
      DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.money (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.charge w k (read384 i)) := by
  obtain ⟨S, L, H, A, B⟩ := encloses384 hi
  have priced {lo hi a : ℝ} (c : ℝ) (l : lo ≤ a) (h : a ≤ hi) : c * a ≤ max (c * hi) (c * lo) := by
    rcases le_total 0 c with pos | neg
    · exact (mul_le_mul_of_nonneg_left h pos).trans (le_max_left _ _)
    · exact (mul_le_mul_of_nonpos_left l neg).trans (le_max_right _ _)
  have q := priced (w : ℝ) A B
  have r := priced (k : ℝ) (sub_le_sub_left H 1000000) (sub_le_sub_left L 1000000)
  dsimp only [DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.part, DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate, DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.money, DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.charge]
  push_cast; linarith only [q, r, S]

private theorem grid384_sound {w u v k l m cap : ℤ} (ok : grid384 w u v k l m cap = true)
    {i j h : ℕ} (total : i + j + h = 384) :
    DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.part (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate w) (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate k) (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.node 384 i) +
      DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.part (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate u) (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate l) (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.node 384 j) +
      DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.part (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate v) (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate m) (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.node 384 h) ≤
      DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.money cap := by
  have hi385 : i < 385 := by omega
  have hj385 : j < 385 := by omega
  have hij384 : i + j ≤ 384 := by omega
  have hsub : 384 - i - j = h := by omega
  unfold grid384 at ok
  have check := (of_decide_eq_true ok) ⟨i, hi385⟩ ⟨j, hj385⟩ hij384
  clear ok
  change DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.charge w k (read384 i) + DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.charge u l (read384 j) +
    DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.charge v m (read384 (384 - i - j)) ≤ cap at check
  rw [hsub] at check
  have upper : ((DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.charge w k (read384 i) : ℤ) : ℝ) +
      ((DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.charge u l (read384 j) : ℤ) : ℝ) +
      ((DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.charge v m (read384 h) : ℤ) : ℝ) ≤ cap := by exact_mod_cast check
  have a := tick_price384 w k (i := i) (by omega)
  have b := tick_price384 u l (i := j) (by omega)
  have c := tick_price384 v m (i := h) (by omega)
  dsimp only [DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.money] at a b c ⊢
  linarith only [upper, a, b, c]

private theorem paid384 {n : ℕ} {b : ℝ} (D : RadialStrictVoronoiCover n b) (hU : D.rho < upperRadius)
    (r : DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Row) (ok : check384 r = true)
    (f : D.Face) {x y z : Fin D.m} (xf : x ∈ f.val) (yf : y ∈ f.val) (zf : z ∈ f.val)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    area f upperRadius + DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate r.wx * angleAt x f + DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate r.wy * angleAt y f +
      DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate r.wz * angleAt z f +
      (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate r.kx * DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D z y +
        DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate r.ky * DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D x z +
        DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate r.kz * DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D y x) / 4 ≤ (r.fare : ℝ) / 1000000 := by
  obtain ⟨a, g⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hwx, hwy, hwz, hraw, hest⟩ := of_decide_eq_true a
  have scale : DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.money (20000 * r.raw) = (r.raw : ℝ) / 1000000 := by
    dsimp only [DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.money]; push_cast; ring
  have hnonpos : max (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate r.wx) (max (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate r.wy) (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate r.wz)) ≤ 0 := by
    dsimp only [DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate]
    refine max_le (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hwx) (by norm_num))
      (max_le (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hwy) (by norm_num))
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hwz) (by norm_num)))
  have hraw_nn : (0 : ℝ) ≤ (r.raw : ℝ) / 1000000 :=
    div_nonneg (by exact_mod_cast hraw) (by norm_num)
  have zero : max (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate r.wx) (max (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate r.wy) (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate r.wz)) * Real.pi ≤
      DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.money (20000 * r.raw) := by
    rw [scale]
    exact (mul_nonpos_of_nonpos_of_nonneg hnonpos Real.pi_pos.le).trans hraw_nn
  have e : 0 ≤ DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.error 384 (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate r.kx) (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate r.ky) (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate r.kz) := by
    dsimp only [DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.error]; positivity
  have S := DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.face_price D hU f xf yf zf xy xz yz 384 (by decide) _ _ _ _ _ _ _
    (zero.trans (le_add_of_nonneg_right e)) (fun i j h eq => grid384_sound g eq)
  rw [scale] at S
  have T : DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.error 384 (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate r.kx) (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate r.ky) (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate r.kz) ≤
      ((3 + |(r.kx : ℚ) / 10000| + |(r.ky : ℚ) / 10000| + |(r.kz : ℚ) / 10000|) *
        ((3141593 : ℚ) / 1000000 / 384) ^ 2 / 4 : ℝ) := by
    let K := (3 + |DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate r.kx| + |DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate r.ky| + |DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate r.kz|) / 4
    have p : 0 ≤ K := by dsimp only [K]; positivity
    have pi : (Real.pi / 384) ^ 2 ≤ ((3141593 : ℝ) / 1000000 / 384) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith only [Real.pi_lt_d6]) (by norm_num)) 2
    have v := mul_le_mul_of_nonneg_left pi p
    dsimp only [K, DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.error, DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate] at v ⊢
    push_cast at v ⊢; linarith only [v]
  have B : (r.raw : ℝ) / 1000000 +
      ((3 + |(r.kx : ℚ) / 10000| + |(r.ky : ℚ) / 10000| + |(r.kz : ℚ) / 10000|) *
        ((3141593 : ℚ) / 1000000 / 384) ^ 2 / 4 : ℝ) ≤ (r.fare : ℝ) / 1000000 := by
    exact_mod_cast hest
  linarith only [S, T, B]

private theorem row_paid {n : ℕ} {b : ℝ} (D : RadialStrictVoronoiCover n b) (hU : D.rho < upperRadius)
    (even : Bool) (i : R) (f : D.Face) {x y z : Fin D.m} (xf : x ∈ f.val) (yf : y ∈ f.val) (zf : z ∈ f.val)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    area f upperRadius + DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).wx * angleAt x f +
      DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).wy * angleAt y f +
      DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).wz * angleAt z f +
      (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).kx * DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D z y +
        DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).ky * DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D x z +
        DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).kz * DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D y x) / 4 ≤
      ((rowFor even i).fare : ℝ) / 1000000 := by
  cases even
  · exact DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.paid D hU (rowFor false i) (row_ok_false i) f xf yf zf xy xz yz
  · exact paid384 D hU (rowFor true i) (row_ok_true i) f xf yf zf xy xz yz

structure Frame (even : Bool) {n : ℕ} {ρ : ℝ} (D : RadialStrictVoronoiCover n ρ) where
  v : V → Fin D.m
  F : R ↪ D.Face
  tags : ∀ i : R, (F i).val = {v (table even i).1, v (table even i).2.1, v (table even i).2.2}
  nameX : ∀ j : V, v j = v 12 ↔ j = 12
  nameY : ∀ j : V, v j = v 13 ↔ j = 13
  deepX : v 12 ∈ deepSites D.center
  deepY : v 13 ∈ deepSites D.center
  central : (Finset.univ.filter core).image F = layer D (Q D) 3
  collar : (Finset.univ.filter rim).image F = layer D (Q D) 2
  rim_sector : ∀ i : R, rim i → sector D (Finset.univ \ Q D) (F i) = angleAt (v (table even i).1) (F i)

variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk : P.size=12)
variable (S : Spine M.diagram (originalBlock M.root)) (C : DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.Chart M P hk S)

include T in
theorem frame (even : Bool) (_hm : M.diagram.m=30) (_hb : M.diagram.B=16) (counts : Count even C.slots) :
    Nonempty (Frame even M.diagram) := by
  have ok:=of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp (orders even) C.slots (Finset.mem_powerset.mpr (Finset.subset_univ _)))
  obtain ⟨o,b,rot,changes⟩:=ok C.cyclic counts
  let x:=if b then S.y else S.x
  let y:=if b then S.x else S.y
  have xy : x≠y := by cases e:b <;> simp [x,y,e,S.xy,S.xy.symm]
  have xd : x∈deepSites M.diagram.center := by cases hb:b <;> simp [x,hb,S.deep]
  have yd : y∈deepSites M.diagram.center := by cases hb:b <;> simp [y,hb,S.deep]
  let id:=fun i:I=>(o+i).cast hk.symm
  let sh:=fun j:I=>P.vertex (id j)
  let own:=fun j:I=>P.support (id j)
  let inn:=fun j:I=>P.insideFace (id j)
  let out:=fun j:I=>P.outsideFace (id j)
  have id_on : Function.Bijective id := by
    constructor
    · intro i j e
      exact add_left_cancel (Fin.ext (by simpa only [id,Fin.val_cast] using congrArg Fin.val e))
    · intro j
      refine ⟨j.cast hk-o,?_⟩
      dsimp only [id]
      rw [show o+(j.cast hk-o)=j.cast hk by abel]; ext; rfl
  have step (j : I) : finRotate P.size (id j)=id (j+1) := by
    have e : o+(j+1)=(o+j)+1 := (add_assoc o j 1).symm
    apply Fin.ext
    simp only [id,e,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,Fin.val_add,Fin.val_one,hk]
  have real (j : I) : (inn j).val={if j.val<(cut even).val then x else y,sh j,sh (j+1)} := by
    have Eq:=C.labels (o+j)
    have col:=rot j
    change (inn j).val={sh j,P.vertex ((o+j+1).cast hk.symm),if o+j∈C.slots then S.x else S.y} at Eq
    rw [add_assoc] at Eq
    change (inn j).val = {sh j, sh (j + 1), if o + j ∈ C.slots then S.x else S.y} at Eq
    rw [Eq]
    by_cases low : j.val<(cut even).val
    · have hl : ¬(cut even).val ≤ j.val := by omega
      cases s:b <;>
        (simp [s,low,hl] at col
         simp only [x,y,s,col,low,ite_true,ite_false,Bool.false_eq_true]
         ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
    · have hl : (cut even).val ≤ j.val := by omega
      cases s:b <;>
        (simp [s,low,hl] at col
         simp only [x,y,s,col,low,ite_true,ite_false,Bool.false_eq_true]
         ext u; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
  have extFaces (j : I) : (out j).val={own j,sh j,sh (j+1)} := by
    rw [show (out j).val=_ from P.outside_vertices (id j),step]
    ext u; simp only [sh,own,Finset.mem_insert,Finset.mem_singleton]; tauto
  have ports : ({sh 0,sh (cut even)}:Finset _ )={S.z,S.w} := by
    have e:=C.switches
    rw [changes,Finset.image_insert,Finset.image_singleton] at e
    simpa only [sh,id,DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.shell,add_zero] using e
  have fne : sh 0≠sh (cut even) := (P.vertex.injective.comp id_on.1).ne (by cases even <;> decide)
  have flipPorts : (sh 0=S.z ∧ sh (cut even)=S.w) ∨ (sh 0=S.w ∧ sh (cut even)=S.z) := by
    have one : sh 0∈({S.z,S.w}:Finset _) := ports ▸ (by simp)
    have two : sh (cut even)∈({S.z,S.w}:Finset _) := ports ▸ (by simp)
    simp only [Finset.mem_insert,Finset.mem_singleton] at one two
    rcases one with a|a <;> rcases two with c|c <;> first | exact (fne (a.trans c.symm)).elim | exact Or.inl ⟨a,c⟩ | exact Or.inr ⟨a,c⟩
  let a:=if sh 0=S.z then S.leftFace else S.rightFace
  let c:=if sh 0=S.z then S.rightFace else S.leftFace
  have portTags :
      a.val={x,y,sh 0} ∧ c.val={x,y,sh (cut even)} ∧ ({a,c}:Finset _)={S.leftFace,S.rightFace} := by
    rcases flipPorts with ⟨z,w⟩|⟨w,z⟩
    · have ha : a = S.leftFace := by simp only [a, z, ite_true]
      have hc : c = S.rightFace := by simp only [c, z, ite_true]
      cases e : b
      · have hx : x = S.x := by simp only [x, e, Bool.false_eq_true, ite_false]
        have hy : y = S.y := by simp only [y, e, Bool.false_eq_true, ite_false]
        rw [ha, hc, hx, hy, z, w, S.left_labels, S.right_labels]
        exact ⟨rfl, rfl, rfl⟩
      · have hx : x = S.y := by simp only [x, e, ite_true]
        have hy : y = S.x := by simp only [y, e, ite_true]
        rw [ha, hc, hx, hy, z, w, S.left_labels, S.right_labels]
        exact ⟨Finset.insert_comm _ _ _, Finset.insert_comm _ _ _, rfl⟩
    · have ne : sh 0≠S.z := fun e=>S.zw (e.symm.trans w)
      have ha : a = S.rightFace := by simp only [a, ne, ite_false]
      have hc : c = S.leftFace := by simp only [c, ne, ite_false]
      cases e : b
      · have hx : x = S.x := by simp only [x, e, Bool.false_eq_true, ite_false]
        have hy : y = S.y := by simp only [y, e, Bool.false_eq_true, ite_false]
        rw [ha, hc, hx, hy, w, z, S.left_labels, S.right_labels]
        exact ⟨rfl, rfl, Finset.pair_comm _ _⟩
      · have hx : x = S.y := by simp only [x, e, ite_true]
        have hy : y = S.x := by simp only [y, e, ite_true]
        rw [ha, hc, hx, hy, w, z, S.left_labels, S.right_labels]
        exact ⟨Finset.insert_comm _ _ _, Finset.insert_comm _ _ _, Finset.pair_comm _ _⟩
  let v:=vertex sh own x y
  let pick : Slot→M.diagram.Face := Sum.elim (fun i : Fin 2=>if i=0 then a else c) (Sum.elim inn out)
  let F:=pick ∘ slot
  have present (i:R) : (F i).val={v (table even i).1,v (table even i).2.1,v (table even i).2.2} := by
    by_cases h0 : i.val=0
    · have hs : slot i=.inl 0 := by simp [slot,h0]
      simp only [F,Function.comp_apply,hs,pick,Sum.elim_inl,ite_true,table,h0,v,vertex]
      exact portTags.1
    · by_cases h1 : i.val=1
      · have hs : slot i=.inl 1 := by simp [slot,h1]
        have hn1 : (1:Fin 2)≠0 := by decide
        have heq : v ⟨(cut even).val, by have := (cut even).isLt; omega⟩ = sh (cut even) := by
          simp [v,vertex,(cut even).isLt]
        simp only [F,Function.comp_apply,hs,pick,Sum.elim_inl,hn1,ite_false,table,h1,ite_true]
        change _ = {v 12,v 13,v ⟨(cut even).val, by have := (cut even).isLt; omega⟩}
        rw [show v 12=x by simp [v,vertex],show v 13=y by simp [v,vertex],heq]
        exact portTags.2.1
      · by_cases h14 : i.val<14
        · let j : I := ⟨i.val-2,by omega⟩
          have hs : slot i=.inr (.inl j) := by
            unfold slot; split_ifs <;>
              first | omega | exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by simp [j]; omega))
          have hj12 : (⟨(j.val+1)%12,Nat.mod_lt _ (by decide)⟩ : I) = j+1 := by
            ext; simp [Fin.val_add]
          simp only [F,Function.comp_apply,hs,pick,Sum.elim_inr,Sum.elim_inl,table,h0,h1,h14,dite_true,ite_false]
          rw [real j]
          have h12 : (j.val)<12 := j.isLt
          have h12' : (j.val+1)%12<12 := Nat.mod_lt _ (by decide)
          have eq1 : v (if j.val<(cut even).val then 12 else 13) = if j.val<(cut even).val then x else y := by
            split_ifs <;> simp [v,vertex]
          have eq2 : v ⟨j.val,by omega⟩ = sh j := by simp [v,vertex,h12,j]
          have eq3 : v ⟨(j.val+1)%12,by omega⟩ = sh (j+1) := by
            simp only [v,vertex,h12',dite_true]; exact congrArg sh hj12
          rw [eq1,eq2,eq3]
        · let j : I := ⟨i.val-14,by have := i.isLt; omega⟩
          have hs : slot i=.inr (.inr j) := by
            unfold slot; split_ifs <;>
              first | omega | exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by simp [j]; omega))
          have hj12 : (⟨(j.val+1)%12,Nat.mod_lt _ (by decide)⟩ : I) = j+1 := by
            ext; simp [Fin.val_add]
          simp only [F,Function.comp_apply,hs,pick,Sum.elim_inr,table,h0,h1,h14,dite_false,ite_false]
          rw [extFaces j]
          have h12 : j.val<12 := j.isLt
          have h12' : (j.val+1)%12<12 := Nat.mod_lt _ (by decide)
          have hnot : ¬(14+j.val<12) := by omega
          have hn12 : (⟨14+j.val,by have := i.isLt; omega⟩ : V) ≠ 12 := by intro h; have := congrArg Fin.val h; simp at this; omega
          have hn13 : (⟨14+j.val,by have := i.isLt; omega⟩ : V) ≠ 13 := by intro h; have := congrArg Fin.val h; simp at this; omega
          have eq1 : v ⟨14+j.val,by have := i.isLt; omega⟩ = own j := by
            dsimp only [v, vertex]
            simp only [hnot, hn12, hn13, dite_false, ite_false]
            exact congrArg own (Fin.ext (by change (14+j.val-14)%12=j.val; omega))
          have eq2 : v ⟨j.val,by omega⟩ = sh j := by simp [v,vertex,h12,j]
          have eq3 : v ⟨(j.val+1)%12,by omega⟩ = sh (j+1) := by
            simp only [v,vertex,h12',dite_true]; exact congrArg sh hj12
          rw [eq1,eq2,eq3]
  have innAll : Finset.univ.image inn=Finset.univ.image (DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.inner M P hk) := by
    ext f
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,e⟩;exact ⟨o+j,e⟩
    · rintro ⟨j,e⟩;refine ⟨j-o,?_⟩
      simpa only [inn,id,DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.inner,show o+(j-o)=j by abel] using e
  have sizeCore : (layer M.diagram (Q M.diagram) 3).card=14 := by
    have cnt:=T.marked.shape.faces
    have census:=T.marked.shape.partition
    have part:=T.partition
    rw [←DiskCovering.N30.Lower.B16.Individual.RimFlux.count_eq M.diagram] at cnt
    have eq : layer M.diagram (Q M.diagram) 3=faces M.diagram.center (originalBlock M.root) := by
      ext f;simp only [core_iff,faces,Finset.mem_filter,Finset.mem_univ,true_and,T.full]
    rw [eq];omega
  have central : (Finset.univ.filter core).image F=layer M.diagram (Q M.diagram) 3 := by
    rw [show layer M.diagram (Q M.diagram) 3=faces M.diagram.center (originalBlock M.root) by ext f;simp only [core_iff,faces,Finset.mem_filter,Finset.mem_univ,true_and,T.full],
      C.allFaces,show (Finset.univ.filter core).image F=((Finset.univ.filter core).image slot).image pick from Finset.image_image.symm,
      core_slots,Finset.image_union,Finset.image_insert,Finset.image_singleton,Finset.image_image]
    change {a,c}∪Finset.univ.image inn=_
    rw [portTags.2.2,innAll]
    ext f;simp
  have outAll : Finset.univ.image out=Finset.univ.image P.outsideFace := by
    ext f
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    exact ⟨fun ⟨j,e⟩=>⟨id j,e⟩,fun ⟨k,e⟩=>by obtain ⟨j,rfl⟩:=id_on.2 k;exact ⟨j,e⟩⟩
  have collar : (Finset.univ.filter rim).image F=layer M.diagram (Q M.diagram) 2 := by
    rw [show (Finset.univ.filter rim).image F=((Finset.univ.filter rim).image slot).image pick from Finset.image_image.symm,
      rim_slots,Finset.image_image]
    change Finset.univ.image out=_
    rw [outAll]
    ext f
    simp only [Finset.mem_image,Finset.mem_univ,true_and,layer,Finset.mem_filter]
    dsimp only [Q]
    rw [←T.full,two_iff_rim M P T.full f]
    simp [eq_comm]
  have countCollar : (layer M.diagram (Q M.diagram) 2).card=12 := by
    change (Finset.univ.filter (fun f : M.diagram.Face=>(f.val∩interiorSites M.diagram.center).card=2)).card=12
    rw [←T.full,two_count M P T.full,hk]
  have allRows : Finset.univ.image F=layer M.diagram (Q M.diagram) 3∪layer M.diagram (Q M.diagram) 2 := by
    rw [←central,←collar,←Finset.image_union,
      show (Finset.univ.filter core)∪(Finset.univ.filter rim)=(Finset.univ:Finset R) by decide]
  have total : (Finset.univ.image F).card=26 := by
    rw [allRows,Finset.card_union_of_disjoint (by
      apply Finset.disjoint_left.mpr;intro f hf hg
      have left:=(Finset.mem_filter.mp hf).2;have right:=(Finset.mem_filter.mp hg).2;omega),sizeCore,countCollar]
  have inj : Function.Injective F := by
    have card : (Finset.univ.image F).card=(Finset.univ:Finset R).card := by simpa using total
    intro i j eq
    exact (Finset.card_image_iff.mp card) (Finset.mem_univ i) (Finset.mem_univ j) eq
  have sep (z : Fin M.diagram.m) (zd : z∈deepSites M.diagram.center) (i:I) : sh i≠z ∧ own i≠z := by
    refine ⟨fun e=>(Finset.mem_sdiff.mp zd).2 (e ▸ (Finset.mem_inter.mp (P.vertex_mem (id i))).2),?_⟩
    exact fun e=>mem_interiorSites.mp (Finset.mem_sdiff.mp zd).1 (e ▸ P.support_outer (id i))
  have nameX (j:V) : v j=x ↔ j=12 := by
    dsimp only [v,vertex]
    split_ifs with h1 h2 h3
    · exact ⟨fun e=>((sep x xd _).1 e).elim,fun e=>by subst e;exact absurd h1 (by decide)⟩
    · simp [h2]
    · exact ⟨fun e=>(xy.symm e).elim,fun e=>by subst e;exact (h2 rfl).elim⟩
    · exact ⟨fun e=>((sep x xd _).2 e).elim,fun e=>by subst e;exact (h2 rfl).elim⟩
  have nameY (j:V) : v j=y ↔ j=13 := by
    dsimp only [v,vertex]
    split_ifs with h1 h2 h3
    · exact ⟨fun e=>((sep y yd _).1 e).elim,fun e=>by subst e;exact absurd h1 (by decide)⟩
    · exact ⟨fun e=>(xy e).elim,fun e=>by subst e;exact absurd h2 (by decide)⟩
    · simp [h3]
    · exact ⟨fun e=>((sep y yd _).2 e).elim,fun e=>by subst e;exact (h3 rfl).elim⟩
  have eqX : v 12=x := by simp [v,vertex]
  have eqY : v 13=y := by simp [v,vertex]
  refine ⟨⟨v,⟨F,inj⟩,present,(by rw [eqX];exact nameX),(by rw [eqY];exact nameY),(by rw [eqX];exact xd),(by rw [eqY];exact yd),central,collar,?_⟩⟩
  intro i row
  have owner (j:I) : sector M.diagram (Finset.univ\Q M.diagram) (out j)=angleAt (own j) (out j) := by
    rw [sector_on,extFaces]
    have shIn (t:I) : sh t∈Q M.diagram := by dsimp only [Q];rw [←T.full];exact (Finset.mem_inter.mp (P.vertex_mem (id t))).1
    have oOut : own j∉Q M.diagram := fun h=>mem_interiorSites.mp h (P.support_outer _)
    have only : ({own j,sh j,sh (j+1)}:Finset _)∩(Finset.univ\Q M.diagram)={own j} := by
      ext u;simp only [Finset.mem_inter,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨e|e|e,k⟩
        · exact e
        · exact (k (e.symm ▸ shIn j)).elim
        · exact (k (e.symm ▸ shIn (j+1))).elim
      · rintro rfl;exact ⟨Or.inl rfl,oOut⟩
    rw [only,Finset.sum_singleton]
  have h14 : 14 ≤ i.val := row
  let j : I := ⟨i.val-14,by have := i.isLt; omega⟩
  have hs : slot i=.inr (.inr j) := by
    unfold slot; split_ifs <;>
      first | omega | exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by simp [j]; omega))
  have hnot0 : i.val ≠ 0 := by omega
  have hnot1 : i.val ≠ 1 := by omega
  have hnot14 : ¬(i.val < 14) := by omega
  have hnot12 : ¬((⟨14+j.val, by have := i.isLt; omega⟩ : V).val < 12) := by simp; omega
  have hn12 : (⟨14+j.val,by have := i.isLt; omega⟩ : V) ≠ 12 := by intro h; have := congrArg Fin.val h; simp at this; omega
  have hn13 : (⟨14+j.val,by have := i.isLt; omega⟩ : V) ≠ 13 := by intro h; have := congrArg Fin.val h; simp at this; omega
  have ht1 : (table even i).1 = ⟨14+j.val,by have := i.isLt; omega⟩ := by
    simp [table,hnot0,hnot1,hnot14,j]
  have hv1 : v (table even i).1 = own j := by
    rw [ht1]
    dsimp only [v, vertex]
    simp only [hnot12,hn12,hn13,dite_false,ite_false]
    exact congrArg own (Fin.ext (by change (14+j.val-14)%12=j.val; omega))
  have hF : F i = out j := by simp only [F,Function.comp_apply,hs,pick,Sum.elim_inr]
  change sector M.diagram (Finset.univ \ Q M.diagram) (F i) = angleAt (v (table even i).1) (F i)
  rw [hF,hv1,owner j]

private theorem refute {n : ℕ} {ρ : ℝ} {D : RadialStrictVoronoiCover n ρ} {even : Bool} (H : Frame even D) (hU : D.rho < upperRadius)
    (hfloor : (if even then (24.53 : ℝ) else 25.62) <
      (∑ f ∈ layer D (Q D) 3, area f upperRadius) +
        ∑ f ∈ layer D (Q D) 2, (area f upperRadius + (rimRate even : ℝ) * sector D (Finset.univ \ Q D) f)) : False := by
  let pairDist (e : V × V) : ℝ := DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (H.v e.1) (H.v e.2)
  have pairDist_nonneg (e : V × V) : 0 ≤ pairDist e := sq_nonneg _
  have dist_eq (a b : V) : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (H.v a) (H.v b) = pairDist (edge a b) := by
    by_cases h : a ≤ b
    · simp only [pairDist,edge,ite_true,h]
    · have b' : b ≤ a := le_of_not_ge h
      simpa only [pairDist,edge,h,ite_false,b'] using (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.comm D (H.v b) (H.v a)).symm
  have one (i : R) :
      area (H.F i) upperRadius +
        DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).wx * angleAt (H.v (table even i).1) (H.F i) +
        DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).wy * angleAt (H.v (table even i).2.1) (H.F i) +
        DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).wz * angleAt (H.v (table even i).2.2) (H.F i) +
        (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).kx * pairDist (edge (table even i).2.2 (table even i).2.1) +
         DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).ky * pairDist (edge (table even i).1 (table even i).2.2) +
         DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).kz * pairDist (edge (table even i).2.1 (table even i).1)) / 4 ≤
      ((rowFor even i).fare : ℝ) / 1000000 := by
    have eq := H.tags i
    obtain ⟨xy,xz,yz⟩ := DiskCovering.N30.Lower.B17.Base16.B16.TenFourBill.neq (eq ▸ (H.F i).card)
    have q := row_paid D hU even i (H.F i)
      (x := H.v (table even i).1) (y := H.v (table even i).2.1) (z := H.v (table even i).2.2)
      (by rw [eq]; simp) (by rw [eq]; simp) (by rw [eq]; simp) xy xz yz
    simpa only [dist_eq] using q
  have mass_nn (i : R) : (0 : ℝ) ≤ (faceMass even i : ℝ) := by
    norm_num [faceMass]
  have sum_paid := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (one i) (mass_nn i))
  have wz_zero (i : R) : (rowFor even i).wz = 0 := row_wz even i
  have ang_split (i : R) :
      (faceMass even i : ℝ) * (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).wx * angleAt (H.v (table even i).1) (H.F i) +
        DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).wy * angleAt (H.v (table even i).2.1) (H.F i) +
        DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).wz * angleAt (H.v (table even i).2.2) (H.F i)) =
      (if i ∈ starX even then (xRate even : ℝ) * angleAt (H.v 12) (H.F i) else 0) +
      (if i ∈ starY even then (yRate even : ℝ) * angleAt (H.v 13) (H.F i) else 0) +
      (if rim i then (rimRate even : ℝ) * sector D (Finset.univ \ Q D) (H.F i) else 0) := by
    have hwx : (faceMass even i : ℝ) * DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).wx =
        if i.val < (cut even).val + 2 then (xRate even : ℝ) else if i.val < 14 then (yRate even : ℝ) else (rimRate even : ℝ) := by
      have hq : ((faceMass4 even i * (rowFor even i).wx : ℤ) : ℝ) =
          ((if i.val < (cut even).val + 2 then 4 * xRate10000 even else if i.val < 14 then 4 * yRate10000 even else 4 * rimRate10000 even : ℤ) : ℝ) :=
        congrArg Int.cast (row_wx4 even i)
      dsimp only [faceMass4] at hq
      dsimp only [faceMass, xRate, yRate, rimRate, DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate]
      push_cast at hq ⊢
      split_ifs at hq ⊢ <;> linarith only [hq]
    have hwy : (faceMass even i : ℝ) * DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).wy = if i.val < 2 then (yRate even : ℝ) else 0 := by
      have hq : ((faceMass4 even i * (rowFor even i).wy : ℤ) : ℝ) = ((if i.val < 2 then 4 * yRate10000 even else 0 : ℤ) : ℝ) :=
        congrArg Int.cast (row_wy4 even i)
      dsimp only [faceMass4] at hq
      dsimp only [faceMass, yRate, DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate]
      push_cast at hq ⊢
      split_ifs at hq ⊢ <;> linarith only [hq]
    have hwz : DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).wz = 0 := by simp [DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate, wz_zero i]
    rw [hwz, zero_mul, add_zero, mul_add, ← mul_assoc, ← mul_assoc, hwx, hwy]
    by_cases hr : rim i
    · have rd := rim_disjoint_x even i hr
      have hn14 : ¬ i.val < 14 := by unfold rim at hr; omega
      simp only [hr, hn14, ite_true, rd.1, rd.2.1, rd.2.2.1, rd.2.2.2, ite_false, zero_mul, zero_add, add_zero, H.rim_sector i hr]
    · have h14 : i.val < 14 := by unfold rim at hr; omega
      by_cases h2 : i.val < 2
      · have hcut : i.val < (cut even).val + 2 := by omega
        have hx : i ∈ starX even := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut⟩
        have hy : i ∈ starY even := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h2⟩
        have ht1 : (table even i).1 = 12 := tab_x_fst even i hx
        have ht2 : (table even i).2.1 = 13 := tab_y_lt2 even i h2
        simp only [h2, hcut, hx, hy, hr, ite_true, ite_false, ht1, ht2, add_zero]
      · by_cases hcut : i.val < (cut even).val + 2
        · have hx : i ∈ starX even := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut⟩
          have hy : i ∉ starY even := by simp [starY, hcut]; omega
          have ht1 : (table even i).1 = 12 := tab_x_fst even i hx
          simp only [h2, hcut, hx, hy, hr, ite_true, ite_false, ht1, zero_mul, add_zero]
        · have hx : i ∉ starX even := by simp [starX, hcut]
          have hy : i ∈ starY even := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨by omega, h14⟩⟩
          have ht1 : (table even i).1 = 13 := tab_y_rest even i ⟨by omega, h14⟩
          simp only [h2, hcut, h14, hx, hy, hr, ite_true, ite_false, ht1, zero_mul, zero_add, add_zero]
  have intX : H.v 12 ∉ unitBoundaryCells D.center := mem_interiorSites.mp (Finset.mem_sdiff.mp H.deepX).1
  have intY : H.v 13 ∉ unitBoundaryCells D.center := mem_interiorSites.mp (Finset.mem_sdiff.mp H.deepY).1
  have star_x : (starX even).image H.F = DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center (H.v 12) := by
    ext f; constructor
    · intro hf
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
      have ht1 : (table even i).1 = 12 := tab_x_fst even i hi
      rw [mem_star, H.tags i, ht1]; simp
    · intro hf
      have mem := (mem_star _ _).mp hf
      have on := at_deep D H.deepX mem
      rw [← H.central] at on
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp on
      have hc : core i := (Finset.mem_filter.mp hi).2
      rw [H.tags i] at mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      have htab : (12 = (table even i).1 ∨ 12 = (table even i).2.1 ∨ 12 = (table even i).2.2) := by
        rcases mem with h|h|h
        · exact Or.inl ((H.nameX _).mp h.symm).symm
        · exact Or.inr (Or.inl ((H.nameX _).mp h.symm).symm)
        · exact Or.inr (Or.inr ((H.nameX _).mp h.symm).symm)
      have hx := (tab_x_iff even i hc).mp htab
      exact Finset.mem_image_of_mem _ hx
  have star_y : (starY even).image H.F = DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center (H.v 13) := by
    ext f; constructor
    · intro hf
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
      by_cases h2 : i.val < 2
      · have ht2 : (table even i).2.1 = 13 := tab_y_lt2 even i h2
        rw [mem_star, H.tags i, ht2]; simp
      · have hc : (cut even).val + 2 ≤ i.val ∧ i.val < 14 := by
          have := (Finset.mem_filter.mp hi).2; omega
        have ht1 : (table even i).1 = 13 := tab_y_rest even i hc
        rw [mem_star, H.tags i, ht1]; simp
    · intro hf
      have mem := (mem_star _ _).mp hf
      have on := at_deep D H.deepY mem
      rw [← H.central] at on
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp on
      have hc : core i := (Finset.mem_filter.mp hi).2
      rw [H.tags i] at mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      have htab : (13 = (table even i).1 ∨ 13 = (table even i).2.1 ∨ 13 = (table even i).2.2) := by
        rcases mem with h|h|h
        · exact Or.inl ((H.nameY _).mp h.symm).symm
        · exact Or.inr (Or.inl ((H.nameY _).mp h.symm).symm)
        · exact Or.inr (Or.inr ((H.nameY _).mp h.symm).symm)
      have hy := (tab_y_iff even i hc).mp htab
      exact Finset.mem_image_of_mem _ hy
  have angX : (∑ i ∈ starX even, angleAt (H.v 12) (H.F i)) = 2 * Real.pi := by
    rw [← Finset.sum_image H.F.injective.injOn, star_x]
    exact all_angles D.normalizedCover intX (Finset.Subset.refl _)
  have angY : (∑ i ∈ starY even, angleAt (H.v 13) (H.F i)) = 2 * Real.pi := by
    rw [← Finset.sum_image H.F.injective.injOn, star_y]
    exact all_angles D.normalizedCover intY (Finset.Subset.refl _)
  have core_sum : (∑ i ∈ Finset.univ.filter core, area (H.F i) upperRadius) = ∑ f ∈ layer D (Q D) 3, area f upperRadius := by
    rw [← H.central, Finset.sum_image H.F.injective.injOn]
  have rim_sum : (∑ i ∈ Finset.univ.filter rim, area (H.F i) upperRadius) = ∑ f ∈ layer D (Q D) 2, area f upperRadius := by
    rw [← H.collar, Finset.sum_image H.F.injective.injOn]
  have sec_sum : (∑ i ∈ Finset.univ.filter rim, sector D (Finset.univ \ Q D) (H.F i)) = ∑ f ∈ layer D (Q D) 2, sector D (Finset.univ \ Q D) f := by
    rw [← H.collar, Finset.sum_image H.F.injective.injOn]
  have all_area : (∑ i : R, area (H.F i) upperRadius) =
      (∑ f ∈ layer D (Q D) 3, area f upperRadius) + ∑ f ∈ layer D (Q D) 2, area f upperRadius := by
    rw [← core_sum, ← rim_sum, ← Finset.sum_union (by decide : Disjoint (Finset.univ.filter core) (Finset.univ.filter rim)),
      show (Finset.univ.filter core) ∪ (Finset.univ.filter rim) = Finset.univ by decide]
  have res_nonneg : 0 ≤ ∑ e : V × V, (edgeResidue even e : ℝ) * pairDist e :=
    Finset.sum_nonneg (fun e _ => mul_nonneg (by exact_mod_cast edges_nonneg even e) (pairDist_nonneg e))
  have rod_sum_eq (s : R → V × V) (c : R → ℚ) :
      (∑ i : R, (c i : ℝ) * pairDist (s i)) = ∑ e : V × V, (∑ i : R, if s i = e then (c i : ℝ) else 0) * pairDist e := by
    trans ∑ i : R, ∑ e : V × V, if s i = e then (c i : ℝ) * pairDist e else 0
    · apply Finset.sum_congr rfl; intro i _
      simpa only [Finset.mem_univ, ite_true] using
        (Finset.sum_ite_eq Finset.univ (s i) (fun e => (c i : ℝ) * pairDist e)).symm
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e _; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
  have combined :
      (∑ f ∈ layer D (Q D) 3, area f upperRadius) +
        ∑ f ∈ layer D (Q D) 2, (area f upperRadius + (rimRate even : ℝ) * sector D (Finset.univ \ Q D) f) ≤
      (∑ i : R, (faceMass even i : ℝ) * ((rowFor even i).fare : ℝ) / 1000000) -
        ((xRate even : ℝ) + (yRate even : ℝ)) * (2 * Real.pi) := by
    have sum_paid' :
        (∑ i : R, (faceMass even i : ℝ) * area (H.F i) upperRadius) +
        (∑ i : R, (faceMass even i : ℝ) * (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).wx * angleAt (H.v (table even i).1) (H.F i) +
          DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).wy * angleAt (H.v (table even i).2.1) (H.F i) +
          DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).wz * angleAt (H.v (table even i).2.2) (H.F i))) +
        (∑ i : R, (faceMass even i : ℝ) * ((DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).kx * pairDist (edge (table even i).2.2 (table even i).2.1) +
          DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).ky * pairDist (edge (table even i).1 (table even i).2.2) +
          DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).kz * pairDist (edge (table even i).2.1 (table even i).1)) / 4)) ≤
        ∑ i : R, (faceMass even i : ℝ) * ((rowFor even i).fare : ℝ) / 1000000 := by
      trans ∑ i : R, (faceMass even i : ℝ) * (((rowFor even i).fare : ℝ) / 1000000)
      · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine le_trans ?_ sum_paid
        exact Finset.sum_le_sum (fun i _ => le_of_eq (by ring))
      · exact Finset.sum_le_sum (fun i _ => le_of_eq (by ring))
    have ang_tot : (∑ i : R, (faceMass even i : ℝ) * (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).wx * angleAt (H.v (table even i).1) (H.F i) +
        DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).wy * angleAt (H.v (table even i).2.1) (H.F i) +
        DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).wz * angleAt (H.v (table even i).2.2) (H.F i))) =
        (xRate even : ℝ) * (2 * Real.pi) + (yRate even : ℝ) * (2 * Real.pi) +
        (rimRate even : ℝ) * ∑ f ∈ layer D (Q D) 2, sector D (Finset.univ \ Q D) f := by
      rw [Finset.sum_congr rfl (fun i _ => ang_split i), Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, angX,
        Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, angY,
        ← Finset.sum_filter, ← Finset.mul_sum, sec_sum]
    have rod_rewrite :
        (∑ i : R, (faceMass even i : ℝ) * ((DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).kx * pairDist (edge (table even i).2.2 (table even i).2.1) +
          DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).ky * pairDist (edge (table even i).1 (table even i).2.2) +
          DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).kz * pairDist (edge (table even i).2.1 (table even i).1)) / 4)) =
        ∑ e : V × V, ((∑ i : R, (faceMass even i / 40000 : ℚ) *
          ((if edge (table even i).2.2 (table even i).2.1 = e then ((rowFor even i).kx : ℚ) else 0) +
           (if edge (table even i).1 (table even i).2.2 = e then ((rowFor even i).ky : ℚ) else 0) +
           (if edge (table even i).2.1 (table even i).1 = e then ((rowFor even i).kz : ℚ) else 0)) : ℚ) : ℝ) * pairDist e := by
      have expand : (∑ i : R, (faceMass even i : ℝ) * ((DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).kx * pairDist (edge (table even i).2.2 (table even i).2.1) +
          DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).ky * pairDist (edge (table even i).1 (table even i).2.2) +
          DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).kz * pairDist (edge (table even i).2.1 (table even i).1)) / 4)) =
          (∑ i : R, (((faceMass even i / 40000 : ℚ) * ((rowFor even i).kx : ℚ) : ℚ) : ℝ) * pairDist (edge (table even i).2.2 (table even i).2.1)) +
          (∑ i : R, (((faceMass even i / 40000 : ℚ) * ((rowFor even i).ky : ℚ) : ℚ) : ℝ) * pairDist (edge (table even i).1 (table even i).2.2)) +
          (∑ i : R, (((faceMass even i / 40000 : ℚ) * ((rowFor even i).kz : ℚ) : ℚ) : ℝ) * pairDist (edge (table even i).2.1 (table even i).1)) := by
        simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        dsimp only [DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate]; push_cast; ring
      rw [expand, rod_sum_eq, rod_sum_eq, rod_sum_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro e _
      rw [← add_mul, ← add_mul]
      congr 1
      push_cast
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      split_ifs <;> (push_cast; ring)
    have harea : (∑ i : R, (faceMass even i : ℝ) * area (H.F i) upperRadius) =
        (∑ f ∈ layer D (Q D) 3, area f upperRadius) + ∑ f ∈ layer D (Q D) 2, area f upperRadius := by
      simpa only [faceMass, Rat.cast_one, one_mul] using all_area
    have hres : (∑ i : R, (faceMass even i : ℝ) * ((DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).kx * pairDist (edge (table even i).2.2 (table even i).2.1) +
        DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).ky * pairDist (edge (table even i).1 (table even i).2.2) +
        DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.rate (rowFor even i).kz * pairDist (edge (table even i).2.1 (table even i).1)) / 4)) =
        ∑ e : V × V, (edgeResidue even e : ℝ) * pairDist e := by
      rw [rod_rewrite]
      rfl
    rw [harea, ang_tot, hres] at sum_paid'
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith only [sum_paid', res_nonneg]
  have pi_bnd : -((xRate even : ℝ) + (yRate even : ℝ)) * (2 * Real.pi) ≤
      -((xRate even : ℝ) + (yRate even : ℝ)) * (2 * 3.141593) := by
    have nonneg_xy : (0 : ℝ) ≤ -((xRate even : ℝ) + (yRate even : ℝ)) := by
      exact_mod_cast (by cases even <;> norm_num [xRate, yRate, xRate10000, yRate10000] : (0 : ℚ) ≤ -(xRate even + yRate even))
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Real.pi_lt_d6.le (by norm_num : (0 : ℝ) ≤ 2)) nonneg_xy]
  have tf : (∑ i : R, (faceMass even i : ℝ) * ((rowFor even i).fare : ℝ) / 1000000) -
      ((xRate even : ℝ) + (yRate even : ℝ)) * (2 * 3.141593) = (totalFare even : ℝ) := by
    simp only [totalFare, faceMass, Rat.cast_one, one_mul]
    push_cast; ring
  have cap : (totalFare even : ℝ) < if even then (24.53 : ℝ) else 25.62 := by
    cases he : even
    · have h := (Rat.cast_lt (K := ℝ)).mpr bound_false; norm_num at h ⊢; exact h
    · have h := (Rat.cast_lt (K := ℝ)).mpr bound_true; norm_num at h ⊢; exact h
  linarith only [hfloor, combined, pi_bnd, tf, cap]

include T in
theorem excludes (hm : M.diagram.m=30) (hb : M.diagram.B=16) (counts : C.slots.card=5 ∨ C.slots.card=6 ∨ C.slots.card=7) : False := by
  by_cases six : C.slots.card=6
  · obtain ⟨F⟩:=frame M P T hk S C true hm hb six
    refine refute F (M.diagram.rho_lt.trans radius_lt_upperRadius) ?_
    have hbal := DiskCovering.N30.Lower.B17.Base16.B16.TwelveAnnulus.four_nine_floor M P T hm hb
    have hr : (rimRate true : ℝ) = -0.64 := by norm_num [rimRate, rimRate10000]
    simpa only [↓reduceIte, hr, neg_mul, ← sub_eq_add_neg] using hbal
  · have uneven : Count false C.slots := by change C.slots.card=5 ∨ C.slots.card=7;omega
    obtain ⟨F⟩:=frame M P T hk S C false hm hb uneven
    refine refute F (M.diagram.rho_lt.trans radius_lt_upperRadius) ?_
    have hbal := DiskCovering.N30.Lower.B17.Base16.B16.TwelveAnnulus.physical M P T hm hb
    have hr (f : M.diagram.Face) : (rimRate false : ℝ) * sector M.diagram (Finset.univ \ Q M.diagram) f =
        -(sector M.diagram (Finset.univ \ Q M.diagram) f / 2) := by
      have : (rimRate false : ℝ) = -(1 / 2 : ℝ) := by norm_num [rimRate, rimRate10000]
      rw [this]; ring
    simpa only [Bool.false_eq_true, ↓reduceIte, hr, ← sub_eq_add_neg] using hbal

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareMount
end
