module

public import DiskCovering.N30.Lower.B16.K11.ResidualData
meta import DiskCovering.N30.Lower.B16.K11.ResidualData
public import DiskCovering.N30.Lower.B17.Base16.Geometry232
meta import DiskCovering.N30.Lower.B17.Base16.Geometry232
public import DiskCovering.N30.Lower.B17.Base16.Geometry234
meta import DiskCovering.N30.Lower.B17.Base16.Geometry234
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathPlacement
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.Individual DiskCovering.N30.Lower.B16.StarFaceGeometry Separator.SmallSide DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (Z deep shell)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathFrame (Frame)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue (raw central)
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
local notation "deeps" => deepSites M.diagram.center
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=11) (C:Chart M P hk)
variable (hm:M.diagram.m=30) (hb:M.diagram.B=16) (F:Frame M P T hk C hm hb)
local notation "v" => DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.vertex M P hk F.ident
local notation "rim" => site M P hk
local notation "A" => active M P hk

theorem in_deep (j:Fin 3) : F.ident j∈deeps := by rw [F.shape.names];fin_cases j <;> simp

variable {x y z:Fin M.diagram.m} (H:DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.Physical M x y z)

theorem count_four : ∀s p q r:I,DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathFrame.shapeOK p q r → (central s p q r).card=4 := by native_decide

include H in
theorem middle : (central F.start F.left F.cut F.right).image (Finset.image v)=(DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.inside M x y z).image Subtype.val := by
  let fam:=(DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.inside M x y z).image Subtype.val
  have port {i j:Fin 3} (ad:VoronoiAdjacent M.diagram.center (F.ident i) (F.ident j)) (s:I)
      (h:rim s∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M (F.ident i) (F.ident j)) : ({rim s,F.ident i,F.ident j}:Finset _)∈fam := by
    obtain ⟨f,eq,_⟩:=(DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.port_count M H (in_deep M P T hk C hm hb F i) (in_deep M P T hk C hm hb F j) ad).2 _ h
    have hit:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.inside M H (in_deep M P T hk C hm hb F i) (in_deep M P T hk C hm hb F j) ad.1 f
      (eq.symm ▸ by simp) (eq.symm ▸ by simp)
    exact Finset.mem_image.mpr ⟨f,hit,by rw [eq];ext a;simp only [Finset.mem_insert,Finset.mem_singleton];tauto⟩
  apply Finset.eq_of_subset_of_card_le
  · simp only [central,Finset.image_insert,Finset.image_singleton,DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.shell_vertex,DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.deep_vertex,
      Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨port F.shape.ab _ (F.leftPorts.symm ▸ by simp),port F.shape.ab _ (F.leftPorts.symm ▸ by simp),
      port F.shape.bc.symm _ (F.rightPorts.symm ▸ by simp),port F.shape.bc.symm _ (F.rightPorts.symm ▸ by simp)⟩
  · rw [Finset.card_image_of_injective _ Subtype.val_injective,DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.four M H,
      Finset.card_image_of_injective _ (Finset.image_injective (DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.injective M P hk F.ident (in_deep M P T hk C hm hb F))),
      count_four _ _ _ _ F.widths]

/-- A path with two deep fours must put both fours at its opposite leaves. -/
theorem leaf_fours {i j:Fin 3} (ne:i≠j) (di:DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (F.ident i)=4) (dj:DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (F.ident j)=4) :
    (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) := by
  have block:=Classification.Quadrilateral.no_adjacent_four M (Finset.mem_sdiff.mp (in_deep M P T hk C hm hb F i)).1
    (Finset.mem_sdiff.mp (in_deep M P T hk C hm hb F j)).1 di dj
  have ab:=F.shape.ab
  have ba:=ab.symm
  have bc:=F.shape.bc
  have cb:=bc.symm
  fin_cases i <;> fin_cases j <;> simp_all

def Obstruction : Prop := DiskCovering.N30.Lower.B17.Base16.B16.ElevenTrianglePlacement.obstruction M P hk ∨
  ∃a b c,DiskCovering.N30.Lower.B17.Base16.B16.ElevenPath.Shape M a b c ∧ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D a=4 ∧ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D c=4

def Mounted : Prop :=
  ∃(k:Fin 2297)(s:I)(n:ℕ)(F:Frame M P T hk C hm hb),
    (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.decode k).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.vertex M P hk F.ident (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.move s n j)))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q

include H in
/-- The true four DDS port faces, complete rim and opposite leaf fans mount
the entire path case outside its two stated physical four-valence exceptions. -/
theorem physical (path:edgeCount D x y z=2) : Obstruction M P hk ∨ Mounted M P T hk C hm hb := by
  rcases Classical.em (Obstruction M P hk) with bad | bad
  · exact Or.inl bad
  right
  obtain ⟨G⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathFrame.frame M P T hk C hm hb H path
  let Y:=fun b=>raw A G.start G.left G.cut G.right b
  have mid:=middle M P T hk C hm hb G H
  obtain ⟨b,actual⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.assemble M P T hk C G.ident H hm hb _ G.colors _ mid
  let B:=bands A
  let V:=fun j:Fin 3=>((Y b).filter (fun f=>deep j∈f)).card
  have internal:=in_deep M P T hk C hm hb G
  have degrees (j:Fin 3) : V j=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (G.ident j):=
    DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.tally M P T hk G.ident internal (Y b) actual j
  have low:((Finset.univ:Finset (Fin 3)).filter (fun j=>V j=4)).card≤1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra ne
    have di:=(degrees i).symm.trans (Finset.mem_filter.mp hi).2
    have dj:=(degrees j).symm.trans (Finset.mem_filter.mp hj).2
    rcases leaf_fours M P T hk C hm hb G ne di dj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact bad (Or.inr ⟨_,_,_,G.shape,di,dj⟩)
    · exact bad (Or.inr ⟨_,_,_,G.shape,dj,di⟩)
  have quads (j:Fin 3) (four:V j=4) : (B.filter (fun u=>u.2.val=3)).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u inp
    obtain ⟨hit,eq⟩:=Finset.mem_filter.mp inp
    exact bad (Or.inl ⟨⟨G.ident j,internal j,(degrees j).symm.trans four⟩,⟨u,hit,eq⟩⟩)
  have hits:B.image Prod.fst=A := by
    change (bands A).image Prod.fst=_
    rw [←DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.all_bands M P hk C,Finset.image_image];exact C.starts
  obtain ⟨p,q,r,s⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathFrame.active_ends M P T hk C hm hb G
  have degs : ∀j:Fin 3,4≤V j ∧ V j≤9 := fun j=>by rw [degrees j];exact H.degrees _ (internal j)
  have good:DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue.profile A G.start G.left G.cut G.right b :=
    ⟨p,q,r,s,G.widths,degs,low,quads⟩
  obtain ⟨k,source⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue.«matches» A G.start G.left G.cut G.right b
    ⟨hits,(DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.census M P T hk C hm hb).2.2.2⟩ good
  refine ⟨k,G.start,DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue.code A G.start G.left G.cut G.right b-1,G,?_⟩
  dsimp only [raw] at source
  rw [←actual,←source]
  ext f
  simp only [Finset.mem_image,Finset.image_image,Function.comp_def]

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathPlacement
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenResidual
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (Z shell deep move)
open scoped BigOperators
noncomputable section

inductive Model where
  | original (k:Fin 2297)
  | residual (k:Fin DiskCovering.N30.Lower.B16.K11.ElevenResidualData.size)

def faceData : Array Int:=DiskCovering.N30.Lower.B16.K11.ElevenResidualData.faces.decode.getD #[]

def Model.faces : Model→Finset (Finset Z)
  | .original k=>DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.decode k
  | .residual k=>Finset.univ.image (fun t:Fin 15=>
    let bits:=faceData[15*k.val+t.val]?.getD 0
    Finset.univ.filter (fun j:Z=>bits.toNat.testBit j.val))

namespace Triangle

def keys : Array Int:=DiskCovering.N30.Lower.B16.K11.ElevenResidualData.triangleKeys.decode.getD #[]
def codes : Array Int:=DiskCovering.N30.Lower.B16.K11.ElevenResidualData.triangleCodes.decode.getD #[]

def code (A:Finset I) (s p q:I) (b:Bool) :=
  let mask:=∑i∈A,2^(i-s).val
  DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue.search keys codes ((((mask*11+p.val)*11+q.val)*2)+if b then 1 else 0) 24 0 keys.size

def eligible (A:Finset I) (s p q:I) (b:Bool) : Prop :=
  let v:=fun j:Fin 3=>((DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.raw A s p q b).filter (fun f=>deep j∈f)).card
  s∈A ∧ s+p∈A ∧ s+q∈A ∧ 0<p.val ∧ p.val<q.val ∧
    (∀d:Fin 3,4≤v d ∧ v d≤9) ∧ ((Finset.univ:Finset (Fin 3)).filter (fun j=>v j=4)).card≤1

instance (A:Finset I) (s p q:I) (b:Bool) : Decidable (eligible A s p q b):=by unfold eligible;infer_instance

def verifies (A:Finset I) (s p q:I) (b:Bool) : Bool :=
  let n:=code A s p q b
  let k:=(n-1)/132
  if h:k<DiskCovering.N30.Lower.B16.K11.ElevenResidualData.size then decide (0<n ∧ (Model.residual ⟨k,h⟩).faces.image (Finset.image (move s (n-1)))=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.raw A s p q b)
  else false

def need (A:Finset I) (s p q:I) (b:Bool) : Bool :=
  if eligible A s p q b ∧ ¬DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.profile A s p q b then verifies A s p q b else true

def checked (A:Finset I) : Bool :=
  if DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.baseOK A then A.checkAll (fun s=>(Finset.univ:Finset I).checkAll (fun p=>(Finset.univ:Finset I).checkAll (fun q=>
    need A s p q false && need A s p q true)))
  else true

set_option maxRecDepth 1000000 in
theorem complete : (Finset.univ:Finset I).powerset.checkAll checked=true := by native_decide

theorem «matches» (A:Finset I) (s p q:I) (b:Bool) (base:DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.baseOK A) (valid:eligible A s p q b) :
    ∃(k:Model)(n:ℕ),k.faces.image (Finset.image (move s n))=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.raw A s p q b := by
  by_cases old:DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.profile A s p q b
  · obtain ⟨k,real⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.«matches» A s p q b base old
    exact ⟨.original k,_,real⟩
  have ok:=(Finset.checkAll_eq_true _ _).mp complete A (Finset.mem_powerset.mpr (Finset.subset_univ _))
  rw [checked,ite_eq_left base] at ok
  have steps:=(Finset.checkAll_eq_true _ _).mp ok s valid.1
  have atp:=(Finset.checkAll_eq_true _ _).mp steps p (Finset.mem_univ _)
  have atq:=(Finset.checkAll_eq_true _ _).mp atp q (Finset.mem_univ _)
  have hit:need A s p q b=true:=by
    cases b
    · exact (Bool.and_eq_true_iff.mp atq).1
    · exact (Bool.and_eq_true_iff.mp atq).2
  rw [need,ite_eq_left ⟨valid,old⟩] at hit
  dsimp only [verifies] at hit
  by_cases h:(code A s p q b-1)/132<DiskCovering.N30.Lower.B16.K11.ElevenResidualData.size
  · rw [dite_eq_left h] at hit
    exact ⟨.residual _,_,(of_decide_eq_true hit).2⟩
  · rw [dite_eq_right h] at hit
    contradiction

end Triangle

namespace Path

def keys : Array Int:=DiskCovering.N30.Lower.B16.K11.ElevenResidualData.pathKeys.decode.getD #[]
def codes : Array Int:=DiskCovering.N30.Lower.B16.K11.ElevenResidualData.pathCodes.decode.getD #[]

def code (A:Finset I) (s p q r:I) (b:Bool) :=
  let mask:=∑i∈A,2^(i-s).val
  DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue.search keys codes (((((mask*11+p.val)*11+q.val)*11+r.val)*2)+if b then 1 else 0) 24 0 keys.size

def eligible (A:Finset I) (s p q r:I) (b:Bool) : Prop :=
  let v:=fun j:Fin 3=>((DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue.raw A s p q r b).filter (fun f=>deep j∈f)).card
  s∈A ∧ s+p∈A ∧ s+q∈A ∧ s+q+r∈A ∧ DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathFrame.shapeOK p q r ∧
    (∀d:Fin 3,4≤v d ∧ v d≤9) ∧ (v 1=4 → v 0≠4 ∧ v 2≠4)

instance (A:Finset I) (s p q r:I) (b:Bool) : Decidable (eligible A s p q r b):=by unfold eligible;infer_instance

def verifies (A:Finset I) (s p q r:I) (b:Bool) : Bool :=
  let n:=code A s p q r b
  let k:=(n-1)/132
  if h:k<DiskCovering.N30.Lower.B16.K11.ElevenResidualData.size then decide (0<n ∧ (Model.residual ⟨k,h⟩).faces.image (Finset.image (move s (n-1)))=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue.raw A s p q r b)
  else false

def need (A:Finset I) (s p q r:I) (b:Bool) : Bool :=
  if eligible A s p q r b ∧ ¬DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue.profile A s p q r b then verifies A s p q r b else true

def checked (A:Finset I) : Bool :=
  if DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.baseOK A then A.checkAll (fun s=>(Finset.univ:Finset I).checkAll (fun p=>(Finset.univ:Finset I).checkAll (fun q=>(Finset.univ:Finset I).checkAll (fun r=>
    need A s p q r false && need A s p q r true))))
  else true

set_option maxRecDepth 1000000 in
theorem complete : (Finset.univ:Finset I).powerset.checkAll checked=true := by native_decide

theorem «matches» (A:Finset I) (s p q r:I) (b:Bool) (base:DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.baseOK A) (valid:eligible A s p q r b) :
    ∃(k:Model)(n:ℕ),k.faces.image (Finset.image (move s n))=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue.raw A s p q r b := by
  by_cases old:DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue.profile A s p q r b
  · obtain ⟨k,real⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue.«matches» A s p q r b base old
    exact ⟨.original k,_,real⟩
  have ok:=(Finset.checkAll_eq_true _ _).mp complete A (Finset.mem_powerset.mpr (Finset.subset_univ _))
  rw [checked,ite_eq_left base] at ok
  have steps:=(Finset.checkAll_eq_true _ _).mp ok s valid.1
  have atp:=(Finset.checkAll_eq_true _ _).mp steps p (Finset.mem_univ _)
  have atq:=(Finset.checkAll_eq_true _ _).mp atp q (Finset.mem_univ _)
  have atr:=(Finset.checkAll_eq_true _ _).mp atq r (Finset.mem_univ _)
  have hit:need A s p q r b=true:=by
    cases b
    · exact (Bool.and_eq_true_iff.mp atr).1
    · exact (Bool.and_eq_true_iff.mp atr).2
  rw [need,ite_eq_left ⟨valid,old⟩] at hit
  dsimp only [verifies] at hit
  by_cases h:(code A s p q r b-1)/132<DiskCovering.N30.Lower.B16.K11.ElevenResidualData.size
  · rw [dite_eq_left h] at hit
    exact ⟨.residual _,_,(of_decide_eq_true hit).2⟩
  · rw [dite_eq_right h] at hit
    contradiction

end Path

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenResidual
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.SixPlain LongCells.SixPlain.Strips LongCells.Double LongCells.Double.Source
open LongCells.SixPlain.Strips.Eleven.Supplement DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralBarrier
open Energy.Graph.IntegerGram DiskCovering.N30.Lower.B16.Individual.Hermitian
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {rev : Bool}

/-- Equality of two oriented names of the same original face determines
their triples up to rotation. This lets selected areas share vertices while
distinguishing faces using their actual directed orders. -/
theorem same_first {f : (((Classification.MinimumStress.original M).val).Face)} {a b c y z : Fin (((Classification.MinimumStress.original M).val).m)} (p : Mark (Classification.MinimumStress.original M).val rev f a b c)
    (q : Mark (Classification.MinimumStress.original M).val rev f a y z) : b=y ∧ c=z := by
  have bne := (LongCells.SixPlain.Strips.Windows.rotate_mark M p).ca.symm
  have yne := (LongCells.SixPlain.Strips.Windows.rotate_mark M q).ca.symm
  by_cases by' : b=y
  · subst y
    exact ⟨rfl,(mark_unique M p q).2⟩
  have bmem : b∈f.val := by rw [mark_names p]; simp
  have ymem : y∈f.val := by rw [mark_names q]; simp
  rw [mark_names q,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at bmem
  rw [mark_names p,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at ymem
  have bz := (bmem.resolve_left bne).resolve_left by'
  have yc := (ymem.resolve_left yne).resolve_left (Ne.symm by')
  have good := positive M p
  have bad := positive M q
  rw [yc,←bz,orient_swap] at bad
  linarith only [good,bad]

theorem cyclic_names {f g : (((Classification.MinimumStress.original M).val).Face)} {a b c x y z : Fin (((Classification.MinimumStress.original M).val).m)} (p : Mark (Classification.MinimumStress.original M).val rev f a b c)
    (q : Mark (Classification.MinimumStress.original M).val rev g x y z) (same : f=g) :
    (a=x ∧ b=y ∧ c=z) ∨ (a=y ∧ b=z ∧ c=x) ∨ (a=z ∧ b=x ∧ c=y) := by
  subst g
  have member : a∈f.val := by rw [mark_names p]; simp
  rw [mark_names q,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl
  · exact Or.inl ⟨rfl,same_first M p q⟩
  · exact Or.inr (Or.inl ⟨rfl,same_first M p (LongCells.SixPlain.Strips.Windows.rotate_mark M q)⟩)
  · exact Or.inr (Or.inr ⟨rfl,same_first M p (LongCells.SixPlain.Strips.Windows.rotate_mark M (LongCells.SixPlain.Strips.Windows.rotate_mark M q))⟩)

variable {w : Leg ((Classification.MinimumStress.original M).val) → ℝ} {C : MinimumCell M w} {h : C.band=.six} {P f g} {F : LongCells.Double.PairedTen.Six M C h P f g}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (hb : (((Classification.MinimumStress.original M).val).B)=16)
local notation "V" => LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb

def seven (T : LongCells.SixPlain.Strips.Inside.Sides M R rev) (L : TripleFan M R (rev:=rev) hb 3)
    (U : TripleFan M R (rev:=rev) hb 5) (mid : (((Classification.MinimumStress.original M).val).Face)) : List (((Classification.MinimumStress.original M).val).Face) :=
  [T.left,T.right,L.faces 0,L.faces 1,U.faces 1,U.faces 2,mid]

/-- For the equality word the seven actual inner faces are pairwise
distinct. The shell indices are true rim indices even when a remaining
unnamed internal vertex is itself a rim site. -/
theorem seven_distinct (hk : R.K=11) (T : LongCells.SixPlain.Strips.Inside.Sides M R rev)
    (L : TripleFan M R (rev:=rev) hb 3) (U : TripleFan M R (rev:=rev) hb 5) (mid : (((Classification.MinimumStress.original M).val).Face))
    (core : Mark (Classification.MinimumStress.original M).val rev mid T.y (R.shell R.mark) T.z) (yz : T.y≠T.z) (neq : T.left≠T.right)
    (ml : mid≠T.left) (mr : mid≠T.right)
    (deep : T.y∈deepSites (((Classification.MinimumStress.original M).val).center) ∨ T.z∈deepSites (((Classification.MinimumStress.original M).val).center)) : (seven M R hb T L U mid).Nodup := by
  let a := V 42
  let l := V 35
  let m := V 32
  let r := V 36
  let b := V 46
  have shell (k : ℕ) : V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k)=R.shell (LongCells.SixPlain.Strips.Whole.index R rev k) := LongCells.SixPlain.Strips.Whole.shell_name M R hb k
  have diff {i j : ℕ} (hi : i<11) (hj : j<11) (ne : i≠j) :
      V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle i)≠V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle j) := by
    rw [shell,shell]
    exact LongCells.SixPlain.Strips.Inside.slot_apart M R (by omega) (by omega) ne
  have al : a≠l := diff (i:=2) (j:=3) (by decide) (by decide) (by decide)
  have am : a≠m := diff (i:=2) (j:=4) (by decide) (by decide) (by decide)
  have ar : a≠r := diff (i:=2) (j:=5) (by decide) (by decide) (by decide)
  have ab : a≠b := diff (i:=2) (j:=6) (by decide) (by decide) (by decide)
  have lm : l≠m := diff (i:=3) (j:=4) (by decide) (by decide) (by decide)
  have lr : l≠r := diff (i:=3) (j:=5) (by decide) (by decide) (by decide)
  have lb : l≠b := diff (i:=3) (j:=6) (by decide) (by decide) (by decide)
  have mr' : m≠r := diff (i:=4) (j:=5) (by decide) (by decide) (by decide)
  have mb : m≠b := diff (i:=4) (j:=6) (by decide) (by decide) (by decide)
  have rb : r≠b := diff (i:=5) (j:=6) (by decide) (by decide) (by decide)
  have ctr : m = R.shell R.mark := (shell 4).trans (congrArg R.shell (LongCells.SixPlain.Strips.Whole.mark_index R rev))
  have A : Mark (Classification.MinimumStress.original M).val rev (L.faces 0) a l (L.sites 1) := by
    have v := L.marks 0
    change Mark (Classification.MinimumStress.original M).val rev _ (L.sites 0) l (L.sites 1) at v
    rw [L.start] at v; exact v
  have B : Mark (Classification.MinimumStress.original M).val rev (L.faces 1) (L.sites 1) l T.y := by
    have v := L.marks 1
    change Mark (Classification.MinimumStress.original M).val rev _ (L.sites 1) l (L.sites 2) at v
    rw [(left_triple M R hb L T).2] at v; exact v
  have E : Mark (Classification.MinimumStress.original M).val rev (U.faces 1) T.z r (U.sites 2) := by
    have v := U.marks 1
    change Mark (Classification.MinimumStress.original M).val rev _ (U.sites 1) r (U.sites 2) at v
    rw [(right_triple M R hb U T).2] at v; exact v
  have F : Mark (Classification.MinimumStress.original M).val rev (U.faces 2) (U.sites 2) r b := by
    have v := U.marks 2
    change Mark (Classification.MinimumStress.original M).val rev _ (U.sites 2) r (U.sites 3) at v
    rw [U.stop] at v; exact v
  have L₀ : Mark (Classification.MinimumStress.original M).val rev T.left l m T.y := by rw [show l = R.shell (LongCells.SixPlain.Strips.Whole.index R rev 3) from shell 3,ctr,←LongCells.SixPlain.Strips.Whole.mark_index R rev]; exact T.leftMark
  have U₀ : Mark (Classification.MinimumStress.original M).val rev T.right m r T.z := by rw [show r = R.shell (LongCells.SixPlain.Strips.Whole.index R rev 5) from shell 5,ctr,←LongCells.SixPlain.Strips.Whole.mark_index R rev]; exact T.rightMark
  have center : Mark (Classification.MinimumStress.original M).val rev mid T.y m T.z := ctr ▸ core
  have off := far_from_flank M R hb T neq
  have large (k : ℕ) {v : Fin (((Classification.MinimumStress.original M).val).m)} (seen : v∈deepSites (((Classification.MinimumStress.original M).val).center)) : v≠V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k) := by
    rw [shell]
    exact LongCells.SixPlain.Strips.Eleven.Deep.off_shell M R seen _
  have avoid : (T.y≠a ∧ T.y≠l ∧ T.y≠m ∧ T.y≠r ∧ T.y≠b) ∨
      (T.z≠a ∧ T.z≠l ∧ T.z≠m ∧ T.z≠r ∧ T.z≠b) := deep.elim
        (fun h => Or.inl ⟨large 2 h,large 3 h,large 4 h,large 5 h,large 6 h⟩)
        (fun h => Or.inr ⟨large 2 h,large 3 h,large 4 h,large 5 h,large 6 h⟩)
  have lx : L.sites 1≠m := by
    have ne := L.sites.injective.ne (by decide : (1:Fin 4)≠3)
    rw [L.stop] at ne
    exact ne.trans_eq (congrArg V (by decide : LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle (LongCells.SixPlain.Strips.Eleven.Supplement.Short.after 3) = 32))
  have ux : U.sites 2≠m := by
    have ne := U.sites.injective.ne (by decide : (2:Fin 4)≠0)
    rw [U.start] at ne
    exact ne.trans_eq (congrArg V (by decide : LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle (LongCells.SixPlain.Strips.Eleven.Supplement.Short.before 5) = 32))
  have yn : T.y≠r := by intro e; dsimp only [r] at e; exact off.2 (e ▸ T.leftMark.third)
  have zn : T.z≠l := by intro e; dsimp only [l] at e; exact off.1 (e ▸ T.rightMark.third)
  have base (r s : Fin 3) (ne : r≠s) : L.faces r≠L.faces s ∧ U.faces r≠U.faces s :=
    ⟨L.faces.injective.ne ne,U.faces.injective.ne ne⟩
  have lr₀ := (left_triple M R hb L T).1
  have ur₀ := (right_triple M R hb U T).1
  have l01 := (base 0 1 (by decide)).1
  have l02 := (base 0 2 (by decide)).1
  have l12 := (base 1 2 (by decide)).1
  have u01 := (base 0 1 (by decide)).2
  have u02 := (base 0 2 (by decide)).2
  have u12 := (base 1 2 (by decide)).2
  have reject {f g : (((Classification.MinimumStress.original M).val).Face)} {a b c x y z : Fin (((Classification.MinimumStress.original M).val).m)} (p : Mark (Classification.MinimumStress.original M).val rev f a b c) (q : Mark (Classification.MinimumStress.original M).val rev g x y z)
      (fail : ¬ ((a=x ∧ b=y ∧ c=z) ∨ (a=y ∧ b=z ∧ c=x) ∨ (a=z ∧ b=x ∧ c=y))) : f≠g :=
    fun eq => fail (cyclic_names M p q eq)
  have lmA := reject A center (by grind)
  have lmB := reject B center (by grind)
  have umE := reject E center (by grind)
  have umF := reject F center (by grind)
  have laE := reject A E (by grind)
  have laF := reject A F (by grind)
  have lbE := reject B E (by grind)
  have lbF := reject B F (by grind)
  have l0E := reject L₀ E (by grind)
  have l0F := reject L₀ F (by grind)
  have u0A := reject U₀ A (by grind)
  have u0B := reject U₀ B (by grind)
  simp only [seven,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,or_false,
    not_or,and_true]
  grind

end
end DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenForm
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Separator.SmallSide DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell DiskCovering.N30.Lower.B16.StarFaceGeometry
open B15.PositiveCells.FourCensus (graphAt)
open scoped BigOperators
abbrev I := Fin 10
abbrev J := Fin 4
abbrev Band := DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.BandAt 10
abbrev Label := Sum I J

structure Form where
  kind : DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind
  active : Finset I
  hops : I→J
  base : Fin 6
  rev : Bool
  rename : J→J
  flip : Bool

def colorAt (F:Form) (i:I) (j:J) : J :=
  F.rename (DiskCovering.N30.Lower.B17.Base16.B16.TenTape.atModel F.kind F.rev F.base.val ((DiskCovering.N30.Lower.B17.Base16.B16.TenTape.prefix F.hops i.val+j.val)%DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length F.kind))
def around (F:Form) (s:I) : Finset J := if s∈F.active then
  (Finset.univ.filter (fun j:J=>j≤F.hops s)).image (colorAt F s) else ∅
def ends (F:Form) (e:J×J) := Finset.univ.filter (fun s:I=>e.1∈around F s ∧ e.2∈around F s)
def shellFaces {V:Type*} [DecidableEq V] (F:Form) (z:I→V) :=
  ((bands F.active).biUnion (fun u=>ears u F.flip)).image (Finset.image z)
def mixed {V:Type*} [DecidableEq V] (F:Form) (z:I→V) (d:J→V) :=
  (bands F.active).image (fun u=>({z u.1,z (u.1+u.2),d (colorAt F u.1 (F.hops u.1))}:Finset V))
def inside {V:Type*} [DecidableEq V] (F:Form) (z:I→V) (d:J→V) :=
  (DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.slots F.kind).biUnion fun e=>
    ((DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.shared F.kind e.1 e.2).image d ∪ (ends F e).image z).image (fun q=>({d e.1,d e.2,q}:Finset V))
def table {V:Type*} [DecidableEq V] (F:Form) (z:I→V) (d:J→V) :=
  (shellFaces F z ∪ mixed F z d) ∪ inside F z d

def code (F:Form) : Finset (Finset Label) := table F Sum.inl Sum.inr

private theorem distribute {α β γ:Type*} [DecidableEq β] [DecidableEq γ] (A:Finset α) (G:α→Finset β) (f:β→γ) :
    (A.biUnion G).image f=A.biUnion (fun a=>(G a).image f) := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨a,ha,ay⟩:=Finset.mem_biUnion.mp hy
    exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image_of_mem _ ay⟩
  · intro h
    obtain ⟨a,ha,hi⟩:=Finset.mem_biUnion.mp h
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hi
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨a,ha,hy⟩)

theorem decode {V:Type*} [DecidableEq V] (F:Form) (z:I→V) (d:J→V) :
    (code F).image (Finset.image (Sum.elim z d))=table F z d := by
  simp only [code,table,shellFaces,mixed,inside,Finset.image_union,distribute,Finset.image_image,
    Function.comp_def,Finset.image_insert,Finset.image_singleton,Sum.elim_inl,Sum.elim_inr]

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=10)
local notation "A" => DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk
local notation "B" => bands A
local notation "s" => site M P hk

include T in
/-- The original sixteen-face disk equals the decoded cyclic contour
form, with one common orientation for every shell band and every ridge. -/
theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=16) :
    ∃(F:Form)(v:J ↪ Fin M.diagram.m)(C:DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.Chart M P hk),
      F.active=A ∧ (F.base.val<DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length F.kind ∧ Function.Bijective F.rename ∧
        (∀i j,graphAt (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask F.kind) (F.rename i) (F.rename j)=graphAt (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask F.kind) i j) ∧ F.rename=id) ∧ DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Physical M F.kind v ∧
      (∑i:I,(F.hops i).val)=DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length F.kind ∧
      (∀i∉A,F.hops i=0) ∧
      (∀e∈DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.slots F.kind,(ends F e).card=2-(DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.shared F.kind e.1 e.2).card) ∧
      (∀i,around F i=DiskCovering.N30.Lower.B17.Base16.B16.TenLocal.sites M P hk v i) ∧
      (∀u∈B,v (colorAt F u.1 (F.hops u.1))=DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.color M P hk C u) ∧
      (faces M.diagram.center (originalBlock M.root)).image Subtype.val=(code F).image (Finset.image (Sum.elim s v)) := by
  obtain ⟨t,v,C,flags,H⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenTable.physical M P T hk hm hb
  obtain ⟨W,hue⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenWalk.physical M P T hk H hm hb
  obtain ⟨base,rev,bound,word⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenTape.standard M P T hk H W
  have num:(DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.mixed M).card+(shellTriangles D).card=10:=by
    have starts:=congrArg Finset.card C.starts
    rw [Finset.card_image_of_injective _ C.distinct,Finset.card_univ,Fintype.card_coe] at starts
    have rim:=H.rimFaces;omega
  have one:=(shell_census M P T hk C hm hb num).2.2.2
  let quad:=(bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk)).filter (fun u=>u.2.val=3)
  let choice:Bool:=if h:quad.Nonempty then flags (Classical.choose h) else false
  have flags_eq (u:Band) (hu:u∈B) : ears u choice=ears u (flags u) := by
    by_cases is3:u.2=3
    · have hit:u∈quad:=Finset.mem_filter.mpr ⟨hu,congrArg Fin.val is3⟩
      have some:quad.Nonempty:=⟨u,hit⟩
      have only:=Finset.card_le_one.mp one _ (Classical.choose_spec some) _ hit
      simp only [choice,dite_eq_left some,only]
    · simp only [ears,ite_eq_right is3]
  let F:Form:=⟨t,A,W.hops,base,rev,id,choice⟩
  have set_eq (i:I) : around F i=DiskCovering.N30.Lower.B17.Base16.B16.TenLocal.sites M P hk v i := by
    by_cases on:i∈A
    · change (if i∈A then _ else _)=_
      rw [ite_eq_left on,←(W.active i on).2.2.1]
      exact Finset.image_congr (fun j h=>(word i j (Finset.mem_filter.mp h).2).symm)
    · change (if i∈A then _ else _)=_
      rw [ite_eq_right on,(W.cold i on).2]
  have color_eq (u:Band) (hu:u∈B) : v (colorAt F u.1 (F.hops u.1))=DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.color M P hk C u := by
    change v (DiskCovering.N30.Lower.B17.Base16.B16.TenTape.atModel _ _ _ _)=_
    rw [←word u.1 (W.hops u.1) le_rfl,W.last,hue]
    exact DiskCovering.N30.Lower.B17.Base16.B16.TenWalk.band_hue M P T hk H hm hb hu
  have tips (e:J×J) : ends F e=DiskCovering.N30.Lower.B17.Base16.B16.TenContour.stations M P hk v e := by
    ext i
    simp only [ends,DiskCovering.N30.Lower.B17.Base16.B16.TenContour.stations,Finset.mem_filter,Finset.mem_univ,true_and,set_eq]
  refine ⟨F,v,C,rfl,⟨bound,Function.bijective_id,fun _ _=>rfl,rfl⟩,H.geometry,W.total,fun i hi=>(W.cold i hi).1,fun e he=>by
    rw [tips];exact DiskCovering.N30.Lower.B17.Base16.B16.TenContour.edge_count M P T hk H e he,set_eq,color_eq,?_⟩
  rw [decode,H.core]
  have sh:shellFaces F s=DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.shapeSet M P hk flags:=by
    apply congrArg (Finset.image (Finset.image s))
    exact Finset.biUnion_congr rfl flags_eq
  have mx:mixed F s v=((bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk)).image) (DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.marked M P hk C) := by
    apply Finset.image_congr
    intro u hu
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.marked,color_eq u hu]
  have inn:inside F s v=DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.facesAt M t v := by
    apply Finset.biUnion_congr rfl
    intro e _
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.on,DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.tips,tips,DiskCovering.N30.Lower.B17.Base16.B16.TenContour.same M P T hk v e]; rfl
  exact (by rw [table,sh,mx,inn])

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenForm
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveNineBill
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveNineModels DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars.Fan DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.TwoFiveStars
open scoped BigOperators
noncomputable section

variable {n : ℕ} {r : ℝ} (D : RadialStrictVoronoiCover n r) (m : Mdl)
variable (T : DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourBill.Frame D (fset m))

private theorem tags (i : R) :
    (T.F i).val={T.v (corners m i).1,T.v (corners m i).2.1,T.v (corners m i).2.2} := by
  simp only [T.tags,fset,Finset.image_insert,Finset.image_singleton]

def dist (e : Edge) := DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (T.v e.1) (T.v e.2)
private theorem canon (a b : V) : dist D m T (edge a b)=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (T.v a) (T.v b) := by
  by_cases h : a≤b
  · simp [edge,DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.edge,dist,min_eq_left h,max_eq_right h]
  · have b' := le_of_not_ge h
    simpa [edge,DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.edge,dist,min_eq_right b',max_eq_left b'] using DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.comm D (T.v b) (T.v a)

def sectorCost (i : R) := ∑j∈fset m i,(role m j:ℝ)*angleAt (T.v j) (T.F i)

private theorem one (hU : D.rho<upperRadius) (i : R) :
    area (T.F i) upperRadius+sectorCost D m T i+product m i (dist D m T)≤
      ((charge m i).cap:ℝ)+(shift m i:ℝ)*Real.pi := by
  let t:=corners m i
  let f:=T.F i
  let a:=T.v t.1;let b:=T.v t.2.1;let c:=T.v t.2.2
  have ids : f.val={a,b,c}:=tags D m T i
  have n:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourBill.neq (ids ▸ f.card)
  have iz:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourBill.neq (show ({t.1,t.2.1,t.2.2}:Finset V).card=3 from (verified m).1 i)
  have aa : a∈f.val:=by rw [ids];simp
  have ab : b∈f.val:=by rw [ids];simp
  have ac : c∈f.val:=by rw [ids];simp
  obtain ⟨pa,pb,pc,qa,qb,qc⟩:=(verified m).2.2.2.1 i
  have paid:=DiskCovering.N30.Lower.B16.K12.TwelveAreaPrice.physical D hU (charge m i) pa pb pc (scalar m i) f aa ab ac n.1 n.2.1 n.2.2
  obtain ⟨_,_,_,s,_,_,_,_⟩:=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.circle_data D hU f aa ab ac n.1 n.2.1 n.2.2
  have A : (role m t.1:ℝ)=((charge m i).a:ℝ)+(shift m i:ℝ):=by exact_mod_cast qa.symm
  have B : (role m t.2.1:ℝ)=((charge m i).b:ℝ)+(shift m i:ℝ):=by exact_mod_cast qb.symm
  have C : (role m t.2.2:ℝ)=(shift m i:ℝ):=by exact_mod_cast qc.symm
  have cost : sectorCost D m T i=
      (role m t.1:ℝ)*angleAt a f+(role m t.2.1:ℝ)*angleAt b f+(role m t.2.2:ℝ)*angleAt c f := by
    change (∑j∈({t.1,t.2.1,t.2.2}:Finset V),(role m j:ℝ)*angleAt (T.v j) f)=_
    simp [a,b,c,iz.1,iz.2.1,iz.2.2,add_assoc]
  rw [cost,A,B,C]
  simp only [product,canon]
  change angleAt a f+angleAt b f+angleAt c f=Real.pi at s
  dsimp only [a,b,c,t,f] at paid s ⊢
  linarith only [paid,congrArg (fun z:ℝ=>(shift m i:ℝ)*z) s]

private theorem named (i : R) (j : V) (name : ∀k,T.v k=T.v j ↔ k=j) :
    (if j∈fset m i then angleAt (T.v j) (T.F i) else 0)=angleAt (T.v j) (T.F i) := by
  by_cases h : j∈fset m i
  · rw [ite_eq_left h]
  · have no : T.v j∉(T.F i).val := by
      rw [T.tags]
      rintro yes
      obtain ⟨k,mem,e⟩:=Finset.mem_image.mp yes
      exact h (((name k).mp e) ▸ mem)
    simp [h,angleAt,no]

private theorem sectors (i : R) : sectorCost D m T i=
    (dx m:ℝ)*angleAt (T.v 12) (T.F i)+(dy m:ℝ)*angleAt (T.v 13) (T.F i)-
      (if 14 ≤ i.val then 0.664*sector D (Finset.univ\Q D) (T.F i) else 0) := by
  let a:=fun j:V=>angleAt (T.v j) (T.F i)
  have component (j : V) : (role m j:ℝ)*a j=
      (dx m:ℝ)*(if j=12 then a j else 0)+(dy m:ℝ)*(if j=13 then a j else 0)-
      (if 14≤j.val then 0.664*a j else 0) := by
    by_cases x:j=12
    · subst j;norm_num [role]
    · by_cases y:j=13
      · subst j;norm_num [role]
      · by_cases out:14≤j.val <;> simp [role,x,y,out]
  change (∑j∈fset m i,(role m j:ℝ)*a j)=_
  rw [Finset.sum_congr rfl (fun j _=>component j),Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ←Finset.mul_sum,←Finset.mul_sum,Finset.sum_ite_eq',Finset.sum_ite_eq',←Finset.sum_filter]
  rw [show (if (12:V)∈fset m i then a 12 else 0)=_ from named D m T i 12 T.unique,
    show (if (13:V)∈fset m i then a 13 else 0)=_ from named D m T i 13 T.otherUnique,(verified m).2.2.1 i]
  by_cases out : 14 ≤ i.val
  · let j:I:=⟨i.val-14,by have h:=i.isLt;omega⟩
    have e : i=DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.rim j:=Fin.ext (by change i.val=14+(i.val-14);omega)
    rw [ite_eq_left out,ite_eq_left out,Finset.sum_singleton,e,T.owner];dsimp only [a];rw [e]
  · simp [out]

private theorem full : Finset.univ.image T.F=layer D (Q D) 3∪layer D (Q D) 2 := by
  rw [←T.central,←T.collar,show (Finset.univ:Finset R)=Finset.univ.image embed∪Finset.univ.image DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.rim by decide,
    Finset.image_union,Finset.image_image,Finset.image_image]
  rfl

private theorem split (w : D.Face→ℝ) :
    (∑i:R,w (T.F i))=(∑f∈layer D (Q D) 3,w f)+∑f∈layer D (Q D) 2,w f := by
  rw [←Finset.sum_image T.injective.injOn,full D m T,Finset.sum_union]
  apply Finset.disjoint_left.mpr
  intro f a b
  have c:=(Finset.mem_filter.mp a).2;have f':=(Finset.mem_filter.mp b).2;omega

private theorem deep_angle {x : Fin D.m} (deep : x∈deepSites D.center) : (∑i:R,angleAt x (T.F i))=2*Real.pi := by
  rw [←Finset.sum_image T.injective.injOn,full D m T]
  apply all_angles D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp deep).1)
  intro f mem
  exact Finset.mem_union_left _ (at_deep D deep ((mem_star _ _).mp mem))

include T in
theorem ceiling (hU : D.rho<upperRadius) : (∑f∈layer D (Q D) 3,area f upperRadius)+
    ∑f∈layer D (Q D) 2,(area f upperRadius-0.664*sector D (Finset.univ\Q D) f)<24.314 := by
  have paid:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>one D m T hU i)
  simp only [Finset.sum_add_distrib,cancel,add_zero,←Finset.sum_mul] at paid
  have hR : (Finset.univ.filter (fun i:R=>14 ≤ i.val)).image T.F=layer D (Q D) 2 := by
    rw [show (Finset.univ.filter (fun i:R=>14 ≤ i.val))=Finset.univ.image DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.rim by decide,Finset.image_image]
    exact T.collar
  let fee (f:D.Face) := 0.664*sector D (Finset.univ\Q D) f
  have returned : (∑i:R,if 14 ≤ i.val then fee (T.F i) else 0)=∑f∈layer D (Q D) 2,fee f := by
    rw [←Finset.sum_filter,←hR,Finset.sum_image T.injective.injOn]
  rw [split D m T (fun f=>area f upperRadius),Finset.sum_congr rfl (fun i _=>sectors D m T i),
    Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    deep_angle D m T T.deep,deep_angle D m T T.otherDeep,returned] at paid
  obtain ⟨plus,bound⟩:=(verified m).2.2.2.2
  have nonneg : 0≤(∑i:R,(shift m i:ℝ))-2*((dx m:ℝ)+(dy m:ℝ)):=by exact_mod_cast plus
  have strict : (∑i:R,((charge m i).cap:ℝ))+(3141593/1000000)*((∑i:R,(shift m i:ℝ))-2*((dx m:ℝ)+(dy m:ℝ)))<24.314 := by
    have h := (Rat.cast_lt (K:=ℝ)).mpr bound
    push_cast at h
    linarith only [h]
  have pi:=mul_le_mul_of_nonneg_right (le_of_lt Real.pi_lt_d6) nonneg
  rw [Finset.sum_sub_distrib]
  dsimp only [fee] at paid
  linarith only [strict,paid,pi]

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveNineBill
end
