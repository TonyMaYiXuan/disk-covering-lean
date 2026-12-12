module

public import DiskCovering.N30.Lower.B17.Base16.Geometry155
meta import DiskCovering.N30.Lower.B17.Base16.Geometry155
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Far
open Root (radius)
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.FaceStressModel Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source Energy.Graph.IntegerGram
open scoped Fin.NatCast Fin.CommRing
noncomputable section

def actualStart (rev : Bool) (i : Fin 5) : ℕ:=if rev then 16-(4+i.val) else 4+i.val
def rawOwner (rev : Bool) (i : Fin 5) (v : ℕ) := actualStart rev i+(if rev then 3-v else v)
def rawPin (rev : Bool) (i : Fin 5) (v : ℕ) := actualStart rev i+(if rev then 2-v else v)

theorem position {n : ℕ} (lo : 4≤n) (hi : n≤12) : ∃ rev : Bool, ∃ i : Fin 5, n=actualStart rev i:=by
  by_cases small : n≤8
  · exact ⟨false,⟨n-4,by omega⟩,by dsimp [actualStart];omega⟩
  · exact ⟨true,⟨12-n,by omega⟩,by dsimp [actualStart];omega⟩

private theorem phase : ∀b : Bool,∀i : Fin 5,
    ((List.range 4).all (fun v=>decide ((if b then 3-((4+i.val+v:ℕ):Fin 16) else ((4+i.val+v:ℕ):Fin 16))=
      ((rawOwner b i v:ℕ):Fin 16))))=true ∧
    ((List.range 3).all (fun v=>decide ((if b then 3-((4+i.val+v+1:ℕ):Fin 16) else ((4+i.val+v+1:ℕ):Fin 16)-1)=
      ((rawPin b i v:ℕ):Fin 16))))=true:=by decide +kernel

section
variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m}
variable {R : Ring D a x} {s : Fin R.K} {rev : Bool}
def previousSite := if rev then following R s else previous R s
def followingSite := if rev then previous R s else following R s
def leftName := tipFace R (if rev then s else previous R s)
def rightName := tipFace R (if rev then previous R s else s)
end

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
variable {C : MinimumCell M w} {six : C.band=.six} {P f g} {F : Double.PairedTen.Six M C six P f g}
variable {rev : Bool} (K : SixPacket M F false rev) (hb : (Classification.MinimumStress.original M).val.B=16)
variable {R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle} {s : Fin R.K} {i : Fin 5}
variable (V : Five R s (actualStart rev i))

def tail (v : Site) : Point:=
  if v.val<40 then data M K v
  else if v.val=40 then originalCenter M (R.shell s)
  else if v.val=41 then originalCenter M (R.shell (previousSite (R:=R) (s:=s) (rev:=rev)))
  else if v.val=42 then originalCenter M (R.shell (followingSite (R:=R) (s:=s) (rev:=rev)))
  else if v.val=43 then originalWitness M (leftName (R:=R) (s:=s) (rev:=rev))
  else originalWitness M (rightName (R:=R) (s:=s) (rev:=rev))
def points := circleChart M hb (SixRing.Bank.origin16 M (C:=C) (rev:=rev) hb) rev (tail M K (R:=R) (s:=s))
local notation "Z" => points M K hb (R:=R) (s:=s)

theorem keep (v : Site) (small : v.val<40) : Z v=z M K hb v:=by
  simp only [points,z,circleChart,tail,ite_eq_left small]

theorem extension : Z (node 40)=placed M rev (R.shell s) ∧
    Z (node 41)=placed M rev (R.shell (previousSite (R:=R) (s:=s) (rev:=rev))) ∧
    Z (node 42)=placed M rev (R.shell (followingSite (R:=R) (s:=s) (rev:=rev))) ∧
    Z (node 43)=witness M rev (leftName (R:=R) (s:=s) (rev:=rev)) ∧
    Z (node 44)=witness M rev (rightName (R:=R) (s:=s) (rev:=rev)):=by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem read (i : Fin 5) :
    (∀v,v<4 → Z (own (4+i.val+v))=reflect rev (point M C (rawOwner rev i v))) ∧
    (∀v,v<3 → Z (pin (4+i.val+v+1))=reflect rev (knot M C (rawPin rev i v))) :=by
  have small1 (j : ℕ) : (own j).val<40:=by
    have h : j%16<16:=Nat.mod_lt _ (by decide)
    change (16+j%16)%96<40;rw [Nat.mod_eq_of_lt (by omega)];omega
  have small2 (j : ℕ) : (pin j).val<40:=by
    have h : j%16<16:=Nat.mod_lt _ (by decide)
    change (j%16)%96<40;rw [Nat.mod_eq_of_lt (by omega)];omega
  constructor <;> intro v h
  · rw [keep M K hb _ (small1 _)]
    exact read_owner M K hb _ _ (of_decide_eq_true (List.all_eq_true.mp (phase rev i).1 v (List.mem_range.mpr h)))
  · rw [keep M K hb _ (small2 _)]
    exact read_pin M K hb _ _ (of_decide_eq_true (List.all_eq_true.mp (phase rev i).2 v (List.mem_range.mpr h)))

private theorem codes : ∀i : Fin 5,words[i.val]?=some [4+i.val,0]:=by native_decide

theorem rejected (i : Fin 5) (z : Site→Point) {r : ℝ} (r0 : 0≤r) (rU : r≤(unitCap:ℝ))
    (paid : ∀a∈bills (4+i.val),Fits z r a) (floor : 8*(floorCap:ℝ)≤valuation z objective) : False:=by
  have word:=Option.some.inj ((entry_word i).symm.trans (codes i))
  have key : (entry i).shape=4+i.val:=(List.cons.inj word).1
  have h:=entry_checked i
  unfold checkRow at h
  rw [key] at h
  exact Eight.TwoSite.rejectFor _ z _ r0 rU _ h paid floor

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Far
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open Classification.ShortSeparator Classification.ShortCaps Classification.BoundaryFacePrices
open Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel B15.PositiveCells
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink B15.PositiveCells.ShellFan
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple LongCells.Double LongCells.Double.Source DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price
open Energy.Graph.IntegerGram
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "r" => optimalRadius M.count
variable (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P full)
local notation "root" => DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z

def faceSet (A : Finset (Port M P full)) (B : Finset (Fin P.size)) :=
  (insert (face D root) (A.image (fun p=>atom M P full p.1 p.2) ∪ B.image P.outsideFace)).image (originalFace M)

private theorem transport_injective {n : ℕ} {H J : RadialStrictVoronoiCover n radius} (eq : H=J) :
    Function.Injective (fun f : H.Face=>(eq ▸ f : J.Face)) := by subst J;exact Function.injective_id

theorem count (few : ears D≤1) (A : Finset (Port M P full)) (B : Finset (Fin P.size)) :
    (faceSet M P full Z A B).card=1+A.card+B.card := by
  let mid:=A.image (fun p=>atom M P full p.1 p.2)
  let rim:=B.image P.outsideFace
  let ear:=face D root
  have distinct : Function.Injective (fun p : Port M P full=>atom M P full p.1 p.2) := by
    intro p q same
    exact (runs M P full few).actual.1 (show entry M P full p=entry M P full q from Subtype.ext same)
  have one (f : M.diagram.Face) (h : f∈mid) : (f.val∩Q D).card=1 := by
    obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp h
    exact (Finset.mem_filter.mp (atom_incidence M P full p.1 p.2).2.1).2
  have two (f : M.diagram.Face) (h : f∈rim) : (f.val∩Q D).card=2 := by
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    change ((P.outsideFace i).val∩interiorSites M.diagram.center).card=2
    rw [←full,two_iff_rim M P full]
    exact ⟨i,rfl⟩
  have zero : (ear.val∩Q D).card=0:=(Finset.mem_filter.mp ((pure_iff D ear).mp Z.cap.pure)).2
  have dis : Disjoint mid rim:=Finset.disjoint_left.mpr (by intro f a b;have:=one f a;have:=two f b;omega)
  have free : ear∉mid∪rim := by
    intro h;rcases Finset.mem_union.mp h with hl|hr
    · have:=one ear hl;omega
    · have:=two ear hr;omega
  have inj : Function.Injective (originalFace M) := transport_injective M.trace_initial.symm
  change ((insert ear (mid∪rim)).image (originalFace M)).card=_
  rw [Finset.card_image_of_injective _ inj,Finset.card_insert_of_notMem free,
    Finset.card_union_of_disjoint dis,show mid.card=A.card from Finset.card_image_of_injective _ distinct,
    show rim.card=B.card from Finset.card_image_of_injective _ (rim_faces_injective M P)]
  omega

private theorem away (i : Fin P.size) (t : Fin M.diagram.B) : P.vertex i≠O D t := fun eq=>
  mem_interiorSites.mp (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1)
    (eq ▸ M.diagram.boundary.owner_boundary t)

def Ordinary (p : Port M P full) : Prop :=
  let t:=left M P full p.1 p.2
  let f:=atom M P full p.1 p.2
  f=face D t ∧ Measured M f (O D t) (O D (N D t)) (P.vertex p.1) ∧
    ∀ rev : Bool,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.Mirror M (placed M rev (originalSite M (P.vertex p.1)))
      (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.ownerPoint M rev t) (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.ownerPoint M rev (N D t)) (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.pinPoint M rev t)

private theorem ordinary (few : ears D≤1) (R : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.FourChart.OrdinaryRods M)
    (p : Port M P full) (off : p≠⟨Z.root,Z.seam⟩) : Ordinary M P full p := by
  let i:=p.1
  let j:=p.2
  let t:=left M P full i j
  let f:=atom M P full i j
  have bound:=Z.ordinary i j off
  have addr : t=path D (first M P i) (offset M P full i j.val):=serial_at M P full few i j.val j.isLt.le
  obtain ⟨labels,_,ordered⟩:=atom_incidence M P full i j
  have nxt : right M P full i j=N D t := by
    rcases jump_shape M P full few i j with ⟨_,e,_⟩|⟨two,_,_⟩
    · exact e
    · have:=bound.1;omega
  rw [nxt] at labels ordered
  refine ⟨by change f=face D t;rw [addr];exact bound.2.symm,
    measured M ⟨ordered,by change P.vertex i∈f.val;rw [labels];simp,away M P i _,away M P i _⟩,?_⟩
  intro rev
  have inner : P.vertex i∈M.diagram.interiorSites:=originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1
  exact front_mirror M R (f:=f) (t:=t) inner
    (by change O D t∈f.val;dsimp only [t];rw [labels];simp)
    (by change O D (N D t)∈f.val;rw [labels];simp) (by rw [labels];simp) rev

def Rim (i : Fin P.size) := Measured M (P.outsideFace i) (P.vertex i) (O D (index M P i)) (P.vertex (finRotate P.size i))

private theorem rim (i : Fin P.size) : Rim M P i := by
  let t:=index M P i
  let f:=P.outsideFace i
  let k:=finRotate P.size i
  have labels : f.val={P.vertex i,P.vertex k,O D t} := by
    rw [P.outside_vertices]
    change _={_,_,M.diagram.boundary.owner (index M P _)}
    rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq]
  have center : O D t∈(positiveTriangle f).vertices :=by rw [positiveTriangle_vertices,labels];simp
  have turn:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid M.diagram.normalizedCover f) (P.outside_edge i)
    center (away M P k t).symm (away M P i t).symm
  exact measured M ⟨turn.1,by change P.vertex k∈f.val;rw [labels];simp,(P.consecutive_ne M.diagram.normalizedCover i).symm,away M P k t⟩

/-- An arbitrary choice of original fan ports and SSO rim edges has one
face per selected label, plus the ear. The resulting complementary bill
is evaluated on the same minimizing trace in both circle orientations. -/
structure Paid (hb : (((original M).val).B)=16) : Prop where
  normal : ∀ p : Port M P full,p≠⟨Z.root,Z.seam⟩ → Ordinary M P full p
  outside : ∀ i : Fin P.size,Rim M P i
  area : ∀ (A : Finset (Port M P full)) (B : Finset (Fin P.size)) (s : Fin 16) (rev : Bool) (y : Site→Point),
    let whole:=valuation (circleChart M hb s rev y) (cycle own)
    let used:=8*∑f∈faceSet M P full Z A B,B15.PositiveCells.OriginalRows.originalArea M f
    0≤whole-used ∧ whole-used≤8*((42-(1+A.card+B.card):ℕ):ℝ)*(triCap:ℝ)*r^2

theorem pay (hm : M.diagram.m=30) (hb : (((original M).val).B)=16) (few : ears D≤1) (R : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.FourChart.OrdinaryRods M) :
    Paid M P full Z hb := by
  refine ⟨ordinary M P full Z few R,rim M P,?_⟩
  intro A B s rev y
  let F:=faceSet M P full Z A B
  have up:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.residual42 M hm hb s rev y F
  have amount : F.card=1+A.card+B.card := count M P full Z few A B
  rw [amount] at up
  refine ⟨?_,up⟩
  have whole:=owner_total M hb s rev y
  have rest:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) (fun f _ _=>LongCells.SixPlain.nonneg M f)
  rw [whole]
  linarith only [rest]

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk
end
