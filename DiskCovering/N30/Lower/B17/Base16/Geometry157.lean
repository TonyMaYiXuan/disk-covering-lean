module

public import DiskCovering.N30.Lower.B17.Base16.Geometry156
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Far
open Root (radius)
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.FaceStressModel Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source Energy.Graph.IntegerGram DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.B16.Individual.Hermitian
open scoped Classical
noncomputable section

def phaseIndex (b : Bool) (j : Fin 3) : Fin 3:=if b then ⟨2-j.val,by omega⟩ else j

private theorem swapMark {n : ℕ} {D : RadialStrictVoronoiCover n radius} {f : D.Face} {a b c : Fin D.m}
    (H : Mark D false f a b c) : Mark D true f b a c:=⟨H.side,H.third,H.cb,H.ca⟩

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
variable {C : MinimumCell M w} {six : C.band=.six} {P f g} {F : Double.PairedTen.Six M C six P f g}
variable {rev : Bool} (K : SixPacket M F false rev) (hb : (Classification.MinimumStress.original M).val.B=16)
variable {R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle} {s : Fin R.K} {i : Fin 5} (V : Five R s (actualStart rev i))
local notation "Z" => points M K hb (R:=R) (s:=s)

def front (j : Fin 3) := V.middle (phaseIndex rev j)
def faceWord := [front M V 0,front M V 1,front M V 2,leftName (R:=R) (s:=s) (rev:=rev),rightName (R:=R) (s:=s) (rev:=rev)]

theorem front_mark (j : Fin 3) : Mark (Classification.MinimumStress.original M).val rev (front M V j)
    (ownAt (Classification.MinimumStress.original M).val ((((Classification.MinimumStress.original M).val).boundary.next) C.first) (rawOwner rev i j.val))
    (ownAt (Classification.MinimumStress.original M).val ((((Classification.MinimumStress.original M).val).boundary.next) C.first) (rawOwner rev i (j.val+1))) (R.shell s):=by
  have B:=V.fronts (phaseIndex rev j)
  cases rev
  · simpa [front,phaseIndex,rawOwner,Nat.add_assoc] using B
  · have back:=swapMark B
    change Mark (Classification.MinimumStress.original M).val true _ _ _ _ at back
    have fit:=j.isLt
    have l : actualStart true i+(2-j.val)+1=actualStart true i+(3-j.val):=by omega
    have r : 2-j.val=3-(j.val+1):=by omega
    simpa only [front,phaseIndex,rawOwner,ite_true,Fin.val_mk,l,←r] using back

include V in
theorem flank_marks :
    Mark (Classification.MinimumStress.original M).val rev (leftName (R:=R) (s:=s) (rev:=rev))
      (ownAt (Classification.MinimumStress.original M).val ((((Classification.MinimumStress.original M).val).boundary.next) C.first) (rawOwner rev i 0)) (R.shell s)
      (R.shell (previousSite (R:=R) (s:=s) (rev:=rev))) ∧
    Mark (Classification.MinimumStress.original M).val rev (rightName (R:=R) (s:=s) (rev:=rev)) (R.shell s)
      (ownAt (Classification.MinimumStress.original M).val ((((Classification.MinimumStress.original M).val).boundary.next) C.first) (rawOwner rev i 3))
      (R.shell (followingSite (R:=R) (s:=s) (rev:=rev))):=by
  cases rev
  · exact ⟨by simpa [leftName,previousSite,rawOwner] using V.left,
      by simpa [rightName,followingSite,rawOwner] using V.right⟩
  · exact ⟨by simpa [leftName,previousSite,rawOwner] using swapMark V.right,
      by simpa [rightName,followingSite,rawOwner] using swapMark V.left⟩

theorem face_nodes : (faceWord M V).toFinset=(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.faces R V).toFinset:=by
  cases rev <;>
    (ext x; simp only [faceWord,front,phaseIndex,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.faces,leftName,rightName,
      List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false]; tauto)

include V in
theorem wings :
    CapBill M (z:=Z) 43 (fixedOwner (4+i.val),40,41) (leftName (R:=R) (s:=s) (rev:=rev)) ∧
    CapBill M (z:=Z) 44 (40,fixedOwner ((4+i.val)+3),42) (rightName (R:=R) (s:=s) (rev:=rev)):=by
  obtain ⟨x,u,v,w,y⟩:=extension M K hb (R:=R) (s:=s)
  obtain ⟨l,r⟩:=flank_marks M V
  obtain ⟨sites,_⟩:=read M K hb (R:=R) (s:=s) i
  exact ⟨cap_bill M l (sites 0 (by decide)) x u w,cap_bill M r x (sites 3 (by decide)) v y⟩

include V in
theorem front_rod (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) (hB : M.diagram.B=16)
    (hn : M.diagram.m=30) (two : C.inside=2) (j : Fin 3) : valuation Z (formRod (aff ((4+i.val)+j.val)))≤8*(optimalRadius M.count)^2:=by
  let D := (Classification.MinimumStress.original M).val
  let a₀ := D.boundary.next C.first
  let b:=rawPin rev i j.val
  let ord:=phaseIndex rev j
  have q:=V.fronts ord
  have low : 4≤actualStart rev i ∧ actualStart rev i≤12:=by cases rev <;> dsimp [actualStart] <;> have :=i.isLt <;> omega
  have start : actualStart rev i+ord.val=b:=by cases rev <;> rfl
  have small:=ord.isLt
  have hit:=mark_names q
  have A0 : ownAt D a₀ b∈(V.middle ord).val:=by dsimp only [D,a₀];rw [←start,hit];simp
  have A1 : ownAt D a₀ (b+1)∈(V.middle ord).val:=by dsimp only [D,a₀];rw [←start,hit];simp
  have geom:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.affine M C hB hn S A two b (by omega) (by omega) (V.middle ord) (R.shell s) A0 A1 q.third
    (start ▸ q.ca) (start ▸ q.cb)
  obtain ⟨den,hpin⟩:=read M K hb (R:=R) (s:=s) i
  have first:=den j.val (by have :=j.isLt;omega)
  have last:=den (j.val+1) (by have :=j.isLt;omega)
  rw [←Nat.add_assoc] at last
  have loc:=hpin j.val j.isLt
  have mid:=(extension M K hb (R:=R) (s:=s)).1
  have affine_value : valuation Z (formRod (aff ((4+i.val)+j.val)))=8*sqDist (Z (node 40))
      (SixRing.Bank.other (Z (own ((4+i.val)+j.val))) (Z (own ((4+i.val)+j.val+1))) (Z (pin ((4+i.val)+j.val+1)))):=by
    dsimp only [valuation]
    rw [aff,formRod,incidence_value]
    simp [DiskCovering.N30.Lower.B16.Individual.Hermitian.Incidence.cost,linear,SixRing.Bank.other,sqDist];ring
  rw [affine_value,first,last,loc,mid]
  change 8*sqDist (reflect rev _) (SixRing.Bank.other (reflect rev _) (reflect rev _) (reflect rev _))≤_
  rw [←show ∀p q t,reflect rev (SixRing.Bank.other p q t)=SixRing.Bank.other (reflect rev p) (reflect rev q) (reflect rev t)
    from fun p q t=>reflect_mirror rev p q t,reflect_dist]
  have fit:=j.isLt
  cases rev
  · simpa [rawOwner,rawPin,b,Nat.add_assoc] using mul_le_mul_of_nonneg_left geom (by norm_num : (0:ℝ)≤8)
  · have l : rawOwner true i j.val=b+1:=by dsimp [b,rawPin,rawOwner];omega
    have r : rawOwner true i (j.val+1)=b:=by dsimp [b,rawPin,rawOwner];omega
    have comm (u v p : Point) : SixRing.Bank.other u v p=SixRing.Bank.other v u p:=by dsimp [SixRing.Bank.other];rw [add_comm u.1 v.1,add_comm u.2 v.2]
    rw [l,r,comm];exact mul_le_mul_of_nonneg_left geom (by norm_num)

theorem front_area (j : Fin 3) : valuation Z (triangle (fixedOwner ((4+i.val)+j.val),fixedOwner ((4+i.val)+j.val+1),40))=
    8*B15.PositiveCells.OriginalRows.originalArea M (front M V j):=by
  have m:=front_mark M V j
  have h:=source_area M m
  obtain ⟨sites,_⟩:=read M K hb (R:=R) (s:=s) i
  have first:=sites j.val (by have :=j.isLt;omega)
  have last:=sites (j.val+1) (by have :=j.isLt;omega)
  rw [←Nat.add_assoc] at last
  rw [triangle_value]
  change 4*orient (Z (own ((4+i.val)+j.val))) (Z (own ((4+i.val)+j.val+1))) (Z (node 40))=_
  rw [first,last,(extension M K hb (R:=R) (s:=s)).1]
  change orient (reflect rev (point M C _)) (reflect rev (point M C _)) (placed M rev (R.shell s))/2=_ at h
  linarith only [h]

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Far
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary B15.PositiveCells.ShellFan
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full)
local notation "raw" => DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.tailWord M P T.full Z
local notation "d" => width M P T.full Z.root-1
local notation "l" => Z.seam.val
local notation "q" => DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.fullKey M P T.full Z

def readWord (rev : Bool) (word : List ℕ) := if rev then word.reverse else word

private theorem direction :
    ∃ rev : Bool,DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.representative l (d-l) raw=readWord rev raw ∧
      (if rev then d-l else l)=0 ∧ (if rev then l else d-l)=d := by
  have sides:=Z.flanks
  have room:=Z.seam.isLt
  rcases sides with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · have n : d=0:=by omega
    by_cases order : raw≤((DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.tailWord M P T.full Z).reverse)
    · refine ⟨false,?_,a,by simp;omega⟩
      simp [DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.representative,n,a,min_eq_left order,readWord]
    · refine ⟨true,?_,b,by simp;omega⟩
      simp [DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.representative,n,a,min_eq_right (le_of_not_ge order),readWord]
  · refine ⟨false,?_,a,by simp;omega⟩
    have zero : d=1:=by omega
    simp [DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.representative,a,zero,readWord]
  · refine ⟨true,?_,b,by simp;omega⟩
    simp [DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.representative,a,readWord]

/-- One jointly chosen orientation fixes the side of the ear's extra SOO
and the actual width sequence that the chosen original strip uses. -/
structure Reading (tight : Bool) where
  choice : Installation tight P.size ((DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.fullKey M P T.full Z).1) ((DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.fullKey M P T.full Z).2)
  reflected : Bool
  leftEmpty : (if reflected then d-l else l)=0
  rightWidth : (if reflected then l else d-l)=choice.shape.flank
  «prefix» : (readWord reflected raw).take choice.shape.prefix.length=choice.shape.prefix
  backward : (readWord reflected raw).reverse.take choice.shape.backward.length=choice.shape.backward
  complete : choice.shape.family%2=1 → P.size=choice.shape.minShell
  originalWord : readWord reflected raw=readWord choice.flip ((DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.fullKey M P T.full Z).2)

theorem reading (covered : Subscribed M P T Z) (tight : Bool) : Nonempty (Reading M P T Z tight) := by
  obtain ⟨row⟩:=covered.2 tight
  obtain ⟨rev,orient,left,right⟩:=direction M P T Z
  let flip:=row.flip
  have fields:=of_decide_eq_true row.mounted
  change row.shape.family/2=(if tight then 1 else 0) ∧ ((DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.fullKey M P T.full Z).1)=row.shape.flank ∧
    (flip=true → ((DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.fullKey M P T.full Z).1)=0) ∧ row.shape.minShell≤P.size ∧ (row.shape.family%2=1 → P.size=row.shape.minShell) ∧
    (readWord flip ((DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.fullKey M P T.full Z).2)).take row.shape.prefix.length=row.shape.prefix ∧
    (readWord flip ((DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.fullKey M P T.full Z).2)).reverse.take row.shape.backward.length=row.shape.backward at fields
  obtain ⟨_,side,can,_,all,pre,post⟩:=fields
  change ((DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.fullKey M P T.full Z).2)=readWord rev raw at orient
  let final:=if flip then !rev else rev
  have word : readWord final raw=readWord flip ((DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.fullKey M P T.full Z).2) := by
    rw [orient]
    cases rev <;> cases h : flip <;> simp [final,h,readWord]
  refine ⟨⟨row,final,?_,?_,word.symm ▸ pre,word.symm ▸ post,all,word⟩⟩
  · cases h : flip
    · simpa only [final,h,Bool.false_eq_true,ite_false] using left
    · have n : d=0:=can h
      have room:=Z.seam.isLt
      have z : l=0:=by omega
      simp [final,h,n,z]
  · change d=row.shape.flank at side
    rw [←side]
    cases h : flip
    · simpa only [final,h,Bool.false_eq_true,ite_false] using right
    · have n : d=0:=can h
      have room:=Z.seam.isLt
      have z : l=0:=by omega
      simp [final,h,n,z]

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk
end
