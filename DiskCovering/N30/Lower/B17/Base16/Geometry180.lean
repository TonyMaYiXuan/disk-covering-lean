module

public import DiskCovering.N30.Lower.B17.Base16.Geometry014
meta import DiskCovering.N30.Lower.B17.Base16.Geometry014
public import DiskCovering.N30.Lower.B17.Base16.Geometry179
meta import DiskCovering.N30.Lower.B17.Base16.Geometry179
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.Domain
open DiskCovering.Geometry.Basic (length)

def alphabet (i : ℕ) : List ℕ:=if i=4 then [3] else [0,1,2]

def wordsFrom : ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,total=>if total=0 then [[]] else []
  | slots+1,i,total=>(alphabet i).flatMap (fun a=>
    if a≤total then (wordsFrom slots (i+1) (total-a)).map (a::·) else [])

theorem represented (w : List ℕ) (i : ℕ)
    (allowed : ∀j : ℕ, j<w.length → w[j]!∈alphabet (i+j)) : w∈wordsFrom w.length i w.sum:=by
  induction w generalizing i with
  | nil=>simp [wordsFrom]
  | cons a v ih=>
    have ha : a∈alphabet i:=by simpa using allowed 0 (by simp)
    have tail : ∀j : ℕ,j<v.length → v[j]!∈alphabet ((i+1)+j):=by
      intro j hj
      simpa only [List.getElem!_cons_succ,Nat.add_assoc,Nat.add_comm 1 j] using
        allowed (j+1) (by simpa using hj)
    simp only [List.length_cons,List.sum_cons,wordsFrom]
    apply List.mem_flatMap.mpr
    refine ⟨a,ha,?_⟩
    rw [ite_eq_left (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    exact List.mem_map.mpr ⟨v,ih (i+1) tail,rfl⟩

def checkSize (k : ℕ) := (wordsFrom k 0 16).all (fun w=>receipt w || receipt (opposite w))
set_option maxRecDepth 10000 in
theorem size_ten : checkSize 10=true:=by native_decide
set_option maxRecDepth 10000 in
theorem size_eleven : checkSize 11=true:=by native_decide
set_option maxRecDepth 10000 in
theorem size_twelve : checkSize 12=true:=by native_decide

theorem resolved {w : List ℕ} (k : 10≤w.length ∧ w.length≤12) (mass : w.sum=16)
    (allowed : ∀j : ℕ,j<w.length → w[j]!∈alphabet j) :
    receipt w=true ∨ receipt (opposite w)=true:=by
  have ok : checkSize w.length=true:=by
    rcases (show w.length=10 ∨ w.length=11 ∨ w.length=12 by omega) with e|e|e
    · exact e ▸ size_ten
    · exact e ▸ size_eleven
    · exact e ▸ size_twelve
  apply Bool.or_eq_true_iff.mp
  exact List.all_eq_true.mp ok w (mass ▸ represented w 0 (by simpa using allowed))

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.Domain
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four
open DiskCovering.N30.Lower.B16.OneEar (Shape)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel Classification.B17Profile.Outer.SeventeenProfile
open B15.PositiveCells DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.B16.LongCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple

def prices := DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists Row.check [
  ⟨Block000.rows,Block000.checked⟩,
  ⟨Block001.rows,Block001.checked⟩,
  ⟨Block002.rows,Block002.checked⟩,
  ⟨Block003.rows,Block003.checked⟩,
  ⟨Block004.rows,Block004.checked⟩,
  ⟨Block005.rows,Block005.checked⟩,
  ⟨Block006.rows,Block006.checked⟩,
  ⟨Block007.rows,Block007.checked⟩,
  ⟨Block008.rows,Block008.checked⟩,
  ⟨Block009.rows,Block009.checked⟩]

def linked (s : Shape) : Bool :=
  if s.family≤1 then
    let id:=s.ordinal+(if s.family=1 then 1765 else 0)
    if h : id<prices.val.size then
      let p:=prices.val.get ⟨id,h⟩
      decide (s.family=(if p.entire then 1 else 0) ∧ p.flank=s.flank ∧ p.size=s.minShell ∧
        p.forward=s.prefix ∧ p.backward=s.backward ∧ (p.entire=true → p.forward.length+1=s.minShell))
    else false
  else true

set_option maxRecDepth 100000 in
private theorem all_bound : (List.ofFn (fun i : Fin DiskCovering.N30.Lower.B17.Base16.B16.OneEar.table.val.size=>linked (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.table.val.get i))).all id=true := by
  native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full)
local notation "kernel" => DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple.originalFace M (Classification.EighteenFan.OuterPairs.atom M P T.full Z.root Z.seam)
local notation "ear" => DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple.originalFace M (Classification.BoundaryFacePrices.face M.diagram (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P T.full Z))

/-- The subscribed four-rod source creates a contradiction in its own
reading, whether the price uses the entire annulus or only the two arms. -/
theorem impossible (hm : M.diagram.m=30) (hb : M.diagram.B=16) (hg : (((original M).val).B)=16) (few : ears M.diagram≤1)
    (physical : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Paid M P T.full Z hg) (unit : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.UnitRootRods M kernel)
    (gauge : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Reading M P T Z false)
    (base : ∀ u : DiskCovering.N30.Lower.B16.Leaf.Price.Site→DiskCovering.N30.Lower.B16.Leaf.Price.Site,(∀ i : DiskCovering.N30.Lower.B16.Leaf.Price.Site,i.val<35 → u i=i) →
      (∀ i : DiskCovering.N30.Lower.B16.Leaf.Price.Site,32 ≤ i.val → 32≤(u i).val) →
      Foundation M (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole.originalChart M P T Z hg gauge.reflected ∘ u) ear kernel) : False := by
  have ok:=List.all_eq_true.mp all_bound _ (List.mem_ofFn.mpr ⟨gauge.choice.index,rfl⟩)
  change linked (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.table.val.get gauge.choice.index)=true at ok
  rw [gauge.choice.registered] at ok
  have fields:=of_decide_eq_true gauge.choice.mounted
  have parity : gauge.choice.shape.family/2=0:=fields.1
  simp only [linked,ite_eq_left (show gauge.choice.shape.family≤1 by omega)] at ok
  by_cases valid : gauge.choice.shape.ordinal+(if gauge.choice.shape.family=1 then 1765 else 0)<prices.val.size
  · rw [dite_eq_left valid] at ok
    let i : Fin prices.val.size:=⟨_,valid⟩
    obtain ⟨kind,side,_,fw,bw,length⟩:=of_decide_eq_true ok
    exact discharge M P T Z hm hb hg few physical unit gauge base (prices.val.get i) (prices.property i)
      kind side fw bw length
  · rw [dite_eq_right valid] at ok
    contradiction

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four
end
