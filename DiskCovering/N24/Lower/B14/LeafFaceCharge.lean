module

public import DiskCovering.N24.Lower.B13.Degree
public import DiskCovering.N24.Lower.B14.LeafRounding
public import DiskCovering.N24.Lower.B14.FacePrices
public import DiskCovering.N24.Lower.B14.DirectedCover

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafFaceCharge
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi B13.OriginalTriangle
open scoped Classical BigOperators
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (site : Fin 24 ↪ Fin D.m)

def label (i : Fin 10) : Fin 24 := Fin.natAdd 14 i

def idx (q : LeafRow) (v : Fin 24) :=
  if h : 14≤v.val then q.index ⟨v.val-14,by have:=v.isLt;omega⟩ else 4

def weight (q : LeafRow) (v : Fin 24) : ℝ := DiskCovering.N24.Lower.B14.SharedPacket.price (idx q v)

def amount (q : LeafRow) (f : D.Face) : ℝ :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f/comparisonRadius^2+
    ∑ i : Fin 10,DiskCovering.N24.Lower.B14.LeafRounding.weight q i*corner f (site (label i))

theorem index_small {q : LeafRow} (ok : leafCheck DiskCovering.N24.Lower.B14.Leaf.actual q=true) (v : Fin 24) : idx q v<14 := by
  unfold idx
  split
  · have h := (of_decide_eq_true ok).2.1 ⟨v.val-14,by have:=v.isLt;omega⟩
    split at h <;> omega
  · decide

theorem index_shell {q : LeafRow} (ok : leafCheck DiskCovering.N24.Lower.B14.Leaf.actual q=true) (v : Fin 24) (notDeep : v≠22) :
    idx q v<11 := by
  unfold idx
  split
  · next hi =>
      have no : v.val-14≠8 := fun h=>notDeep (Fin.ext (by change v.val=22;omega))
      have h := (of_decide_eq_true ok).2.1 ⟨v.val-14,by have:=v.isLt;omega⟩
      simpa only [no,ite_false] using h
  · decide

private theorem same_label {q : LeafRow} (i : Fin 10) : idx q (label i)=q.index i := by
  change (if h : 14≤14+i.val then q.index ⟨(14+i.val)-14,_⟩ else 4)=_
  rw [dite_eq_left (by omega)]
  congr 1
  exact Fin.ext (by change 14+i.val-14=i.val;omega)

private theorem zero_own {q : LeafRow} (v : Fin 24) (h : v.val<14) : weight q v=0 := by
  simp [weight,idx,Nat.not_le_of_gt h,DiskCovering.N24.Lower.B14.SharedPacket.price]

/-- The coefficient of a named original corner is the very same price used
on its complete interior star. The fourteen owner coefficients vanish. -/
theorem corners (q : LeafRow) (f : D.Face) :
    (∑ v : Fin 24,weight q v*corner f (site v))=
    ∑ i : Fin 10,DiskCovering.N24.Lower.B14.LeafRounding.weight q i*corner f (site (label i)) := by
  rw [Fin.sum_univ_add (a:=14) (b:=10)]
  have zero (i : Fin 14) : weight q (Fin.castAdd 10 i)*corner f (site (Fin.castAdd 10 i))=0 := by
    rw [zero_own _ i.isLt,zero_mul]
  simp only [zero,Finset.sum_const_zero,zero_add]
  exact Finset.sum_congr rfl (fun i _=>by
    change (DiskCovering.N24.Lower.B14.SharedPacket.price (idx q (label i)):ℝ)*_ = _
    rw [same_label];rfl)

theorem original_amount (q : LeafRow) {f : D.Face} {a b c : Fin 24}
    (real : f.val={site a,site b,site c}) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    amount D site q f=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f/comparisonRadius^2+
      weight q a*corner f (site a)+weight q b*corner f (site b)+weight q c*corner f (site c) := by
  let T := ({a,b,c} : Finset (Fin 24))
  let k (v : Fin 24) := weight q v*corner f (site v)
  have penalty (v : Fin 24) (miss : v∉T) : k v=0 := by
    have off : site v∉f.val := by
      rw [real]
      simpa only [T,Finset.mem_insert,Finset.mem_singleton,site.injective.eq_iff] using miss
    simp [k,corner,dite_eq_right off]
  have subset : (∑ v : Fin 24,k v)=∑ v∈T,k v :=
    (Finset.sum_subset (Finset.subset_univ T) (fun i _ ni=>penalty i ni)).symm
  have three : (∑ v∈T,k v)=k a+k b+k c := by simp [T,ab,ac,bc,add_assoc]
  unfold amount
  rw [←corners D site q f,show (∑ v : Fin 24,weight q v*corner f (site v))=_ from subset.trans three]
  dsimp [k]; ring

theorem single (hR : R≤comparisonRadius) {q : LeafRow} (ok : leafCheck DiskCovering.N24.Lower.B14.Leaf.actual q=true)
    {f : D.Face} {a b c : Fin 24} (real : f.val={site a,site b,site c}) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    amount D site q f≤(DiskCovering.N24.Lower.B14.Leaf.actual.triangle (idx q a) (idx q b) (idx q c):ℝ)/10^12 := by
  rw [original_amount D site q real ab ac bc]
  exact DiskCovering.N24.Lower.B14.FacePrices.single ⟨_,index_small ok a⟩ ⟨_,index_small ok b⟩ ⟨_,index_small ok c⟩
    D.normalizedCover (B13.Degree.positive_radius D) (by norm_num [comparisonRadius,comparisonQ]) (D.rho_lt.le.trans hR)
    real (site.injective.ne ab) (site.injective.ne ac) (site.injective.ne bc)

theorem pair (hR : R≤comparisonRadius) {q : LeafRow} (ok : leafCheck DiskCovering.N24.Lower.B14.Leaf.actual q=true)
    {f g : D.Face} {a b c e : Fin 24} (F : f.val={site a,site b,site c}) (G : g.val={site a,site b,site e})
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (ae : a≠e) (be : b≠e) (aShell : a≠22) (bShell : b≠22)
    (owner : e.val<14) :
    amount D site q f+amount D site q g≤(DiskCovering.N24.Lower.B14.Leaf.actual.shared (idx q a) (idx q b) (idx q c):ℝ)/10^12 := by
  rw [original_amount D site q F ab ac bc,original_amount D site q G ab ae be,zero_own e owner,zero_mul,add_zero]
  exact DiskCovering.N24.Lower.B14.FacePrices.pair ⟨_,index_shell ok a aShell⟩ ⟨_,index_shell ok b bShell⟩ ⟨_,index_small ok c⟩
    D.normalizedCover (B13.Degree.positive_radius D) (by norm_num [comparisonRadius,comparisonQ]) (D.rho_lt.le.trans hR)
    F G (site.injective.ne ab) (site.injective.ne ac) (site.injective.ne bc)
    (site.injective.ne ae) (site.injective.ne be)

/-- Every charged original face and paired rim incidence uses this very
row's ten prices, including both central shell endpoints of a paired term. -/
structure Prices (q : LeafRow) : Prop where
  one : ∀ (site : Fin 24 ↪ Fin D.m) (f : D.Face) (a b c : Fin 24),
    f.val={site a,site b,site c} → a≠b → a≠c → b≠c →
    amount D site q f≤(DiskCovering.N24.Lower.B14.Leaf.actual.triangle (idx q a) (idx q b) (idx q c):ℝ)/10^12
  two : ∀ (site : Fin 24 ↪ Fin D.m) (f g : D.Face) (a b c e : Fin 24),
    f.val={site a,site b,site c} → g.val={site a,site b,site e} →
    a≠b → a≠c → b≠c → a≠e → b≠e → a≠22 → b≠22 → e.val<14 →
    amount D site q f+amount D site q g≤(DiskCovering.N24.Lower.B14.Leaf.actual.shared (idx q a) (idx q b) (idx q c):ℝ)/10^12

theorem actual (hR : R≤comparisonRadius) {q : LeafRow} (ok : leafCheck DiskCovering.N24.Lower.B14.Leaf.actual q=true) : Prices D q :=
  ⟨fun site _ _ _ _ =>single D site hR ok,fun site _ _ _ _ _ _=>pair D site hR ok⟩

end
end DiskCovering.N24.Lower.B14.LeafFaceCharge
