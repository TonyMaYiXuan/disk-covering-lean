module

public import DiskCovering.N24.Lower.B15.Rings.Price
public import DiskCovering.N24.Lower.B15.Rings.OriginalMesh
public import DiskCovering.N24.Lower.B14.FacePrices

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.OriginalPrices
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.N24.Lower.B14 B13.OriginalTriangle
open scoped BigOperators Classical
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (site : Fin 9→Fin D.m) (c : ℕ)

def fees (f : D.Face) := ∑ k : Fin 9,weight c k.val*corner f (site k)
def norm (f : D.Face) := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f/comparisonRadius^2
def amount (f : D.Face) := norm D f+fees D site c f
def charge (f : D.Face) := amount D site c f*10^12

private theorem valid_slot (ok : validCode c=true) (i : Fin 9) :
    slot c i.val < if i.val=8 then 14 else 11 :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i.val (List.mem_range.mpr i.isLt))

def p14 (ok : validCode c=true) (i : Fin 9) : Fin 14 :=
  ⟨slot c i.val,by have v:=valid_slot c ok i;split at v <;> omega⟩
def p11 (ok : validCode c=true) (i : Fin 9) (shell : i.val<8) : Fin 11 :=
  ⟨slot c i.val,by simpa only [ite_eq_right (Nat.ne_of_lt shell)] using valid_slot c ok i⟩

theorem restrict (S : Finset (Fin 9)) (f : D.Face) (sites : ∀ k,site k∈f.val → k∈S) :
    fees D site c f=∑ k∈S,(weight c k:ℝ)*corner f (site k) := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ off
  have absent : site k∉f.val:=fun yes=>off (sites k yes)
  rw [corner,dite_eq_right absent,mul_zero]

private theorem onThree (inj : Function.Injective site) {a b e : Fin 9} {f : D.Face}
    (shape : f.val={site a,site b,site e}) (ab : a≠b) (ae : a≠e) (be : b≠e) :
    amount D site c f=
      norm D f+(weight c a:ℝ)*corner f (site a)+
      (weight c b:ℝ)*corner f (site b)+(weight c e:ℝ)*corner f (site e) := by
  have cover (k) (m : site k∈f.val) : k∈({a,b,e}:Finset (Fin 9)) := by
    rw [shape] at m
    simpa only [Finset.mem_insert,Finset.mem_singleton,inj.eq_iff] using m
  rw [amount,restrict D site c _ _ cover]
  simp [ab,ae,be,add_assoc]

private theorem onTwo (inj : Function.Injective site) {a b : Fin 9} {f : D.Face} {o : Fin D.m}
    (shape : f.val={site a,site b,o}) (ab : a≠b) (owner : ∀ k,site k≠o) :
    amount D site c f=
      norm D f+(weight c a:ℝ)*corner f (site a)+
      (weight c b:ℝ)*corner f (site b) := by
  have cover (k) (m : site k∈f.val) : k∈({a,b}:Finset (Fin 9)) := by
    rw [shape] at m
    simpa only [Finset.mem_insert,Finset.mem_singleton,inj.eq_iff,owner k,or_false] using m
  rw [amount,restrict D site c _ _ cover]
  simp [ab,add_assoc]

theorem three (hu : D.rho≤comparisonRadius) (inj : Function.Injective site) (ok : validCode c=true)
    {a b e : Fin 9} {f : D.Face} (shape : f.val={site a,site b,site e}) (ab : a≠b) (ae : a≠e) (be : b≠e) :
    charge D site c f≤(B14.Leaf.actual.triangle (slot c a) (slot c b) (slot c e):ℝ) := by
  have H:=B14.FacePrices.single (p14 c ok a) (p14 c ok b) (p14 c ok e) D.normalizedCover
    (B13.Degree.positive_radius D) ((B13.Degree.positive_radius D).trans_le hu) hu
    shape (inj.ne ab) (inj.ne ae) (inj.ne be)
  rw [charge,onThree D site c inj shape ab ae be,norm]
  change _/_^2+(weight c a:ℝ)*_+(weight c b:ℝ)*_+
    (weight c e:ℝ)*_≤(B14.Leaf.actual.triangle (slot c a) (slot c b) (slot c e):ℝ)/10^12 at H
  linarith only [H]

theorem two (hu : D.rho≤comparisonRadius) (inj : Function.Injective site) (ok : validCode c=true)
    {a b : Fin 9} {f : D.Face} {o : Fin D.m} (shape : f.val={site a,site b,o}) (ab : a≠b) (owner : ∀ k,site k≠o) :
    charge D site c f≤(B14.Leaf.actual.triangle (slot c a) (slot c b) 4:ℝ) := by
  have H:=B14.FacePrices.single (p14 c ok a) (p14 c ok b) 4 D.normalizedCover
    (B13.Degree.positive_radius D) ((B13.Degree.positive_radius D).trans_le hu) hu
    shape (inj.ne ab) (owner a) (owner b)
  have zero : B14.SharedPacket.price (4:Fin 14)=0:=by norm_num [B14.SharedPacket.price]
  simp only [zero,Rat.cast_zero,zero_mul,add_zero] at H
  rw [charge,onTwo D site c inj shape ab owner,norm]
  change _/_^2+(weight c a:ℝ)*_+(weight c b:ℝ)*_≤
    (B14.Leaf.actual.triangle (slot c a) (slot c b) 4:ℝ)/10^12 at H
  linarith only [H]

theorem shared (hu : D.rho≤comparisonRadius) (inj : Function.Injective site) (ok : validCode c=true)
    {a b e : Fin 9} {f g : D.Face} {o : Fin D.m} (shape : f.val={site a,site b,site e})
    (across : g.val={site a,site b,o}) (ab : a≠b) (ae : a≠e) (be : b≠e)
    (owner : ∀ k,site k≠o) (ar : a.val<8) (br : b.val<8) :
    charge D site c f+charge D site c g≤(B14.Leaf.actual.shared (slot c a) (slot c b) (slot c e):ℝ) := by
  have H:=B14.FacePrices.pair (p11 c ok a ar) (p11 c ok b br) (p14 c ok e) D.normalizedCover
    (B13.Degree.positive_radius D) ((B13.Degree.positive_radius D).trans_le hu) hu
    shape across (inj.ne ab) (inj.ne ae) (inj.ne be) (owner a) (owner b)
  rw [charge,charge,onThree D site c inj shape ab ae be,onTwo D site c inj across ab owner,norm,norm]
  change _/_^2+(weight c a:ℝ)*_+(weight c b:ℝ)*_+
    (weight c e:ℝ)*_+(_/_^2+(weight c a:ℝ)*_+(weight c b:ℝ)*_)≤
    (B14.Leaf.actual.shared (slot c a) (slot c b) (slot c e):ℝ)/10^12 at H
  linarith only [H]


end
end DiskCovering.N24.Lower.B15.Rings.OriginalPrices
