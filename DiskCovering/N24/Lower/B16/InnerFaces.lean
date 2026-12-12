module

public import DiskCovering.N24.Lower.B14.FacePrices
public import DiskCovering.N24.Lower.B16.OuterLedger
public import DiskCovering.N24.Lower.B16.CoreFamilies
meta import DiskCovering.N24.Lower.B14.FacePrices
meta import DiskCovering.N24.Lower.B16.OuterLedger
meta import DiskCovering.N24.Lower.B16.CoreFamilies

@[expose] public section

namespace DiskCovering.N24.Lower.B16.InnerFaces
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N24.Lower.B16.Profile DiskCovering.N24.Lower.B14 B13.OriginalTriangle DiskCovering.N24.Lower.B16.CoreFamilies
open scoped Classical BigOperators
noncomputable section

private theorem nonpos_sum {α : Type*} (xs : List α) (s : α→ℝ) (hs : ∀ x∈xs,s x≤0) :
    (xs.map s).sum≤0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    have head:=hs x List.mem_cons_self
    have tail:=ih (fun y hy=>hs y (List.mem_cons_of_mem _ hy))
    linarith only [head,tail]

private theorem sum_le_term {α : Type*} (xs : List α) (s : α→ℝ) (hs : ∀ x∈xs,s x≤0) :
    ∀ x∈xs,(xs.map s).sum≤s x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro x hx
    have head:=hs a List.mem_cons_self
    have tail:=fun y hy=>hs y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|mem
    · linarith only [nonpos_sum xs s tail]
    · linarith only [head,ih tail x mem]

private theorem floor_bound {A : ℝ} (xs : List ℤ) (full : ℤ) (h : A≤(full:ℝ))
    (each : ∀ v∈xs,A≤(v:ℝ)) : A≤(xs.foldl min full:ℤ) := by
  induction xs generalizing full with
  | nil => exact h
  | cons v xs ih =>
    apply ih (min full v)
    · rw [Int.cast_min]
      exact le_min h (each v List.mem_cons_self)
    · exact fun y hy=>each y (List.mem_cons_of_mem _ hy)

private theorem map_sub {α : Type*} (xs : List α) (q : α→ℝ) (z : α→ℤ) :
    (xs.map (fun t=>q t-(z t:ℝ))).sum=(xs.map q).sum-((xs.map z).sum:ℝ) := by
  induction xs with
  | nil => simp
  | cons s xs ih => simp only [List.map_cons,List.sum_cons,Int.cast_add,ih];ring

/-- A central triangle may have several original shell sides. The minimum
can pair it with any one, and the other outside faces retain their own caps. -/
theorem local_bound (g : Face) (c : Cut) (centralCharge : ℝ) (outerCharge : Side→ℝ)
    (full : centralCharge≤(B14.Leaf.actual.triangle (atSite c g.a) (atSite c g.b) (atSite c g.c):ℝ))
    (rim : ∀ t∈sides g,outerCharge t≤(B14.Leaf.actual.triangle (atSite c t.1) (atSite c t.2.1) 4:ℝ))
    (paired : ∀ t∈sides g,centralCharge+outerCharge t≤(B14.Leaf.actual.shared (atSite c t.1)
      (atSite c t.2.1) (atSite c t.2.2):ℝ)) :
    centralCharge+((sides g).map outerCharge).sum≤(central B14.Leaf.actual c g:ℝ) := by
  let L:=sides g
  let U (t : Side):=B14.Leaf.actual.triangle (atSite c t.1) (atSite c t.2.1) 4
  let H (t : Side):=B14.Leaf.actual.shared (atSite c t.1) (atSite c t.2.1) (atSite c t.2.2)
  let s (t : Side):=outerCharge t-(U t:ℝ)
  have neg (t) (ht : t∈L) : s t≤0:=sub_nonpos.mpr (rim t ht)
  have sum:=map_sub L outerCharge U
  change (L.map s).sum=_ at sum
  let A:=centralCharge+(L.map s).sum
  have priced:=floor_bound (A:=A) (L.map (fun t=>H t-U t))
    (B14.Leaf.actual.triangle (atSite c g.a) (atSite c g.b) (atSite c g.c)) (by
    dsimp only [A]
    linarith only [full,nonpos_sum L s neg]) (by
    rintro v hv
    obtain ⟨t,mem,rfl⟩:=List.mem_map.mp hv
    rw [Int.cast_sub]
    have tail:=sum_le_term L s neg t mem
    dsimp only [A,s,H,U] at tail ⊢
    linarith only [tail,paired t mem])
  rw [DiskCovering.N24.Lower.B16.Profile.central, Int.cast_add]
  dsimp only [A] at priced
  linarith only [priced,sum]

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (site : I→Fin D.m)
    (c : Cut)

def charge (f : D.Face) := DiskCovering.N24.Lower.B16.OuterLedger.amount D site c f*10^12

private theorem restrict (S : Finset I) (f : D.Face) (sites : ∀ k,site k∈f.val → k∈S) :
    DiskCovering.N24.Lower.B16.OuterLedger.fees D site c f=∑ k∈S,(DiskCovering.N24.Lower.B16.OuterLedger.weight c k:ℝ)*corner f (site k) := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ off
  have absent : site k∉f.val:=fun yes=>off (sites k yes)
  rw [corner,dite_eq_right absent,mul_zero]

private theorem onThree (inj : Function.Injective site) {a b e : I} {f : D.Face}
    (shape : f.val={site a,site b,site e}) (ab : a≠b) (ae : a≠e) (be : b≠e) :
    DiskCovering.N24.Lower.B16.OuterLedger.amount D site c f=
      DiskCovering.N24.Lower.B16.CapBoundary.normalized D f+(DiskCovering.N24.Lower.B16.OuterLedger.weight c a:ℝ)*corner f (site a)+
      (DiskCovering.N24.Lower.B16.OuterLedger.weight c b:ℝ)*corner f (site b)+(DiskCovering.N24.Lower.B16.OuterLedger.weight c e:ℝ)*corner f (site e) := by
  have cover (k) (m : site k∈f.val) : k∈({a,b,e}:Finset I) := by
    rw [shape] at m
    simpa only [Finset.mem_insert,Finset.mem_singleton,inj.eq_iff] using m
  rw [DiskCovering.N24.Lower.B16.OuterLedger.amount,restrict D site c _ _ cover]
  simp [ab,ae,be,add_assoc]

private theorem onTwo (inj : Function.Injective site) {a b : I} {f : D.Face} {o : Fin D.m}
    (shape : f.val={site a,site b,o}) (ab : a≠b) (owner : ∀ k,site k≠o) :
    DiskCovering.N24.Lower.B16.OuterLedger.amount D site c f=
      DiskCovering.N24.Lower.B16.CapBoundary.normalized D f+(DiskCovering.N24.Lower.B16.OuterLedger.weight c a:ℝ)*corner f (site a)+
      (DiskCovering.N24.Lower.B16.OuterLedger.weight c b:ℝ)*corner f (site b) := by
  have cover (k) (m : site k∈f.val) : k∈({a,b}:Finset I) := by
    rw [shape] at m
    simpa only [Finset.mem_insert,Finset.mem_singleton,inj.eq_iff,owner k,or_false] using m
  rw [DiskCovering.N24.Lower.B16.OuterLedger.amount,restrict D site c _ _ cover]
  simp [ab,add_assoc]

def p14 (ok : DiskCovering.N24.Lower.B16.OuterLedger.Valid c) (a : I) : Fin 14 :=
  ⟨atSite c a,by have b:=ok.2 a;split at b <;> omega⟩

def p11 (ok : DiskCovering.N24.Lower.B16.OuterLedger.Valid c) (a : I) (ar : a.val<7) : Fin 11 :=
  ⟨atSite c a,by simpa only [ite_eq_right (Nat.ne_of_lt ar)] using ok.2 a⟩

theorem three (hu : D.rho≤comparisonRadius) (inj : Function.Injective site) (ok : DiskCovering.N24.Lower.B16.OuterLedger.Valid c)
    {a b e : I} {f : D.Face} (shape : f.val={site a,site b,site e}) (ab : a≠b) (ae : a≠e) (be : b≠e) :
    charge D site c f≤(B14.Leaf.actual.triangle (atSite c a) (atSite c b) (atSite c e):ℝ) := by
  have H:=B14.FacePrices.single (p14 c ok a) (p14 c ok b) (p14 c ok e) D.normalizedCover
    (B13.Degree.positive_radius D) ((B13.Degree.positive_radius D).trans_le hu) hu
    shape (inj.ne ab) (inj.ne ae) (inj.ne be)
  rw [charge,onThree D site c inj shape ab ae be,DiskCovering.N24.Lower.B16.CapBoundary.normalized]
  change _/_^2+(DiskCovering.N24.Lower.B16.OuterLedger.weight c a:ℝ)*_+(DiskCovering.N24.Lower.B16.OuterLedger.weight c b:ℝ)*_+
    (DiskCovering.N24.Lower.B16.OuterLedger.weight c e:ℝ)*_≤(B14.Leaf.actual.triangle (atSite c a) (atSite c b) (atSite c e):ℝ)/10^12 at H
  linarith only [H]

theorem two (hu : D.rho≤comparisonRadius) (inj : Function.Injective site) (ok : DiskCovering.N24.Lower.B16.OuterLedger.Valid c)
    {a b : I} {f : D.Face} {o : Fin D.m} (shape : f.val={site a,site b,o}) (ab : a≠b) (owner : ∀ k,site k≠o) :
    charge D site c f≤(B14.Leaf.actual.triangle (atSite c a) (atSite c b) 4:ℝ) := by
  have H:=B14.FacePrices.single (p14 c ok a) (p14 c ok b) 4 D.normalizedCover
    (B13.Degree.positive_radius D) ((B13.Degree.positive_radius D).trans_le hu) hu
    shape (inj.ne ab) (owner a) (owner b)
  have zero : B14.SharedPacket.price (4:Fin 14)=0:=by norm_num [B14.SharedPacket.price]
  simp only [zero,Rat.cast_zero,zero_mul,add_zero] at H
  rw [charge,onTwo D site c inj shape ab owner,DiskCovering.N24.Lower.B16.CapBoundary.normalized]
  change _/_^2+(DiskCovering.N24.Lower.B16.OuterLedger.weight c a:ℝ)*_+(DiskCovering.N24.Lower.B16.OuterLedger.weight c b:ℝ)*_≤
    (B14.Leaf.actual.triangle (atSite c a) (atSite c b) 4:ℝ)/10^12 at H
  linarith only [H]

theorem shared (hu : D.rho≤comparisonRadius) (inj : Function.Injective site) (ok : DiskCovering.N24.Lower.B16.OuterLedger.Valid c)
    {a b e : I} {f g : D.Face} {o : Fin D.m} (shape : f.val={site a,site b,site e})
    (across : g.val={site a,site b,o}) (ab : a≠b) (ae : a≠e) (be : b≠e)
    (owner : ∀ k,site k≠o) (ar : a.val<7) (br : b.val<7) :
    charge D site c f+charge D site c g≤(B14.Leaf.actual.shared (atSite c a) (atSite c b) (atSite c e):ℝ) := by
  have H:=B14.FacePrices.pair (p11 c ok a ar) (p11 c ok b br) (p14 c ok e) D.normalizedCover
    (B13.Degree.positive_radius D) ((B13.Degree.positive_radius D).trans_le hu) hu
    shape across (inj.ne ab) (inj.ne ae) (inj.ne be) (owner a) (owner b)
  rw [charge,charge,onThree D site c inj shape ab ae be,onTwo D site c inj across ab owner,DiskCovering.N24.Lower.B16.CapBoundary.normalized,DiskCovering.N24.Lower.B16.CapBoundary.normalized]
  change _/_^2+(DiskCovering.N24.Lower.B16.OuterLedger.weight c a:ℝ)*_+(DiskCovering.N24.Lower.B16.OuterLedger.weight c b:ℝ)*_+
    (DiskCovering.N24.Lower.B16.OuterLedger.weight c e:ℝ)*_+(_/_^2+(DiskCovering.N24.Lower.B16.OuterLedger.weight c a:ℝ)*_+(DiskCovering.N24.Lower.B16.OuterLedger.weight c b:ℝ)*_)≤
    (B14.Leaf.actual.shared (atSite c a) (atSite c b) (atSite c e):ℝ)/10^12 at H
  linarith only [H]

def rootSide (t : Side) : Fin 7 :=
  ⟨if (t.1.val+1)%7=t.2.1.val then t.1.val%7 else t.2.1.val%7,by split <;> omega⟩

/-- Each of the twelve canonical core families has precisely the seven
different rim edges. No central face or rim-side pair is charged twice. -/
theorem shape_book : ∀ i : Fin 12,
    ((source i).faces.map onSites).Nodup ∧ (source i).faces.length=7 ∧
    (∀ g∈(source i).faces,g.a<g.b ∧ g.b<g.c) ∧
    (((source i).faces.flatMap sides).map rootSide).Perm (List.finRange 7) := by native_decide

theorem side_coords {g : Face} {t : Side} (m : t∈sides g) :
    (t=(g.a,g.b,g.c) ∨ t=(g.a,g.c,g.b) ∨ t=(g.b,g.c,g.a)) ∧
    t.1.val<7 ∧ t.2.1.val<7 ∧ ((t.1.val+1)%7=t.2.1.val ∨ (t.2.1.val+1)%7=t.1.val) := by
  obtain ⟨list,mark⟩:=List.mem_filter.mp m
  exact ⟨by simpa only [List.mem_cons,List.not_mem_nil,or_false] using list,of_decide_eq_true mark⟩

structure Rows (C : ActualAnnulus D) (family : Fin 12) where
  core : Face→D.Face
  rim : Side→D.Face
  guard : Side→Fin D.m
  actual_core : ∀ g∈(source family).faces,(core g).val={site g.a,site g.b,site g.c}
  actual_rim : ∀ g∈(source family).faces,∀ t∈sides g,(rim t).val={site t.1,site t.2.1,guard t}
  outside : ∀ t k,site k≠guard t
  core_sum : ∀ q : D.Face→ℝ,((source family).faces.map (fun g=>q (core g))).sum=∑ f∈DiskCovering.N24.Lower.B16.CentralStarBudget.patch D C,q f
  rim_sum : ∀ q : D.Face→ℝ,(((source family).faces.flatMap sides).map (fun t=>q (rim t))).sum=
    ∑ i : Fin C.rim.size,q (C.rim.outsideFace i)

private theorem mapGroups {α β : Type*} (xs : List α) (ys : α→List β) (v : α→ℝ) (u : β→ℝ) :
    (xs.map (fun x=>v x+((ys x).map u).sum)).sum=
      (xs.map v).sum+((xs.flatMap ys).map u).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,ih]
    ring

private theorem sum_rows {α : Type*} (xs : List α) (v : α→ℝ) (u : α→ℤ) (hu : ∀ x∈xs,v x≤(u x:ℝ)) :
    (xs.map v).sum≤((xs.map u).sum:ℝ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.map_cons,List.sum_cons,Int.cast_add] using
      add_le_add (hu x List.mem_cons_self) (ih (fun y hy=>hu y (List.mem_cons_of_mem _ hy)))

theorem capacity (C : ActualAnnulus D) (i : Fin 12) (hu : D.rho≤comparisonRadius) (inj : Function.Injective site)
    (ok : DiskCovering.N24.Lower.B16.OuterLedger.Valid c) (rows : Rows D site C i) : DiskCovering.N24.Lower.B16.OuterLedger.inner D C site c≤
      (((source i).faces.map (central B14.Leaf.actual c)).sum:ℝ)/10^12 := by
  let q:=charge D site c
  have row (g : Face) (m : g∈(source i).faces) :
      q (rows.core g)+((sides g).map (fun t=>q (rows.rim t))).sum≤(central B14.Leaf.actual c g:ℝ) := by
    obtain ⟨lt1,lt2⟩:=(shape_book i).2.2.1 g m
    have full:=rows.actual_core g m
    apply local_bound g c
    · exact three D site c hu inj ok full lt1.ne (lt1.trans lt2).ne lt2.ne
    · intro t mt
      have u:=side_coords mt
      have ne : t.1≠t.2.1 := by
        rcases u.1 with rfl|rfl|rfl
        exacts [lt1.ne,(lt1.trans lt2).ne,lt2.ne]
      exact two D site c hu inj ok (rows.actual_rim g m t mt) ne (rows.outside t)
    · intro t mt
      obtain ⟨which,ar,br,_⟩:=side_coords mt
      apply shared D site c hu inj ok _ (rows.actual_rim g m t mt) _ _ _ (rows.outside t) ar br
      · rcases which with rfl|rfl|rfl
        all_goals rw [full]
        all_goals
          ext k
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
      all_goals rcases which with rfl|rfl|rfl <;>
        first | exact lt1.ne | exact lt2.ne | exact (lt1.trans lt2).ne |
                exact lt1.ne.symm | exact lt2.ne.symm | exact (lt1.trans lt2).ne.symm
  have total:=sum_rows (source i).faces _ _ row
  rw [mapGroups,rows.core_sum q,rows.rim_sum q] at total
  dsimp only [q,charge] at total
  rw [←Finset.sum_mul,←Finset.sum_mul,←add_mul] at total
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<10^12)).mpr total

end
end DiskCovering.N24.Lower.B16.InnerFaces
