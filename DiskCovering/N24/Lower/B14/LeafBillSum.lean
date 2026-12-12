module

public import DiskCovering.N24.Lower.B14.LeafBillPhysical

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafBill
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.N24.Lower.B14.LeafLayouts DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Minimality.B13OwnerArea B13.OriginalTriangle
open scoped Classical BigOperators
noncomputable section
def outerSite (t : Triple) : Fin 10 := ⟨(t.c-14)%10,by omega⟩

def edgeAt {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}
    (P : Placement D C) (t : Triple) := P.anchor (ringLabel t.a)

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) {C : CentralGeometry D} (P : Placement D C) (site : Fin 24 ↪ Fin D.m) (hb : D.B=14)

theorem map_sum_le {α : Type*} (xs : List α) (f g : α→ℝ) (pay : ∀ x∈xs,f x≤g x) :
    (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (pay x List.mem_cons_self) (ih (fun v m=>pay v (List.mem_cons_of_mem _ m)))

theorem sum_map_sub {α : Type*} (xs : List α) (f g : α→ℝ) :
    (xs.map (fun t=>f t-g t)).sum=(xs.map f).sum-(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih];ring

theorem flatten_sum {α β : Type*} (xs : List α) (f : α→List β) (g : β→ℝ) :
    ((xs.flatMap f).map g).sum=(xs.map (fun x=>((f x).map g).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem inner_bound (hu : R≤comparisonRadius) (g : Fin 40) (sig left : ℕ) {q : LeafRow}
    (checked : leafCheck DiskCovering.N24.Lower.B14.Leaf.actual q=true) (terms : q.terms=DiskCovering.N24.Lower.B14.LeafRoutes.terms g)
    (ok : (List.ofFn (payment g sig left)).all Payment.valid=true)
    (real : ∀ v∈(List.ofFn (payment g sig left)).flatMap Payment.faces,HasOriginalFace D site v) :
    (((List.ofFn (payment g sig left)).flatMap Payment.faces).map (charge D site hb q)).sum*scale≤
      (faceTotal DiskCovering.N24.Lower.B14.Leaf.actual q:ℝ) := by
  let ps := List.ofFn (payment g sig left)
  let af (p : Payment) := (p.faces.map (charge D site hb q)).sum
  let nums (p : Payment) := termValue DiskCovering.N24.Lower.B14.Leaf.actual q p.t
  have h := map_sum_le ps (fun p=>af p*scale) (fun p=>(nums p:ℝ)) (by
    intro p m
    have v := paid D site hb hu checked (List.all_eq_true.mp ok p m)
      (fun k km=>real k (List.mem_flatMap.mpr ⟨p,m,km⟩))
    change af p≤(nums p:ℝ)/10^12 at v
    unfold scale;linarith only [v])
  have num : ps.map nums=q.terms.map (termValue DiskCovering.N24.Lower.B14.Leaf.actual q) := by
    rw [terms]
    apply List.ext_getElem <;> simp [ps,nums,payment]
  have sc : (ps.map fun p=>af p*scale).sum=(ps.map af).sum*scale := by
    induction ps with
    | nil => simp
    | cons a b ih => simp [ih,add_mul]
  have cast : (ps.map (fun p=>(nums p:ℝ))).sum=((ps.map nums).sum:ℝ) := by
    induction ps with
    | nil => simp
    | cons a b ih => simp [ih]
  rw [sc,cast,num] at h
  rw [flatten_sum]
  exact h

def normalizedEdge (i : Fin D.B) := cross (p D i) (p D (D.boundary.next i))/2/comparisonRadius^2

theorem one_edge (lines : DiskCovering.N24.Lower.B14.LeafBoundary.Lines D) {q : LeafRow} (ok : leafCheck DiskCovering.N24.Lower.B14.Leaf.actual q=true)
    (t : Triple) (valid : t.valid=true) (ab : t.b=(t.a+1)%14) (short : t.a<14) (lo : 14≤t.c) (hi : t.c<24)
    (notDeep : t.c≠22) (real : HasOriginalFace D site t.id)
    (owners : ∀ i : Fin 14,site (ownerId i)=D.boundary.owner (P.O i)) :
    (DiskCovering.N24.Lower.B14.Leaf.actual.intercept q.slopeIndex (q.index (outerSite t)):ℝ)/10^12+
      DiskCovering.N24.Lower.B14.LeafRounding.slope q*gap D (edgeAt P t)≤normalizedEdge D (edgeAt P t)-charge D site hb q t.id := by
  have f := triangle D site hb t valid real
  let F := face D site hb t.id
  let a := siteLabel t.a
  let b := siteLabel t.b
  let c := siteLabel t.c
  have b14 : t.b<14 := ab ▸ Nat.mod_lt _ (by decide)
  have aOwn : site a=D.boundary.owner (P.O (ringLabel t.a)) := by
    rw [←owners];congr 1;apply Fin.ext;simp [a,siteLabel,ownerId,ringLabel,Nat.mod_eq_of_lt short,Nat.mod_eq_of_lt (show t.a<24 by omega)]
  have bOwn : site b=D.boundary.owner (P.O (finRotate 14 (ringLabel t.a))) := by
    rw [←owners];congr 1;apply Fin.ext
    change t.b % 24 = (finRotate 14 (ringLabel t.a)).val
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    change t.b % 24 = (t.a % 14 + 1) % 14
    rw [Nat.mod_eq_of_lt short,Nat.mod_eq_of_lt (show t.b<24 by omega),ab]
  have nz : c≠22 := by
    intro e
    have v:=congrArg Fin.val e
    change t.c%24=22 at v
    omega
  have id : DiskCovering.N24.Lower.B14.LeafFaceCharge.idx q c=q.index (outerSite t) := by
    dsimp only [DiskCovering.N24.Lower.B14.LeafFaceCharge.idx,c,siteLabel]
    simp only [Nat.mod_eq_of_lt hi,dite_eq_left lo]
    congr 1;apply Fin.ext
    simp [outerSite,Nat.mod_eq_of_lt (show t.c-14<10 by omega)]
  let k : Fin 6 := ⟨q.slopeIndex,(of_decide_eq_true ok).1⟩
  let w : Fin 11 := ⟨q.index (outerSite t),id ▸ DiskCovering.N24.Lower.B14.LeafFaceCharge.index_shell ok c nz⟩
  have fee := DiskCovering.N24.Lower.B14.LeafFaceCharge.original_amount D site q f
  have pair : a≠b := by
    intro e
    have n:=congrArg Fin.val e
    change t.a%24=t.b%24 at n
    omega
  have ac : a≠c := by intro e;have n:=congrArg Fin.val e;change t.a%24=t.c%24 at n;omega
  have bc : b≠c := by intro e;have n:=congrArg Fin.val e;change t.b%24=t.c%24 at n;omega
  have an : DiskCovering.N24.Lower.B14.LeafFaceCharge.weight q a=0 := by simp [DiskCovering.N24.Lower.B14.LeafFaceCharge.weight,DiskCovering.N24.Lower.B14.LeafFaceCharge.idx,a,siteLabel,Nat.mod_eq_of_lt (show t.a<24 by omega),Nat.not_le_of_lt short,DiskCovering.N24.Lower.B14.SharedPacket.price]
  have bn : DiskCovering.N24.Lower.B14.LeafFaceCharge.weight q b=0 := by simp [DiskCovering.N24.Lower.B14.LeafFaceCharge.weight,DiskCovering.N24.Lower.B14.LeafFaceCharge.idx,b,siteLabel,Nat.mod_eq_of_lt (show t.b<24 by omega),Nat.not_le_of_lt b14,DiskCovering.N24.Lower.B14.SharedPacket.price]
  have paid := fee pair ac bc
  change _= _ +DiskCovering.N24.Lower.B14.LeafFaceCharge.weight q a*_ +DiskCovering.N24.Lower.B14.LeafFaceCharge.weight q b*_ + DiskCovering.N24.Lower.B14.LeafFaceCharge.weight q c*_ at paid
  rw [an,bn,zero_mul,zero_mul,add_zero,add_zero,DiskCovering.N24.Lower.B14.LeafFaceCharge.weight,id] at paid
  have form : F.val={site a,site b,site c} := f
  have endp := P.anchor_ends (ringLabel t.a)
  change (P.O (ringLabel t.a) = edgeAt P t ∧
      P.O (finRotate 14 (ringLabel t.a)) = D.boundary.next (edgeAt P t)) ∨
    (P.O (finRotate 14 (ringLabel t.a)) = edgeAt P t ∧
      P.O (ringLabel t.a) = D.boundary.next (edgeAt P t)) at endp
  have si : site c≠D.boundary.owner (edgeAt P t) := by
    rcases endp with ⟨x,y⟩|⟨x,y⟩
    · rw [←x,←aOwn];exact site.injective.ne ac.symm
    · rw [←x,←bOwn];exact site.injective.ne bc.symm
  have sj : site c≠D.boundary.owner (D.boundary.next (edgeAt P t)) := by
    rcases endp with ⟨x,y⟩|⟨x,y⟩
    · rw [←y,←bOwn];exact site.injective.ne bc.symm
    · rw [←y,←aOwn];exact site.injective.ne ac.symm
  have sites : D.boundary.owner (edgeAt P t)∈F.val ∧ D.boundary.owner (D.boundary.next (edgeAt P t))∈F.val := by
    rw [form];rcases endp with ⟨x,y⟩|⟨x,y⟩
    · exact ⟨by rw [←x,←aOwn]; simp, by rw [←y,←bOwn]; simp⟩
    · exact ⟨by rw [←x,←bOwn]; simp, by rw [←y,←aOwn]; simp⟩
  have bill := lines.edge (edgeAt P t) F (site c) (by rw [form];simp) sites.1 sites.2 si sj k w
  simp only [B16.CapIntervals.ordinaryIntercept,B16.CapIntervals.rate,B16.CapIntervals.price,DiskCovering.N24.Lower.B14.LeafBoundary.cost,
    Rat.cast_div,Rat.cast_add,Rat.cast_intCast,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_pow] at bill
  change _≤normalizedEdge D (edgeAt P t)-DiskCovering.N24.Lower.B14.LeafFaceCharge.amount D site q F
  rw [paid];dsimp only [DiskCovering.N24.Lower.B14.LeafRounding.slope,normalizedEdge]
  push_cast [DiskCovering.N24.Lower.B14.SharedPacket.price]
  dsimp only [k,w,F,c] at bill
  rw [sub_div] at bill
  push_cast at bill
  linarith only [bill]

theorem owner_reindex {ms : List Triple} (starts : (ms.map Triple.a).mergeSort (·≤·)=List.range 14)
    (f : Fin D.B→ℝ) : (ms.map (fun t=>f (edgeAt P t))).sum=∑ i,f i := by
  let A := if P.rev then (finRotate 14).trans P.O else P.O
  have anchor (i : Fin 14) : A i=P.anchor i := by cases h : P.rev <;> simp [A,PlacedStress.Placement.anchor,h]
  let g (i : ℕ) := f (P.anchor (ringLabel i))
  have perm : (ms.map Triple.a).Perm (List.range 14) := starts ▸ (List.mergeSort_perm _ _).symm
  have h := (perm.map g).sum_eq
  have repr : List.ofFn (fun i : Fin 14=>f (A i))=(List.range 14).map g := by
    apply List.ext_getElem
    · simp
    · intro i il ir
      have bound : i < 14 := by simpa only [List.length_ofFn] using il
      simp only [List.getElem_ofFn,List.getElem_map,List.getElem_range,anchor,g,ringLabel,Nat.mod_eq_of_lt bound]
  calc
    _ = ((ms.map Triple.a).map g).sum := by simp only [g,edgeAt,List.map_map,Function.comp_def]
    _ = _ := h
    _ = ∑ i : Fin 14,f (A i) := by rw [←repr,Fin.sum_ofFn]
    _ = _ := Equiv.sum_comp A f

theorem count_prices (ms : List Triple) (h : ∀ t∈ms,14≤t.c ∧ t.c<24)
    (price : Fin 10→ℝ) :
    (ms.map (fun t=>price (outerSite t))).sum =
      ∑ j : Fin 10,(((ms.filter (fun f=>f.c==14+j.val)).length:ℝ)*price j) := by
  have identity (t : Triple) (tlo : 14≤t.c) (thi : t.c<24) (j : Fin 10) :
      (t.c=14+j.val) ↔ j=outerSite t := by
    have jlim := j.isLt
    constructor
    · intro eq;apply Fin.ext;dsimp [outerSite];omega
    · intro eq;have val:=congrArg Fin.val eq;dsimp [outerSite] at val;omega
  induction ms with
  | nil => simp
  | cons t xs ih =>
    obtain ⟨lo,hi⟩ := h t List.mem_cons_self
    have tail := ih (fun v m=>h v (List.mem_cons_of_mem _ m))
    have inc (j : Fin 10) :
        ((((t::xs).filter (fun f=>f.c==14+j.val)).length:ℝ)*price j)=
        (if j=outerSite t then price j else 0)+((xs.filter (fun f=>f.c==14+j.val)).length:ℝ)*price j := by
      by_cases matchIndex : t.c=14+j.val
      · simp [matchIndex,(identity t lo hi j).mp matchIndex,add_mul,add_comm]
      · simp [matchIndex,(identity t lo hi j).not.mp matchIndex]
    simp only [List.map_cons,List.sum_cons,inc,Finset.sum_add_distrib,tail]
    simp

def outerBalance (q : LeafRow) (ms : List Triple) : ℝ :=
  (∑ i : Fin D.B,normalizedEdge D i)-(ms.map (fun t=>charge D site hb q t.id)).sum

theorem owner_bound (lines : DiskCovering.N24.Lower.B14.LeafBoundary.Lines D) {q : LeafRow} (ok : leafCheck DiskCovering.N24.Lower.B14.Leaf.actual q=true)
    {ms : List Triple} (good : ms.all (fun f=>f.valid && decide (f.a<14 ∧ f.b=(f.a+1)%14 ∧ 14≤f.c ∧ f.c<24 ∧ f.c≠22))=true)
    (real : ∀ t∈ms,HasOriginalFace D site t.id) (owners : ∀ i : Fin 14,site (ownerId i)=D.boundary.owner (P.O i))
    (starts : (ms.map Triple.a).mergeSort (·≤·)=List.range 14)
    (counts : ∀ j : Fin 10,(ms.filter (fun f=>f.c==14+j.val)).length=q.fan j) (cap : q.cap=none) :
    ((ordinaryTotal DiskCovering.N24.Lower.B14.Leaf.actual q+capAdjustment DiskCovering.N24.Lower.B14.Leaf.actual q:ℤ):ℝ)+
      DiskCovering.N24.Lower.B14.LeafRounding.slope q*((2*Real.pi)*scale)≤outerBalance D site hb q ms*scale := by
  let money (j : Fin 10) := (DiskCovering.N24.Lower.B14.Leaf.actual.intercept q.slopeIndex (q.index j):ℝ)/10^12
  let rate := DiskCovering.N24.Lower.B14.LeafRounding.slope q
  have entry (t) (h : t∈ms) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp good t h)
  have row (t) (h : t∈ms) :
      money (outerSite t)+rate*gap D (edgeAt P t)≤normalizedEdge D (edgeAt P t)-charge D site hb q t.id := by
    obtain ⟨valid,check⟩ := entry t h
    obtain ⟨al,ab,lo,hi,n⟩ := of_decide_eq_true check
    exact one_edge D P site hb lines ok t valid ab al lo hi n (real _ h) owners
  have costs := map_sum_le ms _ _ row
  rw [List.sum_map_add,sum_map_sub,List.sum_map_mul_left,owner_reindex D P starts,owner_reindex D P starts,gap_sum] at costs
  have paid := count_prices ms (fun t m=>by
    have h:=(of_decide_eq_true (entry t m).2);exact ⟨h.2.2.1,h.2.2.2.1⟩) money
  simp_rw [counts] at paid
  rw [paid] at costs
  have numerator : (∑ j : Fin 10,(q.fan j:ℝ)*money j)=(ordinaryTotal DiskCovering.N24.Lower.B14.Leaf.actual q:ℝ)/10^12 := by
    simp only [money,ordinaryTotal,Int.cast_sum,Int.cast_mul,Int.cast_natCast,mul_div_assoc,Finset.sum_div]
  rw [numerator] at costs
  dsimp only [outerBalance,capAdjustment];rw [cap];push_cast
  unfold scale;dsimp only [rate] at costs;linarith only [costs]


theorem complete_stars (q : LeafRow) (ins : ∀ j : Fin 10,site (DiskCovering.N24.Lower.B14.LeafFaceCharge.label j)∈interiorSites D.center) :
    (∑ f : D.Face,DiskCovering.N24.Lower.B14.LeafFaceCharge.amount D site q f)=(∑ i : Fin D.B,normalizedEdge D i)+
      pricedStars D (fun j=>site (DiskCovering.N24.Lower.B14.LeafFaceCharge.label j)) (DiskCovering.N24.Lower.B14.LeafRounding.weight q) := by
  unfold DiskCovering.N24.Lower.B14.LeafFaceCharge.amount
  rw [Finset.sum_add_distrib,
    actual_stars D _ _ (fun i=>mem_interiorSites.mp (ins i))]
  congr 1
  · rw [←Finset.sum_div,area_identity D,Finset.sum_div];rfl
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _=>by
      rw [←Finset.mul_sum,sum_star D.normalizedCover (mem_interiorSites.mp (ins j))])

include hb in
/-- The priced partition covers all original faces once. The circle term
uses the original owner winding and the ten corner terms use complete
original interior stars, with both faces of each paired edge paid together. -/
theorem excludes (hR : R≤comparisonRadius) (g : Fin 40) (sig left : ℕ) (q : LeafRow)
    (ok : leafCheck DiskCovering.N24.Lower.B14.Leaf.actual q=true) (terms : q.terms=DiskCovering.N24.Lower.B14.LeafRoutes.terms g)
    (fanEq : ∀ j : Fin 10,q.fan j=fan sig j.val) (cap : q.cap=none) (matched : noEar g sig left=true)
    (owners : ∀ i : Fin 14,site (ownerId i)=D.boundary.owner (P.O i))
    (ins : ∀ j : Fin 10,site (Fin.natAdd 14 j)∈interiorSites D.center)
    (real : ∀ t∈DiskCovering.N24.Lower.B14.LeafLayouts.core g++strips (DiskCovering.N24.Lower.B14.LeafRoutes.root g) sig left,HasOriginalFace D site t) : False := by
  let ps := List.ofFn (payment g sig left)
  let ms := middle (DiskCovering.N24.Lower.B14.LeafRoutes.root g) sig left
  let innerCodes := ps.flatMap Payment.faces
  let fs := innerCodes++ms.map Triple.id
  obtain ⟨abcde,cs⟩ := Bool.and_eq_true_iff.mp matched
  obtain ⟨abcd,starts⟩ := Bool.and_eq_true_iff.mp abcde
  obtain ⟨abc,same⟩ := Bool.and_eq_true_iff.mp abcd
  obtain ⟨ab,card⟩ := Bool.and_eq_true_iff.mp abc
  obtain ⟨PV,MV⟩ := Bool.and_eq_true_iff.mp ab
  obtain ⟨sz,_,uniq⟩ := of_decide_eq_true card
  have perm := beq_iff_eq.mp same
  have realizes (t : ℕ) (m : t∈fs) : HasOriginalFace D site t := by
    have sc := (List.mem_mergeSort (le := fun a b : ℕ => decide (a≤b))).mpr m
    rw [perm] at sc
    exact real t (List.mem_mergeSort.mp sc)
  have hm : D.m=24 := by
    have low := Fintype.card_le_of_injective site site.injective
    simp only [Fintype.card_fin] at low
    exact Nat.le_antisymm D.within_budget low
  have all := full D site hb sz uniq realizes hm q
  have stars := complete_stars D site q ins
  let sumInner := (innerCodes.map (charge D site hb q)).sum
  have outer : outerBalance D site hb q ms+
      pricedStars D (fun j=>site (Fin.natAdd 14 j)) (DiskCovering.N24.Lower.B14.LeafRounding.weight q)=sumInner := by
    rw [stars] at all
    change ((innerCodes++ms.map Triple.id).map (charge D site hb q)).sum=_ at all
    rw [List.map_append,List.sum_append,List.map_map] at all
    unfold outerBalance
    dsimp only [Function.comp_apply,Function.comp_def] at all
    change sumInner+(ms.map (fun t=>charge D site hb q t.id)).sum=_ at all
    change sumInner + (ms.map (fun t=>charge D site hb q t.id)).sum =
      (∑ i, normalizedEdge D i) + pricedStars D (fun j=>site (Fin.natAdd 14 j))
        (DiskCovering.N24.Lower.B14.LeafRounding.weight q) at all
    linarith only [all]
  have inner := inner_bound D site hb hR g sig left ok terms PV
    (fun t m=>realizes t (List.mem_append_left _ m))
  have top := owner_bound D P site hb (DiskCovering.N24.Lower.B14.LeafBoundary.actual D hR hb) ok MV
    (fun t m=>realizes _ (List.mem_append_right _ (List.mem_map.mpr ⟨t,m,rfl⟩))) owners (beq_iff_eq.mp starts)
    (fun j=>(of_decide_eq_true (List.all_eq_true.mp cs j.val (List.mem_range.mpr j.isLt))).trans (fanEq j).symm) cap
  exact DiskCovering.N24.Lower.B14.LeafRounding.pays q ok D _ ins sumInner (outerBalance D site hb q ms) inner top outer.le


end
end DiskCovering.N24.Lower.B14.LeafBill
