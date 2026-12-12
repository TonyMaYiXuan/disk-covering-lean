module

public import DiskCovering.N24.Lower.B14.LeafEarCharge

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafEarBill
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.LeafLayouts DiskCovering.N24.Lower.B14.LeafBill DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi Minimality.B13OwnerArea DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) {C : CentralGeometry D} (P : Placement D C) (site : Fin 24 ↪ Fin D.m) (hb : D.B=14)

theorem cap_eq {q : LeafRow} {v : Fin 10} {r sig left mid : ℕ} (hp : q.cap=some v)
    (value : v.val+1=sig%16) (slot : specialSlot r sig left mid+1=sig%16) :
    q.cap=some (outerSite (cut r sig left mid)) := by
  rw [hp]
  apply congrArg some
  apply Fin.ext
  change v.val=(14+specialSlot r sig left mid-14)%10
  have h:=v.isLt;omega

private theorem owner_all {ns : List Triple} {mid : ℕ}
    (starts : ((ns.map LeafBill.Triple.a)++[mid-1,mid]).mergeSort (·≤·)=List.range 14) (f : Fin D.B→ℝ) :
    (ns.map (fun t=>f (edgeAt P t))).sum+
      (f (P.anchor (ringLabel (mid-1)))+f (P.anchor (ringLabel mid)))=∑ i,f i := by
  let a : Triple:=⟨mid-1,0,0⟩
  let b : Triple:=⟨mid,0,0⟩
  have eq : (((ns++[a,b]).map LeafBill.Triple.a).mergeSort (·≤·))=List.range 14 := by
    simpa [a,b] using starts
  simpa [a,b,edgeAt] using owner_reindex D P eq f

private theorem inner (hu : R≤comparisonRadius) (g : Fin 40) (sig left mid : ℕ) {q : LeafRow}
    (ok : leafCheck DiskCovering.N24.Lower.B14.Leaf.actual q=true) (terms : q.terms=DiskCovering.N24.Lower.B14.LeafRoutes.terms g)
    (valid : (List.ofFn (payment g sig left mid)).all LeafBill.Payment.valid=true)
    (real : ∀ v∈(List.ofFn (payment g sig left mid)).flatMap LeafBill.Payment.faces,HasOriginalFace D site v) :
    (((List.ofFn (payment g sig left mid)).flatMap LeafBill.Payment.faces).map (charge D site hb q)).sum*scale≤(faceTotal DiskCovering.N24.Lower.B14.Leaf.actual q:ℝ) := by
  let ps:=List.ofFn (payment g sig left mid)
  let f (p : Payment):=(p.faces.map (charge D site hb q)).sum
  let n (p : Payment):=termValue DiskCovering.N24.Lower.B14.Leaf.actual q p.t
  have fee:=map_sum_le ps (fun p=>f p*scale) (fun p=>(n p:ℝ)) (by
    intro p h
    have b:=paid D site hb hu ok (List.all_eq_true.mp valid p h) (fun k hk=>real k (List.mem_flatMap.mpr ⟨p,h,hk⟩))
    change f p≤(n p:ℝ)/10^12 at b
    unfold scale;linarith)
  have eq : ps.map n=q.terms.map (termValue DiskCovering.N24.Lower.B14.Leaf.actual q) := by
    rw [terms];apply List.ext_getElem <;> simp [ps,n,payment]
  have mul (xs : List Payment) : (xs.map (fun p=>f p*scale)).sum=(xs.map f).sum*scale := by
    induction xs with | nil=>simp | cons _ _ ih=>simp [ih,add_mul]
  have cast (xs : List Payment) : (xs.map (fun p=>(n p:ℝ))).sum=((xs.map n).sum:ℝ) := by
    induction xs with | nil=>simp | cons _ _ ih=>simp [ih]
  rw [mul,cast,eq] at fee
  rw [flatten_sum]
  exact fee

def balance (q : LeafRow) (r sig left mid : ℕ) :=
  (∑ i : Fin D.B,normalizedEdge D i)-
      ((simple r sig left mid).map (fun t=>charge D site hb q t.id)).sum-
      charge D site hb q (cut r sig left mid).id-charge D site hb q (capTriangle mid).id

private theorem owner_bound (hr : R≤comparisonRadius) (r sig left mid : ℕ) {q : LeafRow}
    (ok : leafCheck DiskCovering.N24.Lower.B14.Leaf.actual q=true) (lo : 1≤mid) (hi : mid<14)
    (cap : q.cap=some (outerSite (cut r sig left mid)))
    (good : (simple r sig left mid).all (fun f=>f.valid && decide (f.a<14 ∧ f.b=(f.a+1)%14 ∧ 14≤f.c ∧ f.c<24 ∧ f.c≠22))=true)
    (sp : (cut r sig left mid).valid=true) (cv : (capTriangle mid).valid=true)
    (bound : 14≤(cut r sig left mid).c ∧ (cut r sig left mid).c<24 ∧ (cut r sig left mid).c≠22)
    (starts : (((simple r sig left mid).map LeafBill.Triple.a)++[mid-1,mid]).mergeSort (·≤·)=List.range 14)
    (counts : ∀ j : Fin 10,(((cut r sig left mid)::(simple r sig left mid)).filter (fun t=>t.c==14+j.val)).length=q.fan j)
    (owners : ∀ i : Fin 14,site (ownerId i)=D.boundary.owner (P.O i))
    (regular : ∀ t∈simple r sig left mid,HasOriginalFace D site t.id)
    (special : HasOriginalFace D site (cut r sig left mid).id) (ear : HasOriginalFace D site (capTriangle mid).id) :
    ((ordinaryTotal DiskCovering.N24.Lower.B14.Leaf.actual q+capAdjustment DiskCovering.N24.Lower.B14.Leaf.actual q:ℤ):ℝ)+DiskCovering.N24.Lower.B14.LeafRounding.slope q*((2*Real.pi)*scale)≤
      balance D site hb q r sig left mid*scale := by
  let ns:=simple r sig left mid
  let t:=cut r sig left mid
  let rate:=DiskCovering.N24.Lower.B14.LeafRounding.slope q
  let money (j : Fin 10):=(DiskCovering.N24.Lower.B14.Leaf.actual.intercept q.slopeIndex (q.index j):ℝ)/10^12
  let slice:=(DiskCovering.N24.Lower.B14.Leaf.actual.cut q.slopeIndex (q.index (outerSite t)):ℝ)/10^12
  let x:=P.anchor (ringLabel (mid-1))
  let y:=P.anchor (ringLabel mid)
  have lines:=DiskCovering.N24.Lower.B14.LeafBoundary.actual D hr hb
  have item (t) (m : t∈ns) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp good t m)
  have entry (t) (m : t∈ns) :
      money (outerSite t)+rate*gap D (edgeAt P t)≤normalizedEdge D (edgeAt P t)-charge D site hb q t.id := by
    obtain ⟨valid,h⟩:=item t m
    obtain ⟨a,b,c,d,e⟩:=of_decide_eq_true h
    exact one_edge D P site hb lines ok t valid b a c d e (regular t m) owners
  have ordinary:=map_sum_le ns _ _ entry
  rw [List.sum_map_add,List.sum_map_mul_left,sum_map_sub] at ordinary
  have cutPrice:=one_cut D hb P site lines ok r sig left mid lo hi sp cv bound special ear owners
  change slice+rate*(gap D x+gap D y)≤normalizedEdge D x+normalizedEdge D y-charge D site hb q t.id-charge D site hb q (capTriangle mid).id at cutPrice
  have gaps:=owner_all D P starts (gap D)
  have edges:=owner_all D P starts (normalizedEdge D)
  rw [gap_sum] at gaps
  have total:=count_prices (t::ns) (fun v m=>by
    rcases List.mem_cons.mp m with rfl|tail
    · exact ⟨bound.1,bound.2.1⟩
    · obtain ⟨_,_,a,b,_⟩:=of_decide_eq_true (item v tail).2
      exact ⟨a,b⟩) money
  have aggregate : (∑ j : Fin 10,(((t::ns).filter (fun f=>f.c==14+j.val)).length:ℝ)*money j) =
      ∑ j : Fin 10,(q.fan j:ℝ)*money j := by
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun n : ℕ => (n:ℝ)*money j) (counts j)
  rw [aggregate] at total
  have paid : (∑ j : Fin 10,(q.fan j:ℝ)*money j)=(ordinaryTotal DiskCovering.N24.Lower.B14.Leaf.actual q:ℝ)/10^12 := by
    simp only [money,ordinaryTotal,Int.cast_sum,Int.cast_mul,Int.cast_natCast,mul_div_assoc,Finset.sum_div]
  rw [paid,List.map_cons,List.sum_cons] at total
  have correction : (capAdjustment DiskCovering.N24.Lower.B14.Leaf.actual q:ℝ)/10^12=slice-money (outerSite t) := by
    simp only [capAdjustment,cap,Int.cast_sub,slice,money,t,sub_div]
  have circles := congrArg (fun z : ℝ=>rate*z) gaps
  change rate*(_+(_+_))=rate*(2*Real.pi) at circles
  change _+(normalizedEdge D x+normalizedEdge D y)=_ at edges
  dsimp only [balance];change _≤((∑ i : Fin D.B,normalizedEdge D i)-(ns.map _).sum-charge D site hb q t.id-charge D site hb q (capTriangle mid).id)*scale
  push_cast
  unfold scale
  change _+rate*((2*Real.pi)*_)≤_
  linarith only [ordinary,cutPrice,circles,edges,total,correction]

include hb in
theorem excludes (hR : R≤comparisonRadius) (g : Fin 40) (sig left mid : ℕ) (q : LeafRow)
    (ok : leafCheck DiskCovering.N24.Lower.B14.Leaf.actual q=true) (terms : q.terms=DiskCovering.N24.Lower.B14.LeafRoutes.terms g)
    (fanEq : ∀ j : Fin 10,q.fan j=fan sig j.val)
    (cap : q.cap=some (outerSite (cut (DiskCovering.N24.Lower.B14.LeafRoutes.root g) sig left mid)))
    (matched : check g sig left mid=true) (lo : 1≤mid) (hi : mid<14)
    (owners : ∀ i : Fin 14,site (ownerId i)=D.boundary.owner (P.O i))
    (ins : ∀ j : Fin 10,site (Fin.natAdd 14 j)∈interiorSites D.center)
    (real : ∀ t∈DiskCovering.N24.Lower.B14.LeafLayouts.core g++earStrips (DiskCovering.N24.Lower.B14.LeafRoutes.root g) sig left mid,HasOriginalFace D site t) : False := by
  let r:=DiskCovering.N24.Lower.B14.LeafRoutes.root g
  let ps:=List.ofFn (payment g sig left mid)
  let ns:=simple r sig left mid
  let t:=cut r sig left mid
  let e:=capTriangle mid
  let paidFaces:=ps.flatMap LeafBill.Payment.faces
  let fs:=paidFaces++ns.map LeafBill.Triple.id++[t.id,e.id]
  obtain ⟨a₇,counts⟩:=Bool.and_eq_true_iff.mp matched
  obtain ⟨a₆,starts⟩:=Bool.and_eq_true_iff.mp a₇
  obtain ⟨a₅,same⟩:=Bool.and_eq_true_iff.mp a₆
  obtain ⟨a₄,card⟩:=Bool.and_eq_true_iff.mp a₅
  obtain ⟨a₃,sm⟩:=Bool.and_eq_true_iff.mp a₄
  obtain ⟨a₂,cv⟩:=Bool.and_eq_true_iff.mp a₃
  obtain ⟨a₁,sp⟩:=Bool.and_eq_true_iff.mp a₂
  obtain ⟨pv,nv⟩:=Bool.and_eq_true_iff.mp a₁
  obtain ⟨len,uniq⟩:=of_decide_eq_true card
  have perm : fs.mergeSort (·≤·)=(DiskCovering.N24.Lower.B14.LeafLayouts.core g++earStrips r sig left mid).mergeSort (·≤·) :=
    beq_iff_eq.mp same
  have actual (k : ℕ) (m : k∈fs) : HasOriginalFace D site k := by
    have z : k∈fs.mergeSort (·≤·) := List.mem_mergeSort.mpr m
    rw [perm] at z;exact real k (List.mem_mergeSort.mp z)
  have subset : ∀ k∈paidFaces,HasOriginalFace D site k :=
    fun k m=>actual k (List.mem_append_left _ (List.mem_append_left _ m))
  have normal (x : Triple) (m : x∈ns) : HasOriginalFace D site x.id :=
    actual _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨x,m,rfl⟩)))
  have special:=actual t.id (List.mem_append_right _ (by simp))
  have ear:=actual e.id (List.mem_append_right _ (by simp))
  have hm : D.m=24 := by
    have low:=Fintype.card_le_of_injective site site.injective
    simp only [Fintype.card_fin] at low
    exact Nat.le_antisymm D.within_budget low
  have all:=full D site hb len uniq actual hm q
  have stars:=complete_stars D site q ins
  rw [stars] at all
  change ((paidFaces++ns.map LeafBill.Triple.id++[t.id,e.id]).map (charge D site hb q)).sum=_ at all
  simp only [List.map_append,List.sum_append,List.map_map,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Function.comp_def] at all
  let A:=(paidFaces.map (charge D site hb q)).sum
  have bal : balance D site hb q r sig left mid+pricedStars D (fun j=>site (Fin.natAdd 14 j)) (DiskCovering.N24.Lower.B14.LeafRounding.weight q)=A := by
    unfold balance A
    change (∑ i : Fin D.B,normalizedEdge D i)-(ns.map (fun t=>charge D site hb q t.id)).sum-
      charge D site hb q t.id-charge D site hb q e.id+
      pricedStars D (fun j=>site (DiskCovering.N24.Lower.B14.LeafFaceCharge.label j)) (DiskCovering.N24.Lower.B14.LeafRounding.weight q)=_
    linarith only [all]
  have low:=inner D site hb hR g sig left mid ok terms pv subset
  have high:=owner_bound D P site hb hR r sig left mid ok lo hi cap nv sp cv (of_decide_eq_true sm)
    (beq_iff_eq.mp starts) (fun j=>(of_decide_eq_true (List.all_eq_true.mp counts j.val (List.mem_range.mpr j.isLt))).trans (fanEq j).symm)
    owners normal special ear
  exact DiskCovering.N24.Lower.B14.LeafRounding.pays q ok D _ ins A (balance D site hb q r sig left mid) low high bal.le

end
end DiskCovering.N24.Lower.B14.LeafEarBill
