module

public import DiskCovering.N24.Lower.B14.LeafEarBill

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafEarBill
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.N24.Lower.B14.LeafBill DiskCovering.N24.Lower.B14.LeafLayouts DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B13.OriginalTriangle
open Minimality.B13OwnerArea DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (hb : D.B=14)
variable {C : CentralGeometry D} (P : Placement D C) (site : Fin 24 ↪ Fin D.m)

include hb in
private theorem area_ear (i : Fin D.B) (f : D.Face)
    (A : D.boundary.owner i∈f.val) (B : D.boundary.owner (D.boundary.next i)∈f.val)
    (Z : D.boundary.owner (D.boundary.next (D.boundary.next i))∈f.val) :
    normalizedEdge D i +normalizedEdge D (D.boundary.next i) =
    cross (p D i) (p D (D.boundary.next (D.boundary.next i)))/2/comparisonRadius^2+
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f/comparisonRadius^2 := by
  let j:=D.boundary.next i
  let k:=D.boundary.next j
  let a:=D.boundary.owner i
  let b:=D.boundary.owner j
  let c:=D.boundary.owner k
  have large : 2 ≤ D.boundary.count := by change 2 ≤ D.B; rw [hb]; decide
  have ab : a≠b:=D.boundary.neighbor_labels_ne large i
  have bc : b≠c:=D.boundary.neighbor_labels_ne large j
  have ac : a≠c := by
    apply D.owner_injective.ne
    intro eq
    have val:=congrArg Fin.val eq
    change i.val=((i.val+1)%D.B+1)%D.B at val
    have h : i.val < 14 := hb ▸ i.isLt
    have modBase := congrArg (fun n : ℕ => ((i.val+1)%n+1)%n) hb
    rw [modBase] at val
    omega
  let sides:=directedEdges (positiveTriangle f)
  have pos : (a,b)∈sides:=DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed D.boundary D.normalizedCover D.rho_half i f A B
  have close:=(DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover f)
      pos (by rw [positiveTriangle_vertices]; exact Z) ac.symm bc.symm)
  have ds : sides={(a,b),(b,c),(c,a)} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset pos (Finset.insert_subset close.1 (Finset.singleton_subset_iff.mpr close.2)))
    have count : sides.card≤3 := by
      let t:=positiveTriangle f
      change ({(t.a,t.b),(t.b,t.c),(t.c,t.a)}:Finset _).card≤3
      exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right ((Finset.card_insert_le ..).trans (by simp)) 1)
    simpa [ab,bc,ac] using count
  have shape := congrArg (fun es : Finset (Fin D.m×Fin D.m)=>∑ e∈es,cross (D.center e.1) (D.center e.2)) ds
  simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,ab,bc,ac,
    ac.symm,ab.symm,and_false,or_self,not_false_eq_true,Finset.sum_singleton] at shape
  have rev : cross (D.center c) (D.center a)= -cross (D.center a) (D.center c) := by dsimp [cross];ring
  rw [rev] at shape
  change cross (D.center a) (D.center b)/2/comparisonRadius^2+
      cross (D.center b) (D.center c)/2/comparisonRadius^2=
      cross (D.center a) (D.center c)/2/comparisonRadius^2+
      ((∑ e∈sides,cross (D.center e.1) (D.center e.2))/2)/comparisonRadius^2
  rw [shape];ring

private theorem owner_label (owners : ∀ i : Fin 14,site (ownerId i)=D.boundary.owner (P.O i))
    (t : ℕ) (ht : t<14) : site (siteLabel t)=D.boundary.owner (P.O (ringLabel t)) := by
  rw [←owners]
  apply congrArg site;apply Fin.ext
  simp [siteLabel,ringLabel,ownerId,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt (show t<24 by omega)]

private theorem earAmount (q : LeafRow) (mid : ℕ) (lo : 1≤mid) (hi : mid<14)
    (valid : (capTriangle mid).valid=true) (real : HasOriginalFace D site (capTriangle mid).id) :
    charge D site hb q (capTriangle mid).id=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (face D site hb (capTriangle mid).id)/comparisonRadius^2 := by
  let t:=capTriangle mid
  have F:=triangle D site hb t valid real
  obtain ⟨av,bv,cv,ab,ac,bc,_⟩:=of_decide_eq_true valid
  have inj {a b : ℕ} (ha : a<24) (hb : b<24) (ne : a≠b) : siteLabel a≠siteLabel b :=
    fun eq=>ne (by simpa [siteLabel,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using congrArg Fin.val eq)
  have zero (a : ℕ) (h : a<14) : DiskCovering.N24.Lower.B14.LeafFaceCharge.weight q (siteLabel a)=0 := by
    simp [DiskCovering.N24.Lower.B14.LeafFaceCharge.weight,DiskCovering.N24.Lower.B14.LeafFaceCharge.idx,siteLabel,Nat.mod_eq_of_lt (show a<24 by omega),Nat.not_le_of_gt h,DiskCovering.N24.Lower.B14.SharedPacket.price]
  have tlo : t.a<14 ∧ t.b<14 ∧ t.c<14 := ⟨by change mid-1<14;omega,hi,Nat.mod_lt _ (by decide)⟩
  have cost:=DiskCovering.N24.Lower.B14.LeafFaceCharge.original_amount D site q F (inj av bv ab) (inj av cv ac) (inj bv cv bc)
  simpa only [charge,zero t.a tlo.1,zero t.b tlo.2.1,zero t.c tlo.2.2,zero_mul,add_zero] using cost

private theorem signed {mid : ℕ} (lo : 1≤mid) (hi : mid<14)
    (owners : ∀ i : Fin 14,site (ownerId i)=D.boundary.owner (P.O i)) :
    ∃ i : Fin D.B,
      (∀ h : Fin D.B→ℝ,h i+h (D.boundary.next i)=h (P.anchor (ringLabel (mid-1)))+h (P.anchor (ringLabel mid))) ∧
      D.boundary.owner (D.boundary.next i)=site (siteLabel mid) ∧
      ((D.boundary.owner i=site (siteLabel (mid-1)) ∧ D.boundary.owner (D.boundary.next (D.boundary.next i))=site (siteLabel ((mid+1)%14))) ∨
       (D.boundary.owner i=site (siteLabel ((mid+1)%14)) ∧ D.boundary.owner (D.boundary.next (D.boundary.next i))=site (siteLabel (mid-1)))) := by
  let x:=ringLabel (mid-1)
  let y:=ringLabel mid
  let z:=ringLabel ((mid+1)%14)
  have xy : finRotate 14 x=y := Fin.ext (by dsimp [x,y,ringLabel];rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val];dsimp;omega)
  have yz : finRotate 14 y=z := Fin.ext (by dsimp [y,z,ringLabel];rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val];dsimp;omega)
  have xx:=P.owner_next x
  have yy:=P.owner_next y
  rw [xy] at xx;rw [yz] at yy
  have a:=owner_label D P site owners (mid-1) (by omega)
  have b:=owner_label D P site owners mid hi
  have c:=owner_label D P site owners ((mid+1)%14) (Nat.mod_lt _ (by decide))
  cases rev : P.rev
  · simp only [rev,Bool.false_eq_true,ite_false] at xx yy
    refine ⟨P.O x,?_,by rw [xx];exact b.symm,Or.inl ⟨a.symm,by rw [xx,yy];exact c.symm⟩⟩
    intro h;simp [PlacedStress.Placement.anchor,rev,xx,x,y]
  · simp only [rev,ite_true] at xx yy
    refine ⟨P.O z,?_,by rw [yy];exact b.symm,Or.inr ⟨c.symm,by rw [yy,xx];exact a.symm⟩⟩
    intro h;change _=h (P.anchor x)+h (P.anchor y)
    simp [PlacedStress.Placement.anchor,rev,xy,yz,yy,add_comm]

theorem one_cut (lines : DiskCovering.N24.Lower.B14.LeafBoundary.Lines D) {q : LeafRow} (ok : leafCheck DiskCovering.N24.Lower.B14.Leaf.actual q=true)
    (r sig left mid : ℕ) (lo : 1≤mid) (hi : mid<14)
    (valid : (cut r sig left mid).valid=true) (capValid : (capTriangle mid).valid=true)
    (small : 14≤(cut r sig left mid).c ∧ (cut r sig left mid).c<24 ∧ (cut r sig left mid).c≠22)
    (real : HasOriginalFace D site (cut r sig left mid).id) (ear : HasOriginalFace D site (capTriangle mid).id)
    (owners : ∀ i : Fin 14,site (ownerId i)=D.boundary.owner (P.O i)) :
    let t:=cut r sig left mid
    let x:=P.anchor (ringLabel (mid-1))
    let y:=P.anchor (ringLabel mid)
    (DiskCovering.N24.Lower.B14.Leaf.actual.cut q.slopeIndex (q.index (outerSite t)):ℝ)/10^12+DiskCovering.N24.Lower.B14.LeafRounding.slope q*(gap D x+gap D y)≤
      normalizedEdge D x+normalizedEdge D y-charge D site hb q t.id-charge D site hb q (capTriangle mid).id := by
  let x:=P.anchor (ringLabel (mid-1))
  let y:=P.anchor (ringLabel mid)
  let t:=cut r sig left mid
  let f:=face D site hb t.id
  let g:=face D site hb (capTriangle mid).id
  let c:=siteLabel t.c
  change 14≤t.c ∧ t.c<24 ∧ t.c≠22 at small
  obtain ⟨clo,chi,nd⟩:=small
  have hf:=triangle D site hb t valid real
  have hg:=triangle D site hb (capTriangle mid) capValid ear
  have nz : c≠22 := by intro e;have n:=congrArg Fin.val e;change t.c%24=22 at n;omega
  have ix : DiskCovering.N24.Lower.B14.LeafFaceCharge.idx q c=q.index (outerSite t) := by
    have value : c.val = t.c := Nat.mod_eq_of_lt chi
    have low : 14 ≤ c.val := value.symm ▸ clo
    unfold DiskCovering.N24.Lower.B14.LeafFaceCharge.idx
    rw [dite_eq_left low]
    apply congrArg q.index
    apply Fin.ext
    change c.val - 14 = (t.c - 14) % 10
    rw [value, Nat.mod_eq_of_lt (show t.c - 14 < 10 by omega)]
  have cost:=earAmount D hb site q mid lo hi capValid ear
  obtain ⟨i,sum,middle,dir⟩:=signed D P site lo hi owners
  let j:=D.boundary.next i
  let k:=D.boundary.next j
  let a:=siteLabel (mid-1)
  let b:=siteLabel ((mid+1)%14)
  let v:=siteLabel mid
  have F : f.val={site a,site b,site c}:=hf
  have G : g.val={site a,site v,site b}:=hg
  have av : a.val<14 := by change (mid-1)%24<14;omega
  have bv : b.val<14 := by change ((mid+1)%14)%24<14;omega
  have cv : 14≤c.val := by change 14≤t.c%24;omega
  have ab : a≠b := by intro e;have n:=congrArg Fin.val e;change (mid-1)%24=((mid+1)%14)%24 at n;omega
  have ac : a≠c := fun e=>by rw [e] at av;omega
  have bc : b≠c := fun e=>by rw [e] at bv;omega
  have out (n : Fin 24) (lt : n.val<14) : DiskCovering.N24.Lower.B14.LeafFaceCharge.weight q n=0 := by
    simp [DiskCovering.N24.Lower.B14.LeafFaceCharge.weight,DiskCovering.N24.Lower.B14.LeafFaceCharge.idx,Nat.not_le_of_gt lt,DiskCovering.N24.Lower.B14.SharedPacket.price]
  have price:=DiskCovering.N24.Lower.B14.LeafFaceCharge.original_amount D site q F ab ac bc
  rw [out a av,out b bv,zero_mul,zero_mul,add_zero,add_zero,DiskCovering.N24.Lower.B14.LeafFaceCharge.weight,ix] at price
  have turnA:=sum (gap D)
  have edgeA:=sum (normalizedEdge D)
  let rate : Fin 6:=⟨q.slopeIndex,(of_decide_eq_true ok).1⟩
  let w : Fin 11:=⟨q.index (outerSite t),ix ▸ DiskCovering.N24.Lower.B14.LeafFaceCharge.index_shell ok c nz⟩
  have points : D.boundary.owner i∈g.val ∧ D.boundary.owner j∈g.val ∧ D.boundary.owner k∈g.val ∧
      D.boundary.owner i∈f.val ∧ D.boundary.owner k∈f.val ∧ site c≠D.boundary.owner i ∧ site c≠D.boundary.owner k := by
    rcases dir with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
      simp only [G,F,h₁,h₂,middle,j,k,Finset.mem_insert,Finset.mem_singleton,site.injective.eq_iff,
        a,b,v,or_true,true_or] <;>
      exact ⟨trivial,trivial,trivial,trivial,trivial,
        by first | exact site.injective.ne ac.symm | exact site.injective.ne bc.symm,
        by first | exact site.injective.ne ac.symm | exact site.injective.ne bc.symm⟩
  obtain ⟨gi,gj,gk,fi,fk,ne₁,ne₂⟩:=points
  have geo:=area_ear D hb i g gi gj gk
  have line:=lines.ear i g f (site c) gi gj gk (by rw [F];simp) fi fk ne₁ ne₂ rate w
  simp only [B16.CapIntervals.earIntercept,B16.CapIntervals.rate,B16.CapIntervals.price,DiskCovering.N24.Lower.B14.LeafBoundary.cost,
    Rat.cast_div,Rat.cast_add,Rat.cast_intCast,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_pow] at line
  change (DiskCovering.N24.Lower.B14.Leaf.actual.cut q.slopeIndex (q.index (outerSite t)):ℝ)/10^12+
      DiskCovering.N24.Lower.B14.LeafRounding.slope q*(gap D x+gap D y) ≤
    normalizedEdge D x+normalizedEdge D y-DiskCovering.N24.Lower.B14.LeafFaceCharge.amount D site q f-
      charge D site hb q (capTriangle mid).id
  rw [←turnA,←edgeA,cost,price]
  dsimp only [DiskCovering.N24.Lower.B14.LeafRounding.slope,rate,w] at *
  push_cast [DiskCovering.N24.Lower.B14.SharedPacket.price] at *
  change normalizedEdge D i + normalizedEdge D (D.boundary.next i) =
    cross (p D i) (p D (D.boundary.next (D.boundary.next i)))/2/comparisonRadius^2+
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (face D site hb (capTriangle mid).id)/comparisonRadius^2 at geo
  rw [sub_div] at line
  linarith only [line,geo]

end
end DiskCovering.N24.Lower.B14.LeafEarBill
