module

public import DiskCovering.N24.Lower.B14.LeafLive
public import DiskCovering.N24.Lower.B14.LeafEarFrame

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafLive
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.LeafLayouts DiskCovering.N24.Lower.B14.LeafArc DiskCovering.N24.Lower.B14.LeafEarFrame DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N24.Lower.B14.OwnerFan
noncomputable section
open scoped Classical
variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D} (P : Placement D C)

theorem expand (mid k : ℕ) (lo : 0<mid) (hi : mid<14) (khi : k≤13) :
    slot mid k=ringLabel (DiskCovering.N24.Lower.B14.LeafEarBill.liftOwner mid k) := by
  apply Fin.ext;dsimp [slot,ringLabel,DiskCovering.N24.Lower.B14.LeafEarBill.liftOwner];split_ifs <;> omega

theorem contract (mid k : ℕ) (lo : 0<mid) (hi : mid<14) (khi : k≤14) (active : k≠mid) :
    live P mid (shrink mid k)=P.O (ringLabel k) := by
  apply congrArg P.O;apply Fin.ext
  dsimp [live,slot,shrink,DiskCovering.N24.Lower.B14.LeafEarBill.liftOwner,ringLabel]
  split_ifs <;> omega

def beginAt (v : Fin C.rim.size) := if P.rev then guard D C v else guard D C (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim v)
def endAt (v : Fin C.rim.size) := if P.rev then guard D C (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim v) else guard D C v

theorem active_guard {e : Fin D.B} (hb : D.B=14) (ear : Ear D e) (v : Fin C.rim.size) :
    guard D C v≠D.boundary.next e := by
  intro same
  let f:=C.rim.outsideFace v
  apply middle_absent D hb ear (C.rim.vertex v) (mem_interiorSites.mpr (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.vertex_internal C.root C.rim v)) f
  · rw [C.rim.outside_vertices];simp
  · rw [←same,guard_label,C.rim.outside_vertices];simp

theorem chart_ends {t : DiskCovering.N24.Lower.B14.AnnularPacket.Ticket} (chart : Chart t P) (hk : C.rim.size=8) (j : Fin 8) :
    let v:=P.S (j.cast hk.symm)
    beginAt P v=P.O (ringLabel (before t.word j.val)) ∧
    endAt P v=P.O (ringLabel (before t.word (j.val+1))) := by
  let i:=j.cast hk.symm
  let v:=P.S i
  have A:=chart.vertex_eq i 0 (Nat.zero_le _)
  have B:=chart.vertex_eq i (width t i.val) le_rfl
  have len : t.word.length=8 := by simp [AnnularPacket.Ticket.word,chart.size_eq,hk]
  have succ:=prefix_cons t.word j.val (by rw [len];exact j.isLt)
  change (t.word.take (j.val+1)).sum=startAt t j.val+width t j.val at succ
  simp only [before]
  rw [succ]
  cases h : P.rev
  all_goals
    simp only [beginAt,endAt,DiskCovering.N24.Lower.B14.NoAttachment.orient,h,Bool.false_eq_true,ite_false,ite_true,Nat.sub_zero,Nat.sub_self,
      chart.width_eq,vertex_zero,vertex_span] at A B ⊢
    have w : width t j.val=span D C (P.S i) := chart.width_eq i
    rw [w]
    refine ⟨?_,?_⟩
    · simpa only [i,Fin.val_cast,startAt,indexAt,Nat.add_zero,ownerIndex,ringLabel] using A.symm
    · simpa only [i,Fin.val_cast,indexAt,ownerIndex,ringLabel] using B.symm

theorem length_bound {s : Fin C.rim.size} {o : Fin ((star D C s).length-2)→Fin D.B}
    (ord : OrderedFan D C s o) : (star D C s).length-3≤3 := by
  obtain ⟨b,win,incr,_⟩:=ord
  let f (i : Fin ((star D C s).length-2)) : Fin 4:=⟨DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward b (o i),by have:=win i;omega⟩
  have inj : Function.Injective f := fun x y e=>incr.injective (congrArg Fin.val e)
  have sz:=Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin] at sz;omega

def pairFace (v : Fin D.m) (mid n : ℕ) : Prop :=
  ∃ f : D.Face,f.val={v,D.boundary.owner (live P mid n),D.boundary.owner (live P mid (n+1))}

def bridgeFace (a v : Fin D.m) (mid n : ℕ) : Prop :=
  ∃ f : D.Face,f.val={a,v,D.boundary.owner (live P mid n)}

private theorem splice {a v : Fin D.m} {start mid x y z : ℕ}
    (L : ∀ k<x,pairFace P v mid (start+k))
    (M : ∀ k<y,pairFace P a mid (start+x+k))
    (R : ∀ k<z,pairFace P v mid (start+x+y+k)) :
    ∀ k<x+y+z,pairFace P (if x≤k ∧ k<x+y then a else v) mid (start+k) := by
  intro k hk
  by_cases l : k<x
  · rw [ite_eq_right (by omega)];exact L k l
  by_cases m : k<x+y
  · rw [ite_eq_left ⟨by omega,m⟩]
    simpa only [show start+x+(k-x)=start+k by omega] using M (k-x) (by omega)
  · rw [ite_eq_right (by omega)]
    simpa only [show start+x+y+(k-(x+y))=start+k by omega] using R (k-(x+y)) (by omega)

theorem scan_root {e : Fin D.B} (hR : R≤comparisonRadius) (hb : D.B=14) (ear : Ear D e)
    (mid : ℕ) (lo : 0<mid) (hi : mid<14) (mark : P.O (ringLabel mid)=D.boundary.next e)
    {a v : Fin D.m} (ai : a∈interiorSites D.center) (vi : v∈interiorSites D.center)
    {u w : Fin D.B} {rr leaf : ℕ} (S : Split D v a u w rr leaf)
    (start : ℕ) (pin : (if P.rev then w else u)=live P mid start) :
    let left:=if P.rev then S.after else S.before
    (if P.rev then u else w)=live P mid (start+(rr+leaf)) ∧
    (∀ k<rr+leaf,pairFace P (if left≤k ∧ k<left+leaf then a else v) mid (start+k)) ∧
    bridgeFace P a v mid (start+left) ∧ bridgeFace P a v mid (start+left+leaf) := by
  have eq:=S.adds
  cases h : P.rev
  · simp only [h,Bool.false_eq_true,ite_false] at pin ⊢
    have A:=scan P hR hb ear mid lo hi mark vi S.left start (by simpa only [h,Bool.false_eq_true,ite_false] using pin)
    simp only [h,Bool.false_eq_true,ite_false] at A
    have B:=scan P hR hb ear mid lo hi mark ai S.detour (start+S.before) (by simpa only [h,Bool.false_eq_true,ite_false] using A.1)
    simp only [h,Bool.false_eq_true,ite_false] at B
    have E:=scan P hR hb ear mid lo hi mark vi S.right (start+S.before+leaf) (by simpa only [h,Bool.false_eq_true,ite_false] using B.1)
    simp only [h,Bool.false_eq_true,ite_false] at E
    have step:=splice P (mid:=mid) A.2 B.2 E.2
    refine ⟨by simpa only [show start+S.before+leaf+S.after=start+(rr+leaf) by omega] using E.1,
      by simpa only [show S.before+leaf+S.after=rr+leaf by omega] using step,?_,?_⟩
    · simpa only [bridgeFace,←A.1] using S.bridge₁
    · simpa only [bridgeFace,←B.1] using S.bridge₂
  · simp only [h,ite_true] at pin ⊢
    have A:=scan P hR hb ear mid lo hi mark vi S.right start (by simpa only [h,ite_true] using pin)
    simp only [h,ite_true] at A
    have B:=scan P hR hb ear mid lo hi mark ai S.detour (start+S.after) (by simpa only [h,ite_true] using A.1)
    simp only [h,ite_true] at B
    have E:=scan P hR hb ear mid lo hi mark vi S.left (start+S.after+leaf) (by simpa only [h,ite_true] using B.1)
    simp only [h,ite_true] at E
    have step:=splice P (mid:=mid) A.2 B.2 E.2
    refine ⟨by simpa only [show start+S.after+leaf+S.before=start+(rr+leaf) by omega] using E.1,
      by simpa only [show S.after+leaf+S.before=rr+leaf by omega] using step,?_,?_⟩
    · simpa only [bridgeFace,←A.1] using S.bridge₂
    · simpa only [bridgeFace,←B.1] using S.bridge₁

end
end DiskCovering.N24.Lower.B14.LeafLive
