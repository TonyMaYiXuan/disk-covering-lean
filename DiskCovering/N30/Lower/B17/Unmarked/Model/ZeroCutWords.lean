module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroCutFaces
public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutPrefix
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenMulti
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenMulti
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroCutFaces
meta import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutPrefix

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutWords
open Root (radius_lt_upperRadius)
open B18.Planar.B18Actual DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.ShortCaps Classification.ShortSeparator
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary B15.PositiveCells.ShellFan
open Rings.RingMesh
open scoped BigOperators Fin.NatCast Classical

def width (q : Bool):Nat:=if q then 3 else 2
def total (f : Fin 11→ℕ) (s : Fin 11) (q : Bool):=
  f s+f (s+1)+f (s+2)+(if q then f (s+3) else 0)
def first (p : Motion 11) (s : Fin 11) (q : Bool):=p.site (if p.back then s+(width q:Fin 11) else s)

def chords (fs : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.Cells) : List (Fin 11×Bool) :=
  ((List.finRange 11).flatMap (fun s=>[(s,false),(s,true)])).filter fun (s,b)=>
    decide (∃f∈fs,s.val∈f ∧ (s+(width b:Fin 11)).val∈f)

theorem chord_mem {fs : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.Cells} {s : Fin 11} {b : Bool} (mem:(s,b)∈chords fs) :
    ∃f∈fs,s.val∈f ∧ (s+(width b:Fin 11)).val∈f:=of_decide_eq_true (List.mem_filter.mp mem).2

private theorem indexRules : ∀(s j : Fin 11) (b q : Bool),let p:Motion 11:=⟨s,b⟩
    let a:=first p j q
    (if b then a+(width q:Fin 11) else a)=p.site j ∧
    (if b then a else a+(width q:Fin 11))=p.site (j+(width q:Fin 11)) ∧
    (∀d : Fin 4,d.val≤width q→p.site (j+(d.val:Fin 11))=
      a+(if b then width q-d.val else d.val:ℕ)):=by native_decide

def sites (j : Fin 11) (q : Bool) : List (Fin 11):=
  if q then [j,j+1,j+2,j+3] else [j,j+1,j+2]

private theorem restore : ∀(s j : Fin 11) (b q : Bool),let p:Motion 11:=⟨s,b⟩
    (sites j q).map p.site=(if b then (sites (first p j q) q).reverse else sites (first p j q) q):=by native_decide

private theorem sumSites (f : Fin 11→ℕ) (j : Fin 11) (q : Bool) :
    ((sites j q).map f).sum=total f j q:=by cases q <;> simp [total,sites] <;> omega

theorem rotate (p : Motion 11) (s : Fin 11) (q : Bool) (f g : Fin 11→Nat)
    (h : ∀i,g i=f (p.site i)) : total g s q=total f (first p s q) q:=by
  cases p with
  | mk st bk =>
    have eq:g=f ∘ (Rings.RingMesh.Motion.mk st bk).site:=funext h
    rw [←sumSites,←sumSites,eq,←List.map_map,restore st s bk q]
    cases bk <;> simp

private theorem rimIndices : ∀(a : Fin 11) (q : Bool),let k:=width q
    ((a.val+10:Nat):Fin 11)=a+(-1) ∧ ((a.val+11:Nat):Fin 11)=a ∧
    ((a.val+11+k:Nat):Fin 11)=a+(k:Fin 11) ∧
    ((a.val+11+k+1:Nat):Fin 11)=a+((k:Fin 11)+1) ∧
    (∀u:Fin 4,((a.val+11+u.val:Nat):Fin 11)=a+(u.val:Fin 11)):=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram
def step (s : Fin 11):=B18.Planar.B18Actual.RunGeometry.steps M P whole (s.cast hk.symm)

theorem shellNumber (j : Nat) : shellAt M P j=(j:Fin 11).cast hk.symm:=by
  apply Fin.ext;simp [shellAt,hk,Fin.val_natCast]

def beginOwner (a : Fin 11) := B18.K10.B18Actual.TenCollar.ownerAt M P (B18.Planar.B18Actual.RunGeometry.walked M P whole (a.val+11))

theorem walk_span (a : Fin 11) (q : Bool) :
    let t:=a.val+11
    B18.Planar.B18Actual.RunGeometry.walked M P whole (t+width q+1)=B18.Planar.B18Actual.RunGeometry.walked M P whole t+
      total (step M P hk whole) a q:=by
  let k:=width q
  let m:=total (step M P hk whole) a q
  let t:=a.val+11
  have names:=rimIndices a q
  change B18.Planar.B18Actual.RunGeometry.walked M P whole (t+k+1)=B18.Planar.B18Actual.RunGeometry.walked M P whole t+m
  have chunks (s:Fin 4) : B18.Planar.B18Actual.RunGeometry.steps M P whole (shellAt M P (t+s.val))=
      step M P hk whole (a+(s.val:Fin 11)):=by
    rw [shellNumber M P hk,names.2.2.2.2 s];rfl

  have a0:=chunks 0;have a1:=chunks 1;have a2:=chunks 2;have a3:=chunks 3
  norm_num at a0 a1 a2 a3
  cases q <;> dsimp only [k,width,m,total,B18.Planar.B18Actual.RunGeometry.walked] <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,Finset.sum_range_succ] <;> omega

/-- The true adjacent SSO faces on either side of the priced shell arc use its
first and last original owner, including when the first or last shell has zero width. -/
theorem adjacent_faces (mix : MixedSpan D) (a : Fin 11) (q : Bool) :
    let k:Fin 11:=(width q:Nat)
    let n:=total (step M P hk whole) a q
    let i:=beginOwner M P whole a
    let v:=B18.K10.B18Actual.TenCuts.vertex M P hk a
    ∃f j : M.diagram.Face,f.val={v (-1),v 0,O D i} ∧
      j.val={v k,v (k+1),O D (path D i n)}:=by
  let k:=width q
  let m:=total (step M P hk whole) a q
  let t:=a.val+11
  let i:=B18.K10.B18Actual.TenCollar.ownerAt M P (B18.Planar.B18Actual.RunGeometry.walked M P whole t)
  let f:=P.outsideFace (shellAt M P (a.val+10))
  let j:=P.outsideFace (shellAt M P (t+k))
  have names:=rimIndices a q
  have walk:=walk_span M P hk whole a q
  have final : path D i m=B18.K10.B18Actual.TenCollar.ownerAt M P (B18.Planar.B18Actual.RunGeometry.walked M P whole (t+k+1)):=by
    rw [walk,B18.K10.B18Actual.TenCollar.ownerAt,←path_add];rfl
  have left:=B18.K10.B18Actual.TenCollar.rim_face M P whole mix (a.val+10)
  change f.val={P.vertex (shellAt M P (a.val+10)),P.vertex (shellAt M P t),O D i} at left
  have right:=B18.K10.B18Actual.TenCollar.rim_face M P whole mix (t+k)
  change j.val={P.vertex (shellAt M P (t+k)),P.vertex (shellAt M P (t+k+1)),_} at right
  rw [←final] at right
  simp_rw [shellNumber M P hk] at left right
  rw [names.1,names.2.1] at left
  rw [names.2.2.1,names.2.2.2.1] at right
  refine ⟨f,j,?_,?_⟩
  · simpa only [B18.K10.B18Actual.TenCuts.vertex,B18.K10.B18Actual.TenCuts.site,add_zero,i,t,beginOwner] using left
  · exact right

private theorem extreme (hm : M.diagram.m=30) (hb : M.diagram.B=17) (a : Fin 11) (q : Bool)
    (edge : VoronoiAdjacent M.diagram.center (P.vertex (a.cast hk.symm)) (P.vertex ((a+(width q:Fin 11)).cast hk.symm)))
    (small : total (step M P hk whole) a q≤8 → ears D=0 ∧ 6≤total (step M P hk whole) a q)
    (bounds : ∀j,step M P hk whole j≤3) : False:=by
  let k:=width q
  let m:=total (step M P hk whole) a q
  let t:=a.val+11
  let i:=beginOwner M P whole a
  have mix:=mixed_span_seventeen D hb hm.le (M.diagram.rho_lt.trans radius_lt_upperRadius)
  obtain ⟨f,j,left,right⟩:=adjacent_faces M P hk whole mix a q
  have types:(k:Fin 11)=2 ∨ (k:Fin 11)=3:=by cases q <;> decide
  by_cases hi:m≤8
  · obtain ⟨no,lo⟩:=small hi
    apply DiskCovering.N30.Lower.B17.Unmarked.ZeroCutFaces.actual M P hk whole hm hb no a k types i m lo (by omega) _ f j
    · exact left
    · exact right
    · simpa only [B18.K10.B18Actual.TenCuts.vertex,B18.K10.B18Actual.TenCuts.site,add_zero] using edge
  · let src:=shellAt M P t
    have label:src=a.cast hk.symm:=by dsimp only [src];rw [shellNumber M P hk,(rimIndices a q).2.1]
    have other:m≤step M P hk whole a+9:=by
      have e1:=bounds (a+1);have e2:=bounds (a+2);have e3:=bounds (a+3)
      cases side:q <;> simp [m,total,side] <;> omega
    have offset : m-9≤B18.Planar.B18Actual.RunGeometry.steps M P whole src:=by
      rw [label];change m-9≤step M P hk whole a;omega
    have atStart:B18.Planar.B18Actual.RunGeometry.first M P src=i:=B18.Planar.B18Actual.RunGeometry.base_at_of_span M P whole mix t
    have core : P.vertex ((a+(k:Fin 11)).cast hk.symm)∈DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites M.diagram.center :=
      (Finset.mem_filter.mp (B18.K10.B18Actual.TenCuts.site_mem M P hk (a+(k:Fin 11)))).1
    have rhs:VoronoiAdjacent M.diagram.center (P.vertex ((a+(k:Fin 11)).cast hk.symm)) (O D (path D i m)):=
      Classification.ShortCaps.original_pair D (f:=j) (fun h=>out D _ (h ▸ core))
        (right.symm ▸ by simp [B18.K10.B18Actual.TenCuts.vertex,B18.K10.B18Actual.TenCuts.site,k]) (right.symm ▸ by simp [i,m])
    exact DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutPrefix.excluded M P whole hb mix src i m atStart (by omega) offset _
      (label.symm ▸ edge) rhs

/-- Read the chord through the two actual shell labels, retaining its forward
orientation on the original rim under reflection as well as rotation. -/
theorem chord_at {fs : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.Cells} (p : Motion 11) {inside : Fin 13→Fin M.diagram.m}
    (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p fs inside) (s : Fin 11) (q : Bool)
    (t : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.Cell) (tm:t∈fs) (atS:s.val∈t) (atT:(s+(width q:Fin 11)).val∈t) :
    VoronoiAdjacent M.diagram.center (P.vertex ((first p s q).cast hk.symm))
      (P.vertex ((first p s q+(width q:Fin 11)).cast hk.symm)):=by
  obtain ⟨F,_,eq⟩:=N.original t tm
  let b:=s+(width q:Fin 11)
  have on (i : Fin 11) (h:i.val∈t) : P.vertex ((p.site i).cast hk.symm)∈F.val:=by
    change P.vertex (receiver hk p i)∈F.val
    rw [eq,←N.shallow i]
    exact Finset.mem_image_of_mem _ h
  have distinct : ∀(u:Fin 11) (q:Bool),u≠u+(width q:Fin 11):=by decide
  have diff:s≠b:=distinct s q
  have trueEdge:=Classification.ShortCaps.original_pair D (f:=F)
    (show P.vertex ((p.site s).cast hk.symm)≠P.vertex ((p.site b).cast hk.symm) from
      fun eq=>diff (p.rimEquiv.injective (by simp only [site_equiv];exact Fin.ext (by simpa using congrArg Fin.val (P.vertex.injective eq)))))
    (on s atS) (on b atT)
  rcases p with ⟨pst, pbk⟩
  have endpoints:=indexRules pst s pbk q
  rcases endpoints with ⟨left,right,_⟩
  cases pbk
  · simp only [Bool.false_eq_true,ite_false] at left right
    rw [right,left];exact trueEdge
  · simp only [ite_true] at left right
    rw [left,right];exact trueEdge.symm

private theorem positioned (hm : M.diagram.m=30) (hb : M.diagram.B=17) {fs : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.Cells}
    (p : Motion 11) {inside : Fin 13→Fin M.diagram.m} (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p fs inside)
    {w : Code 11} (sync : Synchronized M P hk p whole w)
    (s : Fin 11) (q : Bool) (scope : total (advance w) s q≤8 → ears D=0 ∧ 6≤total (advance w) s q)
    (t : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.Cell) (tm : t∈fs) (atS : s.val∈t) (atT : (s+(width q:Fin 11)).val∈t) : False:=by
  have matchWord:∀i,advance w i=step M P hk whole (p.site i):=sync.steps
  have align:=rotate p s q (step M P hk whole) (advance w) matchWord
  have bounds (i : Fin 11) : step M P hk whole i≤3:=by
    let j:=p.rimEquiv.symm i
    have id:p.site j=i:=(site_equiv p j).symm.trans (p.rimEquiv.apply_symm_apply i)
    have bound:(w.step j).val<4:=(w.step j).isLt
    rw [←id,←matchWord j]
    exact Nat.le_of_lt_succ bound
  have small : total (step M P hk whole) (first p s q) q≤8 →
      ears D=0 ∧ 6≤total (step M P hk whole) (first p s q) q:=by rw [←align];exact scope
  apply extreme M P hk whole hm hb (first p s q) q _ small bounds
  exact chord_at M P hk p N s q t tm atS atT

theorem impossible_at (hm : M.diagram.m=30) (hb : M.diagram.B=17) (no : ears D=0) {fs : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.Cells}
    (p : Motion 11) {inside : Fin 13→Fin M.diagram.m} (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p fs inside)
    {w : Code 11} (sync : Synchronized M P hk p whole w)
    (s : Fin 11) (q : Bool) (wide : 6≤total (advance w) s q)
    (t : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.Cell) (tm : t∈fs) (atS : s.val∈t) (atT : (s+(width q:Fin 11)).val∈t) : False:=by
  exact positioned M P hk whole hm hb p N sync s q (fun _=>⟨no,wide⟩) t tm atS atT

/-- On any marked or unmarked actual eleven-shell word, an installed two- or
three-shell-step chord cannot traverse nine or more genuine owner edges. -/
theorem nine_at (hm : M.diagram.m=30) (hb : M.diagram.B=17) {fs : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.Cells}
    (p : Motion 11) {inside : Fin 13→Fin M.diagram.m} (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p fs inside)
    {w : Code 11} (sync : Synchronized M P hk p whole w)
    (s : Fin 11) (q : Bool) (wide : 9≤total (advance w) s q)
    (t : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.Cell) (tm : t∈fs) (atS : s.val∈t) (atT : (s+(width q:Fin 11)).val∈t) : False:=by
  exact positioned M P hk whole hm hb p N sync s q (by intro small;omega) t tm atS atT

theorem impossible (hm : M.diagram.m=30) (hb : M.diagram.B=17) (no : ears D=0) {fs : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.Cells}
    (p : Motion 11) {inside : Fin 13→Fin M.diagram.m} (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p fs inside)
    {w : Code 11} (sync : Synchronized M P hk p whole w) (_small : ∀i,advance w i≤2)
    (s : Fin 11) (q : Bool) (wide : 6≤total (advance w) s q)
    (t : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.Cell) (tm : t∈fs) (atS : s.val∈t) (atT : (s+(width q:Fin 11)).val∈t) : False:=by
  exact impossible_at M P hk whole hm hb no p N sync s q wide t tm atS atT

end
end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutWords
