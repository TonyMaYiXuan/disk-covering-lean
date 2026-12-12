module

public import DiskCovering.N26.Lower.Minimality.CoreOrientation
public import DiskCovering.N26.Lower.B15.Core.Index
public import DiskCovering.N26.Lower.Minimality.CoreChart

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.SignedFan
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N26.Lower.Minimality.LocalStars DiskCovering.N26.Lower.Minimality.PhysicalFans DiskCovering.N26.Lower.Minimality.PhysicalChart DiskCovering.N26.Lower.Minimality.OwnerCuts
open DiskCovering.N26.Lower.Residual Residual.FanTopology B15.Macro.Residual.B15Macro DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped Classical

def decode (mask : Nat) : Finset B15.Core.Residual.B15Core.Face := Finset.univ.filter fun f => mask.testBit f.val=true

theorem decode_original (s : Finset B15.Core.Residual.B15Core.Face) : decode (B15.Core.Residual.B15Core.faceCode s)=s := by
  ext i
  simp [decode,B15.Core.Residual.B15Core.code_contains]

def fits (fan : List (List Nat)) (mask : Nat) (p : Placement) (flip : Bool) (query : Faces) : Bool :=
  DiskCovering.N26.Lower.Minimality.CoreChart.fits p flip fan.length (11-fan.length) (DiskCovering.N26.Lower.Minimality.FanAddress.outside fan)
    (DiskCovering.N26.Lower.Minimality.CoreOrientation.positive fan.length (decode mask)) query

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary) (hb : D.B=15)
  (full : originalBlock A.root=interiorSites D.center)

def base : Fin A.rim.size := ⟨0,by have := A.seven; omega⟩
def site (x : Nat) := if x<15 then DiskCovering.N26.Lower.Minimality.FanAddress.relative D A hb (base D A) x else DiskCovering.N26.Lower.Minimality.CoreCode.site D A hb x
def realFan := DiskCovering.N26.Lower.Minimality.FanDomain.fans D A hb full (base D A)
def realMask := B15.Core.Residual.B15Core.faceCode (B15.Core.Residual.B15Core.original D A hb)

private theorem shallow (hk : A.rim.size≤10) {x : Nat} (h : x<15+A.rim.size) :
    site D A hb x=DiskCovering.N26.Lower.Minimality.FanAddress.relative D A hb (base D A) x := by
  by_cases own : x<15
  · simp [site,own]
  · let j : Fin A.rim.size := ⟨x-15,by omega⟩
    have key : 15+j.val=x := by dsimp [j]; omega
    have turn : DiskCovering.N26.Lower.Minimality.FullRim.sector A (base D A) j.val=j := by
      apply Fin.ext
      simp [DiskCovering.N26.Lower.Minimality.FullRim.sector,finRotate_iterate_val,base,Nat.mod_eq_of_lt j.isLt]
    rw [site,ite_eq_right own,DiskCovering.N26.Lower.Minimality.CoreCode.site_shallow D A hb h,←key,place_shell,
      DiskCovering.N26.Lower.Minimality.FanAddress.at_shell D A hb (base D A) hk j.val j.isLt,turn]

private theorem inner {i : Nat} (h : 15 ≤ i) : site D A hb i=DiskCovering.N26.Lower.Minimality.CoreCode.site D A hb i :=
  ite_eq_right (Nat.not_lt.mpr h)

private theorem site_injective (q : (originalBlock A.root).card=11) {i j : Nat} (hi : i<26) (hj : j<26)
    (eq : site D A hb i=site D A hb j) : i=j := by
  let atOwner := DiskCovering.N26.Lower.Minimality.FanAddress.first D A (base D A)
  have o (v : Nat) (h : v<15) : site D A hb v=D.boundary.owner (arcOf D hb atOwner ⟨v,h⟩) := by
    simpa only [site,ite_eq_left h] using DiskCovering.N26.Lower.Minimality.FanTransport.owner D A hb (base D A) ⟨v,h⟩
  have isInside (v : Nat) (h : 15≤v) (bound : v<26) : site D A hb v∈interiorSites D.center := by
    let l : B15.Core.Residual.B15Core.Label := ⟨v-15,by omega⟩
    have id : 15+l.val=v := by dsimp [l]; omega
    rw [inner D A hb h,←id]
    apply originalBlock_subset A.root
    rw [←B15.Core.Residual.B15Core.all_labels D A hb q]
    exact Finset.mem_image_of_mem (B15.Core.Residual.B15Core.label D A hb) (Finset.mem_univ l)
  by_cases oi : i<15 <;> by_cases oj : j<15
  · rw [o i oi,o j oj] at eq
    exact congrArg Fin.val ((arcOf D hb atOwner).injective (D.boundary.owner_injective eq))
  · have inc := isInside j (by omega) hj
    rw [←eq,o i oi] at inc
    exact (mem_interiorSites.mp inc (D.boundary.owner_boundary _)).elim
  · have inc := isInside i (by omega) hi
    rw [eq,o j oj] at inc
    exact (mem_interiorSites.mp inc (D.boundary.owner_boundary _)).elim
  · rw [inner D A hb (by omega),inner D A hb (i:=j) (by omega)] at eq
    exact DiskCovering.N26.Lower.Minimality.CoreCode.site_injective D A hb (by omega) (by omega) eq

include full in
private theorem core_real (hm : D.m=26) (hk : A.rim.size≤10) {t : Face}
    (used : t∈DiskCovering.N26.Lower.Minimality.CoreOrientation.positive A.rim.size (B15.Core.Residual.B15Core.original D A hb)) :
    trueRow D (site D A hb) t := by
  have sound := DiskCovering.N26.Lower.Minimality.CoreOrientation.positive_sound D A hb hm full (by omega) used
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp used
  change TrueFace D (site D A hb (15+u.a.val)) (site D A hb (15+u.b.val)) (site D A hb (15+u.c.val))
  change TrueFace D (DiskCovering.N26.Lower.Minimality.CoreCode.site D A hb (15+u.a.val)) (DiskCovering.N26.Lower.Minimality.CoreCode.site D A hb (15+u.b.val))
    (DiskCovering.N26.Lower.Minimality.CoreCode.site D A hb (15+u.c.val)) at sound
  rw [inner D A hb (i:=15+u.a.val) (by omega),inner D A hb (i:=15+u.b.val) (by omega),
    inner D A hb (i:=15+u.c.val) (by omega)]
  exact sound

open DiskCovering.N26.Lower.Minimality.CoreChart in
@[no_expose] def chart (hm : D.m=26) (hk : A.rim.size≤10) (hR : R≤workingUpper) (p : Placement) (flip : Bool) (q : Faces)
    (ok : SignedFan.fits (realFan D A hb full) (realMask D A hb) p flip q=true) : B15.Physical.Residual.B15Physical.Chart D q := by
  let k := A.rim.size
  let d := 11-k
  let key := DiskCovering.N26.Lower.Minimality.CoreChart.rename p flip k d
  let orig := SignedFan.site D A hb
  let placedSite := orig ∘ key
  let moving := arcOf D hb (DiskCovering.N26.Lower.Minimality.FanAddress.first D A (base D A))
  let arc := (ownerEquiv p.ownerOrigin p.reverse).trans moving
  have sz : (realFan D A hb full).length=k := by simp [realFan,DiskCovering.N26.Lower.Minimality.FanDomain.fans,k]
  rw [SignedFan.fits,sz,realMask,decode_original] at ok
  let u := q.map (DiskCovering.N26.Lower.Minimality.CoreChart.placed p flip k d)
  obtain ⟨checks,seen⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨nd,sizes⟩ := Bool.and_eq_true_iff.mp checks
  have unique : (u.map DiskCovering.N26.Lower.Minimality.FoldChart.ids).Nodup := of_decide_eq_true nd
  have tagged (j : Fin q.length) : placed p flip k d q[j]∈u := List.mem_map.mpr ⟨q[j],List.getElem_mem j.isLt,rfl⟩
  have all (j : Fin q.length) : trueRow D orig (placed p flip k d q[j]) := by
    obtain ⟨t,ht,rot⟩ := List.any_eq_true.mp (List.all_eq_true.mp seen _ (tagged j))
    apply equivalent_sound D orig _ _ rot
    rcases List.mem_append.mp ht with surface|central
    · obtain ⟨found,low⟩ := List.mem_filter.mp surface
      obtain ⟨a,b,c⟩ := of_decide_eq_true low
      change TrueFace D (orig t.a) (orig t.b) (orig t.c)
      dsimp only [orig]
      rw [shallow D A hb hk a,shallow D A hb hk b,shallow D A hb hk c]
      exact DiskCovering.N26.Lower.Minimality.FanAddress.outside_sound D A hb full (base D A) hR hk found
    · exact core_real D A hb full hm hk central
  let F := fun j : Fin q.length => (all j).choose
  have row (j : Fin q.length) :
      (F j).val={orig (placed p flip k d q[j]).a,orig (placed p flip k d q[j]).b,orig (placed p flip k d q[j]).c} ∧
        (orig (placed p flip k d q[j]).a,orig (placed p flip k d q[j]).b)∈
          DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (F j)) :=
    (all j).choose_spec
  have img (j : Fin q.length) : (DiskCovering.N26.Lower.Minimality.FoldChart.ids (placed p flip k d q[j])).image orig=(F j).val := by
    rw [(row j).1]
    simp [DiskCovering.N26.Lower.Minimality.FoldChart.ids]
  have low (j : Fin q.length) {x : Nat} (hx : x∈DiskCovering.N26.Lower.Minimality.FoldChart.ids (placed p flip k d q[j])) :
      x<26 := by
    obtain ⟨a,b,c⟩ := of_decide_eq_true (List.all_eq_true.mp sizes _ (tagged j))
    have sum : k+d=11 := by dsimp [k,d]; omega
    simp only [DiskCovering.N26.Lower.Minimality.FoldChart.ids,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> omega
  have contained {i j : Fin q.length} (eq : F i=F j) :
      DiskCovering.N26.Lower.Minimality.FoldChart.ids (placed p flip k d q[i])⊆DiskCovering.N26.Lower.Minimality.FoldChart.ids (placed p flip k d q[j]) := by
    intro x hx
    have mem : orig x∈(DiskCovering.N26.Lower.Minimality.FoldChart.ids (placed p flip k d q[j])).image orig :=
      (img j).symm ▸ eq ▸ (img i ▸ Finset.mem_image_of_mem orig hx)
    obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp mem
    exact site_injective D A hb (B15.Core.Residual.B15Core.original_card D A hb hm full) (low j hv) (low i hx) ev ▸ hv
  have injection : Function.Injective F := by
    intro i j eq
    have ids := Finset.Subset.antisymm (contained eq) (contained eq.symm)
    have hi : i.val<(u.map DiskCovering.N26.Lower.Minimality.FoldChart.ids).length := by simp [u,i.isLt]
    have hj : j.val<(u.map DiskCovering.N26.Lower.Minimality.FoldChart.ids).length := by simp [u,j.isLt]
    have id : (u.map DiskCovering.N26.Lower.Minimality.FoldChart.ids)[i.val]'hi=(u.map DiskCovering.N26.Lower.Minimality.FoldChart.ids)[j.val]'hj := by simpa [u] using ids
    exact Fin.ext (unique.getElem_inj_iff.mp id)
  refine ⟨p.reverse,arc,?_,placedSite,?_,F,injection,?_⟩
  · have cc := arc_next D hb (DiskCovering.N26.Lower.Minimality.FanAddress.first D A (base D A))
    cases rev : p.reverse with
    | false =>
      intro i
      change moving (DiskCovering.N26.Lower.Minimality.PhysicalChart.shift p.ownerOrigin p.reverse (finRotate 15 i))=
        D.boundary.next (moving (DiskCovering.N26.Lower.Minimality.PhysicalChart.shift p.ownerOrigin p.reverse i))
      have step := (DiskCovering.N26.Lower.Minimality.PhysicalChart.circular p.ownerOrigin false) i
      rw [rev,step,cc]
    | true =>
      intro i
      change D.boundary.next (moving (DiskCovering.N26.Lower.Minimality.PhysicalChart.shift p.ownerOrigin p.reverse (finRotate 15 i)))=
        moving (DiskCovering.N26.Lower.Minimality.PhysicalChart.shift p.ownerOrigin p.reverse i)
      have step := (DiskCovering.N26.Lower.Minimality.PhysicalChart.circular p.ownerOrigin true) i
      rw [rev,←cc,step]
  · intro i
    let j := DiskCovering.N26.Lower.Minimality.PhysicalChart.shift p.ownerOrigin p.reverse i
    have small : i.val<15+k := by have := i.isLt; omega
    have residue_eq : residue i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have idx : key i.val=j.val := by
      dsimp only [key]
      rw [rename,ite_eq_left small,PhysicalChart.Placement.rename,ite_eq_left i.isLt,residue_eq]
    change orig (key i.val)=D.boundary.owner (moving j)
    rw [idx]
    simpa only [orig,SignedFan.site,ite_eq_left j.isLt] using DiskCovering.N26.Lower.Minimality.FanTransport.owner D A hb (base D A) j
  · intro j
    have sh := (row j).1
    have e := (row j).2
    cases rev : p.reverse with
    | false =>
      simp only [placed,rev,Bool.false_eq_true,ite_false] at sh e
      change (F j).val={placedSite q[j].a,placedSite q[j].b,placedSite q[j].c} at sh
      have ne := DiskCovering.N26.Lower.Minimality.FullRim.triple_ne (F j) sh
      exact oriented_of_edge D.normalizedCover false placedSite q[j] (F j) ne.1 ne.2.1 ne.2.2
        (by rw [sh]; simp) e
    | true =>
      simp only [placed,rev,ite_true] at sh e
      change (F j).val={placedSite q[j].b,placedSite q[j].a,placedSite q[j].c} at sh
      have ne := DiskCovering.N26.Lower.Minimality.FullRim.triple_ne (F j) sh
      exact oriented_of_edge D.normalizedCover true placedSite q[j] (F j) ne.1.symm ne.2.2 ne.2.1
        (by rw [sh]; simp) e


/-- The finite test needs only the integer outer fan, the 165-bit physical
filling, and the signed query address. It permits each possible deep relabelling. -/
theorem excludes (hm : D.m=26) (hk : A.rim.size≤10) (hR : R≤workingUpper)
    (p : Placement) (flip : Bool) (q : Faces) (listed : q∈B15.Physical.Residual.B15Physical.physicalFaces)
    (test : fits (realFan D A hb full) (realMask D A hb) p flip q=true) : False :=
  B15.Physical.Residual.B15Physical.physical_excludes listed (chart D A hb full hm hk hR p flip q test) hm hb hR

end
end DiskCovering.N26.Lower.Minimality.SignedFan
