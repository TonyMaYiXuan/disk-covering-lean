module

public import DiskCovering.N30.Lower.B17.Ears.Caps.EarCapPartition
public import DiskCovering.N30.Lower.B17.Ears.Caps.EarCapLong

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Ears.Caps.EarCapOriginal
open Root (upperRadius)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator
open Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open B16.StarFaceGeometry B18.Caps.Quad.B18Actual.QuadLedger B18.K9.Shell.Ears.NinePath.Ring
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.N30.Lower.B17.Ears.Caps.EarCapLedger DiskCovering.N30.Lower.B17.Ears.Caps.EarCapTariff DiskCovering.N30.Lower.B17.Ears.Caps.EarCapRing DiskCovering.N30.Lower.B17.Ears.Caps.EarCapSettle DiskCovering.N30.Lower.B17.Ears.Caps.EarCapPartition Cuts.CutPrices
open scoped Classical BigOperators
noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D"=>M.diagram

/-- The price layout is relative to the first true owner of the three-edge cut. -/
def Aligned (g:Layout) (hb:M.diagram.B=17) (o:Fin M.diagram.B):Prop:=
  (∀j, g.m.val≤j.val → g.mark≠some j → g.mark≠some (j-1) →
    face D (order M hb o j)∈layer D (Q D) 1) ∧
  (∀j,g.mark=some j → starts D (order M hb o j))

theorem excluded (hm:M.diagram.m=30) (hb:M.diagram.B=17) (mix:MixedSpan D) (g:Layout) (K:legal g)
    {o:Fin M.diagram.B} (W:Classification.ThreeEdge.Cut D o (path D o g.m.val)) (f h j:M.diagram.Face)
    (aF:O D o∈f.val) (pF:W.p∈f.val) (pG:W.p∈h.val) (sG:W.s∈h.val)
    (sJ:W.s∈j.val) (bJ:O D (path D o g.m.val)∈j.val)
    (fg:f≠h) (fj:f≠j) (gj:h≠j) (off:Disjoint ({f,h,j}:Finset _) (Classification.ThreeEdge.capFaces D W))
    (hi:∀t∈({f,h,j}:Finset _),2≤(t.val∩Q D).card) (card:g.m.val+2*g.hat.val≤(Classification.ThreeEdge.capFaces D W).card+1)
    (matchRing:Aligned M g hb o):False:=by
  obtain ⟨p,good,payment⟩:=DiskCovering.N30.Lower.B17.Ears.Caps.EarCapLong.page g K
  have slopes:(0:ℚ)≤(p.turn:ℚ)/100:=by positivity
  have smallM:1≤g.m.val:=by
    rcases g with ⟨m,e,w⟩
    change 1 ≤ m.val
    cases e with
    | none =>
      rcases K with (⟨_, h⟩ | ⟨_, h⟩) | h
      · change m.val = 2 at h; omega
      · change m.val = 6 at h; omega
      · cases h
    | some _ =>
      rcases K with ⟨_, h, _⟩ | ⟨⟨_, h⟩ | ⟨_, h⟩, _⟩
      · change 2 ≤ m.val at h; omega
      · change 6 ≤ m.val at h; omega
      · change 7 ≤ m.val at h; omega
  let cap:=Classification.ThreeEdge.capFaces D W
  let T:=(∑i∈cap,area i upperRadius)+(area f upperRadius+area h upperRadius+area j upperRadius)
  let N:=order M hb o
  let y:=fun i:Ix=>radial (outerRadius D (N i))
  let x:=fun i:Ix=>charge D ((p.turn:ℚ)/100) (N i)+(if i∈inside g.m then 0 else area (assigned D (N i)) upperRadius)
  have form:=forms g K
  have nextPoint (i:Ix):N (i+1)=Classification.B17Profile.Outer.SeventeenProfile.N D (N i):=(next M hb o i).symm
  have localBound (u:Ix) (used:keep g u=true):
      (∑i∈group g u,x i)+(if u=0 then T else 0)+adjustment g p y u≤(ceiling g p u:ℝ):=by
    obtain ⟨r,rr,_hit,rk,first,last,fee⟩:=good.2.2.1 u used
    let A:=r.tariff p
    let b:=backwards g p u
    have valid:check A 47 (region A)=true:=List.all_eq_true.mp payment r rr
    have slope:A.turn=(p.turn:ℚ)/100:=rfl
    have adj:adjustment g p y u=finish D A b (N u) (N (after g u)):=by
      dsimp only [adjustment,finish,y,A,b]
      rw [first,last];push_cast;ring
    rw [adj,fee]
    by_cases start:u=0
    · subst u
      have r2:r.kind=2:=by simpa [kind] using rk
      have triple:A.triple=true:=by simp [A,EarCapRing.Roof.tariff,r2]
      have span:g.m.val-1≤A.span:=by
        have mf:=good.1
        simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at mf
        simp only [A,EarCapRing.Roof.tariff,r2,ite_true]
        have idx:=mf.1.1.1
        omega
      have H:=DiskCovering.N30.Lower.B17.Ears.Caps.EarCapLedger.cut D A b triple (slope ▸ slopes) valid hb smallM (by have:=g.m.isLt;omega) span W f h j aF pF pG sG sJ bJ
      have zero:N 0=o:=by
        have h0 := (position M hb o 0).symm
        change N 0 = o at h0
        exact h0
      have end_:N (after g 0)=path D o g.m.val:=by simpa [DiskCovering.N30.Lower.B17.Ears.Caps.EarCapRing.after,DiskCovering.N30.Lower.B17.Ears.Caps.EarCapRing.advance,N] using (position M hb o g.m.val).symm
      have xm:(∑j∈group g 0,x j)=∑s∈steps D o g.m.val,charge D A.turn s:=by
        rw [form.2.1,←to_arc M hb o g.m,Finset.sum_image N.injective.injOn]
        apply Finset.sum_congr rfl
        intro i mem
        change i∈inside g.m at mem
        simp only [x,ite_eq_left mem,add_zero,slope]
      simp only [xm,ite_true,zero,end_]
      dsimp only [T,cap]
      linarith only [H]
    · obtain ⟨earGroup,unitGroup⟩:=form.2.2 u used start
      by_cases ear:g.mark=some u
      · obtain ⟨grp,a,ne,um,vm⟩:=earGroup ear
        have r1:r.kind=1:=by simpa [kind,start,ear] using rk
        have H:=DiskCovering.N30.Lower.B17.Ears.Caps.EarCapLedger.ear D A b (by simp [A,EarCapRing.Roof.tariff,r1]) (by simp [A,EarCapRing.Roof.tariff,r1]) (slope ▸ slopes) valid (N u) (matchRing.2 _ ear)
        have out:u∉inside g.m:=by simp [inside,Nat.not_lt.mpr um]
        have out':u+1∉inside g.m:=by simp [inside,Nat.not_lt.mpr vm]
        have add2:u+2=u+1+1:=by abel
        rw [grp,Finset.sum_pair ne,a,add2]
        simp only [ite_eq_right start,add_zero,x,ite_eq_right out,ite_eq_right out',nextPoint]
        rw [slope] at H
        linarith only [H]
      · obtain ⟨grp,a,um⟩:=unitGroup ear
        have old:g.mark≠some (u-1):=by
          intro h
          have back:(u-1)+1=u:=by simp
          simp [keep,start,h,back] at used
        have r0:r.kind=0:=by simpa [kind,start,ear] using rk
        have H:=DiskCovering.N30.Lower.B17.Ears.Caps.EarCapLedger.ordinary D A b (by simp [A,EarCapRing.Roof.tariff,r0]) (by simp [A,EarCapRing.Roof.tariff,r0]) (slope ▸ slopes) valid (N u)
          (matchRing.1 u um ear old)
        have out:u∉inside g.m:=by simp [inside,Nat.not_lt.mpr um]
        rw [grp,Finset.sum_singleton,a]
        simp only [ite_eq_right start,add_zero,x,ite_eq_right out,nextPoint]
        rw [slope] at H
        linarith only [H]
  exact total M hm hb mix g p good W f h j ⟨fg,fj,gj⟩ off hi card (settle g p K good x y T localBound)

end
end DiskCovering.N30.Lower.B17.Ears.Caps.EarCapOriginal
