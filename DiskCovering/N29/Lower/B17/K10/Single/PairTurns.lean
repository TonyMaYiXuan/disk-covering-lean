module

public import DiskCovering.N29.Lower.B17.K10.Single.PairPhysical
public import DiskCovering.N29.Lower.B17.K10.SecondAreaSign

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (Rotation blend cross vsub)
open Geometry.Rod (orient)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SwitchMatrix B17Unit22.SecondFrontier DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle Geometry.Basic.OrthogonalPhase
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

theorem chain_area (A : Drawn C) :
    0≤orientation A.direction*(∑ j : Slot10,cross (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.circleSites C j) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.circleSites C (j+1))) := by
  let x:=fun i : Core=>A.V (coreNode i)
  have X (i : Slot10) : x (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex i)=reflected A.direction (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.circleSites C i):=by
    change A.V (coreNode _)=_
    rw [A.raw _ (node_index.2.1 _).2.1,(original_sites C).2]
    rfl
  have sign (j : Slot10) : cross (x (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j)) (x (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (j+1)))=
      orientation A.direction*cross (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.circleSites C j) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.circleSites C (j+1)):=by
    rw [X,X];cases A.direction <;> simp [orientation,reflected,reflect_cross]
  have one (i : Core) : 0≤twice (x (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.corner C.key i 0)) (x (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.corner C.key i 1)) (x (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.corner C.key i 2)):=by
    have face:=A.area (faceCore i)
    have namedCore:=node_index.2.2.2.2.1 i
    have app : value A.V (named C.key (faceCore i))=twice (x (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.corner C.key i 0)) (x (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.corner C.key i 1)) (x (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.corner C.key i 2))/2:=by
      dsimp only [named];rw [ite_eq_left namedCore.1,namedCore.2]
      dsimp [value,corner,lift3,twice,orient,cross,vsub,x];ring
    let f:=originalFace C (faceCore i)
    have hp:=A.positive f
    have pos : 0≤DiskCovering.N29.Lower.Classification.OriginalArea.area A.T d f.val:=by
      rw [DiskCovering.N29.Lower.Classification.OriginalArea.area,dite_eq_left f.property]
      change 0≤orient (DiskCovering.N29.Lower.Classification.OriginalArea.p d (A.T.val f).1) (DiskCovering.N29.Lower.Classification.OriginalArea.p d (A.T.val f).2.1) (DiskCovering.N29.Lower.Classification.OriginalArea.p d (A.T.val f).2.2)/2
      unfold DiskCovering.N29.Lower.Classification.OriginalArea.p;rw [DiskCovering.N29.Lower.Classification.OriginalArea.scaled_orient];exact div_nonneg (mul_nonneg (sq_nonneg _) hp.le) (by norm_num)
    rw [←face,app] at pos;linarith only [pos]
  have paid:=Finset.sum_nonneg (s:=Finset.univ) fun i _=>one i
  rw [←Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.core_stokes C.key x] at paid
  dsimp only [Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area,Function.comp_apply] at paid
  simp_rw [sign] at paid;rw [←Finset.mul_sum] at paid;linarith only [paid]

theorem anchor (A : Drawn C) (W : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding A.frame C) (j : Slot10) (f : Core) (hit : deepSide C j f) :
    ∃ i,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.represents W.row i j f ∧ A.V (crossNode j)=reflected A.direction (W.point i) := by
  obtain ⟨i,marks⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.locate W j f hit
  obtain ⟨aa,bb,cc,oo⟩:=marks
  have ofH : (W.row.walk.get i).outer=faceSide j:=Fin.ext (oo.trans (by simp [faceSide,Nat.add_comm]))
  obtain ⟨σ,sm,point,_⟩:=W.cut i
  obtain ⟨radius,_,_,_,_,t,tm,mix⟩:=A.crosses j f hit
  have realCore : originalFace C (faceCore f)=coreFace C f:=by
    obtain ⟨l,eq⟩:=node_index.2.2.2.2.1 f
    simp [originalFace,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.realizedFace,l,eq]
  have realSide : originalFace C (faceSide j)=outsideFace C j:=by
    obtain ⟨l,eq⟩:=node_index.2.2.2.2.2.1 j
    simp [originalFace,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.realizedFace,l,eq]
  let v:=A.frame.center (outsideFace C j)
  let u:=A.frame.center (coreFace C f)
  have comb (p q : Point) (a:ℝ) : blend a (reflected A.direction p) (reflected A.direction q)=reflected A.direction (blend a p q):=by
    cases A.direction <;> apply Prod.ext
    all_goals dsimp [reflected,reflect,blend]
    ring
  rw [A.witnesses,A.witnesses,realCore,realSide,comb] at mix
  have chosen : W.point i=blend σ v u:=by
    rw [ofH,cc] at point
    change W.point i=blend σ (A.frame.center (originalFace C (faceSide j))) u at point
    rw [realSide] at point
    exact point
  have inside:= (W.contact (W.row.walk.get i) (List.get_mem W.row.walk i)).1
  rw [cc] at inside
  have wt:=W.onCircle i
  rw [chosen] at wt
  rw [mix,reflected_length] at radius
  have time:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.unique_time inside tm.1 sm.1 radius wt
  exact ⟨i,⟨aa,bb,cc,oo⟩,by rw [chosen,←time];exact mix⟩

theorem windows (A : Drawn C) (W : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding A.frame C) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) {j k : Slot10} {f g : Core}
    (a : deepSide C j f) (b : deepSide C k g) (h : Fin 6) (n : 0<h.val) (endAt : k=j+(h.val:Slot10)) :
    ∃ u:ℝ,max 0 (1-((10-h.val:Nat):ℝ)*(gap:ℝ))≤u ∧ u≤min 1 (h.val*(gap:ℝ)) ∧
      rotatePoint u (A.V (crossNode j))=A.V (crossNode k) := by
  obtain ⟨i,id,x⟩:=anchor A W j f a
  obtain ⟨l,ed,y⟩:=anchor A W k g b
  have labels : (W.row.walk.get l).a=(W.row.walk.get i).a+(h.val:Slot10):=by rw [id.1,ed.1,endAt]
  obtain ⟨u,lo,hi,rotate⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.direct_window W M cap h n labels
  have sign:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.handedness W M cap coarse A.direction (chain_area A)
  rw [sign] at rotate
  refine ⟨u,lo,hi,?_⟩
  rw [x,y,←rotate]
  cases A.direction <;> apply Prod.ext
  all_goals
    simp [orientation,reflected,reflect,rotatePoint,Geometry.Basic.PrincipalAngleLift.turnRotation,Geometry.Basic.Rotation.apply,Real.cos_neg,Real.sin_neg]
  ring_nf
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
