module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRays
public import DiskCovering.N29.Lower.B17.K10.Single.SevenOrdinary
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRays
meta import DiskCovering.N29.Lower.B17.K10.Single.SevenOrdinary

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross dot length length_nonneg length_sq sqNorm vsub)
open Geometry.Radial (sqDist_swap)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain K11.Classification.SeventeenEleven.Domain
open Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open DiskCovering.Exact.Interval DiskCovering.N29.Lower.B17.B17Unit22 Fan.B17Unit22.FanProduct Fan.B17Unit22.FanArcs Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter Fan.B17Unit22.FanCoarse
open Fan.B17Unit22.FanFine Fan.B17Unit22.FanOrdinary DiskCovering.N29.Lower.Classification.OriginalArea
open scoped BigOperators Classical
def slice (i j:Fin 128) (m k:Nat):Leaf:=⟨window i,window j,min (32*k) m,min (32*(k+1)) m⟩
def width (m:Nat):Nat:=(m+31)/32

noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}

/-- Both original handovers remain available across the clipped tip. -/
theorem ordinary_handover (M:CappedMinimum 29 n r d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (k:Owner):
    let z:=fun j=>scaled d (ownerAt D hb j)
    ownerTurn D hb k≤clippedFoot (length (z k))+clippedFoot (length (z (tip k))):=by
  let p:=fun j=>scaled d (ownerAt D hb j)
  obtain ⟨a,rad,ball,tie,_⟩:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.switch (D:=D) (hb:=hb) M cap k
  have zl:length a=(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ):=(sq_eq_sq₀ (length_nonneg _) (by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q])).mp ((length_sq _).trans rad)
  have large:=DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.radius_large (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.owner_radii D hb M coarse cap)
  have ray (j:Owner) (h:sqDist a (p j)≤1):Geometry.Basic.VectorAngle.angle a (p j)≤clippedFoot (length (p j)):=by
    apply le_min
    · rw [Geometry.Basic.VectorAngle.angle_symm];exact individual_foot zl (by linarith only [large j]) (by simpa only [sqDist_swap (p j) a] using h)
    · simpa [earCap,zl] using DiskCovering.Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (w:=a) (x:=p j) (r:=1) (by norm_num)
          (by rw [zl];norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]) (by simpa only [sqDist_swap (p j) a,one_pow] using h)
  have same:sqDist a (p (tip k))≤1:=tie ▸ ball
  have point (j:Owner) (h:sqDist a (p j)≤1):0<dot a (p j):=Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=1)
    (by norm_num) ((by norm_num : (1:ℝ)<2).trans (large j)) (by simpa using h)
  have pos:0<dot a a:=by rw [show dot a a=sqNorm a by dsimp [dot,sqNorm];ring,rad];norm_num [B18.Classification.Eighteen.Chord.q]
  have chain:=Geometry.Basic.SignedAngle.value_add_of_halfPlane (point _ ball) pos (point _ same)
  have raw:= (owner_step_of_large D M cap hb (fun j => (by norm_num : (1:ℝ)<2).trans (large j)) k).2.1
  change Geometry.Basic.SignedAngle.value (p k) (p (tip k))=ownerTurn D hb k at raw
  have span:ownerTurn D hb k≤Geometry.Basic.VectorAngle.angle a (p k)+Geometry.Basic.VectorAngle.angle a (p (tip k)):=by
    rw [←raw,←chain];have l:=le_abs_self (Geometry.Basic.SignedAngle.value (p k) a);have h:=le_abs_self (Geometry.Basic.SignedAngle.value a (p (tip k)))
    rw [Geometry.Basic.SignedAngle.abs_value,Geometry.Basic.VectorAngle.angle_symm] at l;rw [Geometry.Basic.SignedAngle.abs_value] at h;linarith only [h,l]
  exact span.trans (add_le_add (ray _ ball) (ray _ same))

theorem original_slab (M:CappedMinimum 29 n r d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (C:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.Chart D Q hb cv) (T:Orientation D.labels) (i:Owner) (live:i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb))
    (a b:Fin 128) (left:Contains (window a) (length (scaled d (ownerAt D hb i))))
    (right:Contains (window b) (length (scaled d (ownerAt D hb (K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i))))):
    let j:=K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i;let x:=scaled d (ownerAt D hb i);let y:=scaled d (ownerAt D hb j)
    let m:=limit (decide (i∈origins D hb)) a b
    ∃ k∈List.range (width m),Domain (slice a b m k) x y ∧
      sqDist x y≤4 ∧ 0<cross x y ∧ (i∉origins D hb→Frame x y) ∧
      Geometry.Basic.SignedAngle.value x y=K11.Classification.SeventeenEleven.Ear.Many.advance D hb i:=by
  let o:=fun j=>scaled d (ownerAt D hb j)
  let old:=origins D hb;let j:=K11.Classification.SeventeenEleven.Ear.Many.next old i;let g:=K11.Classification.SeventeenEleven.Ear.Many.advance D hb i
  let J:=decide (i∈old);let m:=limit J a b
  have h:=Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.original C.ears M coarse cap T i live
  obtain ⟨non,_,turn,zp,zhi,_,_,_⟩:=h
  have cross:0<Geometry.Basic.cross (o i) (o j):=(positive_step M coarse cap C i live).1
  have frame (inactive:i∉origins D hb):Frame (o i) (o j):=by
    obtain ⟨w,norm,ball,tie,_⟩:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.switch (D:=D) (hb:=hb) M cap i
    apply Fan.B17Unit22.FanOrdinary.frame (z:=w) cross norm
    · simpa only [j,old,K11.Classification.SeventeenEleven.Ear.Many.next,inactive,ite_false,o,sqDist_swap _ w] using tie
    · simpa only [o,sqDist_swap _ w] using ball
  have arcA:=Fan.B17Unit22.FanArcs.sound (arcs_checked.2 a) left;have arcB:=Fan.B17Unit22.FanArcs.sound (arcs_checked.2 b) right
  have upper:g≤Real.pi*((m:ℝ)/65536):=by
    have first:=ordinary_handover (D:=D) (hb:=hb) M coarse cap i
    by_cases skip:i∈old
    · have second:=ordinary_handover (D:=D) (hb:=hb) M coarse cap (tip i)
      have cut:j=tip (tip i):=by simp [j,K11.Classification.SeventeenEleven.Ear.Many.next,skip,tip]
      have endAt:g=ownerTurn D hb i+ownerTurn D hb (tip i):=by simp [g,K11.Classification.SeventeenEleven.Ear.Many.advance,show i∈origins D hb from skip]
      have footprint:g≤foot (length (o i))+foot (length (o j))+2*earCap:=by
        rw [endAt,cut];dsimp only [clippedFoot] at first second
        linarith only [first,second,min_le_left (foot (length (o i))) earCap,
          min_le_right (foot (length (o (tip i)))) earCap,min_le_left (foot (length (o (tip (tip i))))) earCap]
      let H:=length (vsub (o i) (o j))/2
      have edge:4*H^2=sqDist (o i) (o j):=by dsimp [H];rw [div_pow,length_sq];unfold sqNorm sqDist vsub;ring
      have H0:0≤H:=div_nonneg (length_nonneg _) (by norm_num)
      have H1:H≤1:=by nlinarith only [edge,zhi,H0]
      have radi:=DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.owner_radii D hb M coarse cap
      have bound (k:Owner):351/100≤length (o k):=by have p:=(radi k).1;norm_num [ownerRange,B18.Classification.Eighteen.Chord.q] at p;linarith only [p]
      have abs:=B17Unit22.OrdinaryFoot.chord_turn (o i) (o j) H H0 H1 edge (bound _) (bound _) (turn.symm ▸ non)
      have p:=DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains.1
      norm_num [DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds] at p
      have low:g≤Real.pi*((Fan.B17Unit22.FanArcs.cuts[a.val]?.getD 0+Fan.B17Unit22.FanArcs.cuts[b.val]?.getD 0+9346:Nat):ℝ)/65536:=by
        dsimp only [arc] at arcA arcB;push_cast at arcA arcB ⊢
        linarith only [footprint,arcA,arcB,cap_arc,p]
      have top:g≤Real.pi*(12100/65536):=by rw [turn] at abs;linarith only [abs,H1,p]
      have m':m=min (Fan.B17Unit22.FanArcs.cuts[a.val]?.getD 0+Fan.B17Unit22.FanArcs.cuts[b.val]?.getD 0+9346) 12100:=by simp only [m,J,decide_eq_true skip,Fan.B17Unit22.FanFine.limit,ite_true]
      rw [m'];rcases le_total (Fan.B17Unit22.FanArcs.cuts[a.val]?.getD 0+Fan.B17Unit22.FanArcs.cuts[b.val]?.getD 0+9346) 12100 with small|large
      · rw [min_eq_left small];linarith only [low]
      · rw [min_eq_right large];exact top
    · have cut:j=tip i:=by simp [j,K11.Classification.SeventeenEleven.Ear.Many.next,skip]
      have endAt:g=ownerTurn D hb i:=by simp [g,K11.Classification.SeventeenEleven.Ear.Many.advance,show i∉origins D hb from skip]
      have pay:g≤foot (length (o i))+foot (length (o j)):=by
        rw [endAt,cut];exact first.trans (add_le_add (min_le_left ..) (min_le_left ..))
      dsimp only [arc] at arcA arcB
      have value : m=Fan.B17Unit22.FanArcs.cuts[a.val]?.getD 0+Fan.B17Unit22.FanArcs.cuts[b.val]?.getD 0 := by
        dsimp only [m]
        rw [show J=false from decide_eq_false skip]
        rfl
      rw [value]
      push_cast at arcA arcB ⊢
      linarith only [arcA,arcB,pay]
  let ξ (k:Nat):=Real.pi*(((min (32*k) m:Nat):ℝ)/65536)
  have range:0<m ∧ m≤12100:=limit_range _ _ _
  have last:(width m-1)+1=width m ∧ min (32*width m) m=m:=by dsimp [width];omega
  obtain ⟨k,l,h⟩:=Fan.B17Unit22.FanProduct.bin ξ g (n:=width m-1) (by simpa [ξ] using non)
      (by simpa only [ξ,last.1,last.2] using upper)
  refine ⟨k.val,List.mem_range.mpr (by simpa [last.1] using k.isLt),?_,zhi,cross,frame,turn⟩
  have nn:∀ q:Fin 128,0≤(window q).lo:=by native_decide
  exact ⟨min_le_min (by omega) le_rfl,(Nat.min_le_right _ _).trans range.2,nn _,nn _,left,right,
    by rw [turn];change ξ k.val≤g;exact l,by rw [turn];change g≤ξ (k.val+1);exact h⟩

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans
