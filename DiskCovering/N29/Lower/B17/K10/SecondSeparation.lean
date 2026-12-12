module

public import DiskCovering.N29.Lower.B17.K10.SecondTransport
public import DiskCovering.Geometry.Basic.PrincipalAngleLift

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral B17Unit22.SecondFrontier Geometry.Wheel.PolarChordDistance Geometry.Basic.PrincipalAngleLift
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {F : Frame D S} {C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

def oriented (W : Winding F C) (i : Fin W.row.walk.length) :=
  W.sign*Geometry.Basic.SignedAngle.turn (W.point i) (W.point (finRotate W.row.walk.length i))

theorem oriented_abs (W : Winding F C) (i : Fin W.row.walk.length) : |oriented W i|≤(gap:ℝ) := by
  rcases W.unitSign with h|h <;> simpa [oriented,h] using W.angle i

theorem subarc_price (W : Winding F C) (I : Finset (Fin W.row.walk.length)) :
    max (-(I.card:ℝ)*(gap:ℝ)) (1-((Finset.univ\I).card:ℝ)*(gap:ℝ))≤∑ i∈I,oriented W i ∧
    ∑ i∈I,oriented W i≤min ((I.card:ℝ)*(gap:ℝ)) (1+((Finset.univ\I).card:ℝ)*(gap:ℝ)) := by
  have band (J : Finset (Fin W.row.walk.length)) :
      -((J.card:ℝ)*(gap:ℝ))≤∑ i∈J,oriented W i ∧ ∑ i∈J,oriented W i≤(J.card:ℝ)*(gap:ℝ) := by
    have hi:=Finset.sum_le_sum (s:=J) fun i _=>(abs_le.mp (oriented_abs W i)).2
    have lo:=Finset.sum_le_sum (s:=J) fun i _=>(abs_le.mp (oriented_abs W i)).1
    constructor
    · simpa [nsmul_eq_mul] using lo
    · simpa [nsmul_eq_mul] using hi
  have all:=Finset.sum_sdiff (f:=oriented W) (Finset.subset_univ I)
  rw [show ∑ i,oriented W i=1 from W.turnSum] at all
  obtain ⟨il,ih⟩:=band I
  obtain ⟨jl,jh⟩:=band (Finset.univ\I)
  constructor
  · exact max_le (by linarith only [il]) (by linarith only [all,jh])
  · exact le_min ih (by linarith only [all,jl])

/-- The same physical crossings supply the whole unwrapped path, including the endpoint rotation. -/
theorem path_window (W : Winding F C) (k : Nat) (path : Nat→Fin W.row.walk.length)
    (next : ∀ i,i<k→path (i+1)=finRotate W.row.walk.length (path i))
    (simple : Set.InjOn path (Finset.range k : Set Nat)) :
    ∃ u : ℝ, let I:=(Finset.range k).image path
      max (-(k:ℝ)*(gap:ℝ)) (1-((Finset.univ\I).card:ℝ)*(gap:ℝ))≤u ∧
      u≤min ((k:ℝ)*(gap:ℝ)) (1+((Finset.univ\I).card:ℝ)*(gap:ℝ)) ∧
      (turnRotation (W.sign*u)).apply (W.point (path 0))=W.point (path k) := by
  let p:=fun i=>W.point (path i)
  let I:=(Finset.range k).image path
  let L:=Geometry.Basic.PrincipalAngleLift.actual (n:=k) p (fun i _=>by dsimp [p];rw [W.onCircle];norm_num [boundary])
  let t:=L.angle k-L.angle 0
  have identity : W.sign*t=∑ i∈I,oriented W i:=by
    dsimp only [t,I];rw [L.total,Finset.sum_image simple]
    unfold Geometry.Basic.PrincipalAngleLift.«prefix»
    rw [Finset.mul_sum];apply Finset.sum_congr rfl
    intro i hi;unfold oriented;dsimp only [p];rw [next i (Finset.mem_range.mp hi)]
  have card : I.card=k:=by rw [show I=(Finset.range k).image path from rfl,Finset.card_image_of_injOn simple,Finset.card_range]
  have limits:=subarc_price W I
  rw [card,←identity] at limits
  refine ⟨W.sign*t,limits.1,limits.2,?_⟩
  have s : W.sign*(W.sign*t)=t:=by rcases W.unitSign with h|h <;> simp [h]
  rw [s]
  change (turnRotation t).apply (p 0)=p k
  have l0:=L.polar 0 (Nat.zero_le _)
  have lk:=L.polar k le_rfl
  rw [show length (p 0)=boundary from W.onCircle _] at l0
  rw [show length (p k)=boundary from W.onCircle _] at lk
  rw [l0,turnRotation_polar,show L.angle 0+t=L.angle k by dsimp [t];ring]
  exact lk.symm
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross length vsub)
open Geometry.Rod (orient)
open Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SecondFrontier
open scoped BigOperators Classical
noncomputable section

def excess (a b x : Point) := sqDist x a-sqDist x b

theorem equal_on_triangle {a b p q r : Point} (off : orient p q r≠0)
    (p0 : excess a b p=0) (q0 : excess a b q=0) (r0 : excess a b r=0) : a=b := by
  have u : 2*orient p q r*(a.1-b.1)=
      (q.2-p.2)*(excess a b r-excess a b p)-(r.2-p.2)*(excess a b q-excess a b p) := by
    dsimp [orient,cross,vsub,excess,sqDist];ring
  have v : 2*orient p q r*(a.2-b.2)=
      (r.1-p.1)*(excess a b q-excess a b p)-(q.1-p.1)*(excess a b r-excess a b p) := by
    dsimp [orient,cross,vsub,excess,sqDist];ring
  have h : 2*orient p q r≠0:=mul_ne_zero (by norm_num) off
  rw [p0,q0,r0] at u v
  simp only [sub_self,mul_zero] at u v
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_left h))
    (sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_left h))

/-- Two chords contained in different closed nearest-site cells cannot cross transversely.
All four ties are permitted at the original endpoints. -/
theorem no_alternation {a b p q r s : Point} (distinct : a≠b)
    (p0 : sqDist p a≤sqDist p b) (q0 : sqDist q a≤sqDist q b)
    (r0 : sqDist r b≤sqDist r a) (s0 : sqDist s b≤sqDist s a)
    (a0 : 0<orient p q r) (b0 : orient p q s<0)
    (c0 : orient r s p<0) (d0 : 0<orient r s q) : False := by
  let l:=excess a b
  have p' : l p≤0:=sub_nonpos.mpr p0
  have q' : l q≤0:=sub_nonpos.mpr q0
  have r' : 0≤l r:=sub_nonneg.mpr r0
  have s' : 0≤l s:=sub_nonneg.mpr s0
  have relation : orient r s q*l p+(-orient r s p)*l q+orient p q s*l r+(-orient p q r)*l s=0 := by
    dsimp [l,excess,sqDist,orient,cross,vsub];ring
  have P:=mul_nonpos_of_nonneg_of_nonpos d0.le p'
  have Q:=mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr c0.le) q'
  have R:=mul_nonpos_of_nonpos_of_nonneg b0.le r'
  have S:=mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a0.le) s'
  have ep : orient r s q*l p=0:=by linarith only [P,Q,R,S,relation]
  have eq : (-orient r s p)*l q=0:=by linarith only [P,Q,R,S,relation]
  have er : orient p q s*l r=0:=by linarith only [P,Q,R,S,relation]
  exact distinct (equal_on_triangle a0.ne' ((mul_eq_zero.mp ep).resolve_left d0.ne')
    ((mul_eq_zero.mp eq).resolve_left (neg_ne_zero.mpr c0.ne)) ((mul_eq_zero.mp er).resolve_left b0.ne))

variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {F : Frame D S} {C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

def chordsSeparated (W : Winding F C) :=
  ∀ i j : Fin W.row.walk.length,(W.row.walk.get i).b≠(W.row.walk.get j).b →
    let t:=finRotate W.row.walk.length
    let p:=W.point i;let q:=W.point (t i);let r:=W.point j;let s:=W.point (t j)
    ¬(0<orient p q r ∧ orient p q s<0 ∧ orient r s p<0 ∧ 0<orient r s q)

theorem separated (W : Winding F C) (M : CappedMinimum 29 n r d) : chordsSeparated W := by
  let t:=finRotate W.row.walk.length
  let e:=fun i=>W.row.walk.get i
  let site:=fun i=>shellPoint C (e i).b
  have both (i) : nearest d (site i) (W.point i) ∧ nearest d (site i) (W.point (t i)) := by
    obtain ⟨_,_,_,_,_,one⟩:=W.cut i
    obtain ⟨_,_,_,_,_,two⟩:=W.cut (t i)
    refine ⟨(one _ (by simp [site,e])).1,?_⟩
    dsimp only [site,e,t];rw [W.next]
    exact (two (shellPoint C (W.row.walk.get (t i)).a) List.mem_cons_self).1
  intro i j diff
  dsimp only
  intro alternating
  have bad : rho d (site i)≠rho d (site j):=by
    intro id
    have xp:=congrArg Prod.fst id
    have yp:=congrArg Prod.snd id
    change B17Unit22.DeepCircle.Q*(d (site i)).1=B17Unit22.DeepCircle.Q*(d (site j)).1 at xp
    change B17Unit22.DeepCircle.Q*(d (site i)).2=B17Unit22.DeepCircle.Q*(d (site j)).2 at yp
    have qq : B17Unit22.DeepCircle.Q≠0:=by norm_num [B17Unit22.DeepCircle.Q]
    have ij:=M.distinct (Prod.ext (mul_left_cancel₀ qq xp) (mul_left_cancel₀ qq yp))
    have eij:Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (e i).b=Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (e j).b:=(DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C).injective ij
    have inj : Function.Injective Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex:=by decide
    exact diff (inj eij)
  obtain ⟨a,b,c,f⟩:=alternating
  exact no_alternation bad ((both i).1 (site j)) ((both i).2 (site j)) ((both j).1 (site i)) ((both j).2 (site i)) a b c f
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
