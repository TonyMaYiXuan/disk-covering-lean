module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansTriangleBank
public import DiskCovering.N29.Lower.B17.Fan.CornerGeometry
public import DiskCovering.N29.Lower.B17.K10.FanOrientation
public import DiskCovering.N29.Lower.B17.Fan.FineBounds

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.B17.B17Unit22 DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle Fan.B17Unit22.FanCorners DiskCovering.N29.Lower.Classification.OriginalArea Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}

def before (a b s:Point):ℝ:=corner a b s-corner a b (0,0)
def after (a b s:Point):ℝ:=corner b s a-corner b (0,0) a

theorem spend_corners {a b c s:Point} (ab:0<cross a b) (bc:0<cross b c)
    (l:0<orient s a b) (r:0<orient s b c): after a b s+before b c s=0:=by
  have h:=same_subdivision (u:=vsub c b) (v:=vsub a b) (w:=vsub s b) (z:=vsub (0,0) b)
    (by dsimp [orient,cross,vsub] at r ⊢;nlinarith only [r])
    (by dsimp [orient,cross,vsub] at l ⊢;nlinarith only [l])
    (by dsimp [cross,vsub] at bc ⊢;nlinarith only [bc])
    (by dsimp [cross,vsub] at ab ⊢;nlinarith only [ab])
  unfold before after corner
  linarith only [h]

def corners (D:PhysicalDiagram d m r) (hb:(positiveOwners d).card=17) (E:K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (i:Owner):ℝ×ℝ:=
  let x:=scaled d (ownerAt D hb i)
  let y:=scaled d (ownerAt D hb (K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i))
  let z:=scaled d (E.w i)
  (before x y z,after x y z)

theorem actual_pair (C:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.Chart D S hb cv) (M:CappedMinimum 29 n r d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (i j:Owner) (im:i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)) (jm:j∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb))
    (touch:K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i=j) (same:C.ears.w i=C.ears.w j):
    (corners D hb C.ears i).2+(corners D hb C.ears j).1=0:=by
  obtain ⟨o,p⟩:=positive_step M coarse cap C i im
  obtain ⟨q,r⟩:=positive_step M coarse cap C j jm
  simp only [touch,same] at o p
  simp only [corners,touch,same]
  exact spend_corners o q p r

theorem true_line (q:Triangle.Line) (mem:q∈Triangle.lines) (M:CappedMinimum 29 n r d)
    (cap:r≤(Root.cap:ℝ)) (T:Orientation D.labels) (pos:∀f,0<tripleArea d (T.val f))
    {a b s:Fin n} (f:Finset (Fin n)) (fact:f∈D.labels.1) (sa:s≠a) (sb:s≠b) (ab:a≠b)
    (ids:f={s,a,b}):
    area T d f+(9/20:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f s+
       (if q.count=0 then 0 else (1/5:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f a)+
       (if q.count=2 then (1/5:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f b else 0) ≤
       (q.cap:ℝ)+(q.slope:ℝ)*sqDist (p d a) (p d b):=by
  let v:Fin 3→Fin n:=![s,a,b]
  have inj:Function.Injective v:=by intro i j h;fin_cases i <;> fin_cases j <;> simp_all [v]
  have image:Finset.univ.image v=f:=by rw [ids];ext i;simp [v,Fin.exists_fin_succ,eq_comm,or_left_comm,or_comm]
  have bill:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.triangle_fee M cap T pos v inj (image.symm ▸ fact) (Triangle.w q) (Triangle.d q) q.cap
       (Bool.and_eq_true_iff.mp (Triangle.good q mem)).2
  rw [image] at bill
  by_cases zero:q.count=0 <;> by_cases two:q.count=2 <;>
    norm_num [Fin.sum_univ_three,v,Triangle.w,Triangle.d,zero,two] at bill ⊢ <;> linarith only [bill]
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (gram)
open Geometry.Basic (cross dot length length_sq sqNorm vsub)
open Exact.Interval Exact.Interval.ScalarTrigInterval DiskCovering.N29.Lower.B17.B17Unit22 Fan.B17Unit22.FanScalar Fan.B17Unit22.FanOrdinary Fan.B17Unit22.FanFine DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle
open scoped Classical

def constructRay (k:Nat):Trigs:=
  if k≤256 then atPoint ((k:ℚ)/512) else
  let v:=atPoint (((512-k:Nat):ℚ)/512)
  ⟨v.sin,negBounds v.cos⟩

def rayTable:Vector Trigs 513:=Vector.ofFn fun i=>constructRay i.val
def ray (k:Nat):Trigs:=if h:k<513 then rayTable.get ⟨k,h⟩ else constructRay k
theorem ray_eq (k:Nat):ray k=constructRay k:=by
  unfold ray
  split
  · rename_i hk
    exact Vector.getElem_ofFn hk
  · rfl

theorem ray_encloses (k:Nat) (hk:k≤512):
    Contains (ray k).sin (Real.sin (Real.pi*((k:ℝ)/512))) ∧
    Contains (ray k).cos (Real.cos (Real.pi*((k:ℝ)/512))):=by
  rw [ray_eq]
  by_cases h:k≤256
  · have r:(k:ℚ)≤256:=by exact_mod_cast h
    simpa [constructRay,h] using sample_sound (t:=(k:ℚ)/512) ⟨by positivity,by linarith⟩
  let j:=512-k
  have α:(j:ℚ)≤256:=by exact_mod_cast (show j≤256 by dsimp [j];omega)
  have hit:=sample_sound (t:=(j:ℚ)/512) ⟨by positivity,by linarith⟩
  have eq:Real.pi*((k:ℝ)/512)=Real.pi-Real.pi*((j:ℝ)/512):=by
    dsimp [j];rw [Nat.cast_sub hk];push_cast;ring
  rw [eq,Real.sin_pi_sub,Real.cos_pi_sub]
  simpa [constructRay,h,j] using And.intro hit.1 (negBounds_contains hit.2)

def sineBox (t:Leaf):Bounds:=⟨(pointAt t.lo).sin.lo,(pointAt t.hi).sin.hi⟩
def cosBox (t:Leaf):Bounds:=⟨(pointAt t.hi).cos.lo,(pointAt t.lo).cos.hi⟩
def testPoint (X Y:Bounds) (k:Nat):Bool:=
  let t:=ray k
  decide ((mulBounds X t.sin).hi≤(mulBounds Y t.cos).lo)
def test (A B S C:Bounds):Nat→Bool:=
  let X:=subBounds A (mulBounds B C)
  let Y:=mulBounds B S
  testPoint X Y

def bisect (f:Nat→Bool) (n a b:Nat):Nat:=
  match n with
  | 0=>a
  | n+1=>let k:=(a+b+1)/2
         if f k then bisect f n k b else bisect f n a (k-1)

def index (A B S C:Bounds):Nat:=
  let f:=test A B S C;let k:=bisect f 9 0 511
  if k<512 ∧ f k=true then k else 0

private theorem sample_encloses (k : Nat) (hk : k≤12100) :
    Contains (pointAt k).sin (Real.sin (Real.pi*((k:ℝ)/65536))) ∧
    Contains (pointAt k).cos (Real.cos (Real.pi*((k:ℝ)/65536))) := by
  have range : 0≤(k:ℚ)/65536 ∧ (k:ℚ)/65536≤1/2 := by
    have bound : (k:ℚ)≤12100:=by exact_mod_cast hk
    exact ⟨by positivity,by linarith only [bound]⟩
  let z := Real.pi*((k:ℝ)/65536)
  have sample : Contains (atPoint ((k:ℚ)/65536)).sin (Real.sin z) ∧
      Contains (atPoint ((k:ℚ)/65536)).cos (Real.cos z) := by
    simpa only [z,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using sample_sound range
  exact Eq.mpr (congrArg (fun (b : Trigs) =>
    Contains b.sin (Real.sin z) ∧ Contains b.cos (Real.cos z)) (pointAt_eq hk)) sample

private theorem phase_span {L H : Trigs} {l x h : ℝ}
    (lo : Contains L.sin (Real.sin l) ∧ Contains L.cos (Real.cos l))
    (hi : Contains H.sin (Real.sin h) ∧ Contains H.cos (Real.cos h))
    (nl : 0≤l) (lx : l≤x) (xh : x≤h) (up : h≤Real.pi/2) :
    Contains ⟨L.sin.lo,H.sin.hi⟩ (Real.sin x) ∧
    Contains ⟨H.cos.lo,L.cos.hi⟩ (Real.cos x) := by
  have sl:=Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos,nl]:-(Real.pi/2)≤l) (xh.trans up) lx
  have sh:=Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos,nl,lx]:-(Real.pi/2)≤x) up xh
  have cl:=Real.cos_le_cos_of_nonneg_of_le_pi (nl.trans lx) (by linarith only [up,Real.pi_pos]) xh
  have ch:=Real.cos_le_cos_of_nonneg_of_le_pi nl (by linarith only [xh,up,Real.pi_pos]) lx
  exact ⟨⟨lo.1.1.trans sl,sh.trans hi.1.2⟩,⟨hi.2.1.trans cl,ch.trans lo.2.2⟩⟩

attribute [local irreducible] pointAt in
theorem phase_encloses {t:Leaf} {a b:Point} (P:Domain t a b):
    Contains (sineBox t) (Real.sin (Geometry.Basic.SignedAngle.value a b)) ∧
    Contains (cosBox t) (Real.cos (Geometry.Basic.SignedAngle.value a b)):=by
  have bound : (t.hi:ℝ)≤12100 := by exact_mod_cast P.hi_le
  have frac : (t.hi:ℝ)/65536≤1/2 := by linarith only [bound]
  have up : Real.pi*((t.hi:ℝ)/65536)≤Real.pi/2 := by
    linarith only [mul_le_mul_of_nonneg_left frac Real.pi_pos.le]
  exact phase_span (sample_encloses t.lo (P.ordered.trans P.hi_le))
    (sample_encloses t.hi P.hi_le) (by positivity) P.phaseLo P.phaseHi up

private theorem abs_cross (x y:Point):
    |cross x y|=length x*length y*Real.sin (Geometry.Basic.VectorAngle.angle x y):=by
  rcases le_total 0 (cross x y) with pos|neg
  · rw [abs_of_nonneg pos];exact Geometry.Basic.VectorAngle.cross_eq_of_nonneg pos
  · rw [abs_of_nonpos neg,Geometry.Basic.VectorAngle.cross_eq_of_nonpos neg,neg_neg]

/-- Project the physical radial triangle on the leg from an owner to the origin.
The same identities apply after reversing the two owners. -/
theorem polar (a b:Point) (nz:0<length a):
    let H:=corner a b (0,0);let x:=Geometry.Basic.VectorAngle.angle a b
    length (vsub b a)*Real.cos H=length a-length b*Real.cos x ∧
    length (vsub b a)*Real.sin H=length b*Real.sin x:=by
  let u:=vsub b a;let v:=vsub (0,0) a
  let H:=Geometry.Basic.VectorAngle.angle u v;let x:=Geometry.Basic.VectorAngle.angle a b
  have nl:length v=length a:=by dsimp [length,sqNorm,v,vsub];congr 1;ring
  have dd:dot u v=sqNorm a-dot a b:=by dsimp [u,v,dot,sqNorm,vsub];ring
  have cc:cross u v=cross a b:=by dsimp [u,v,cross,vsub];ring
  have d:=Geometry.Basic.VectorAngle.gram u v
  rw [dd,←length_sq,Geometry.Basic.VectorAngle.gram a b,nl] at d
  have c:=abs_cross u v;rw [cc,abs_cross a b,nl] at c
  change length u * Real.cos H = length a-length b*Real.cos x ∧
    length u * Real.sin H = length b*Real.sin x
  constructor
  · apply (mul_right_cancel₀ nz.ne');nlinarith only [d]
  · apply (mul_right_cancel₀ nz.ne');nlinarith only [c]

theorem direction {A B S C:Bounds} {a b:Point} (la:Contains A (length a)) (lb:Contains B (length b))
    (s:Contains S (Real.sin (Geometry.Basic.VectorAngle.angle a b))) (c:Contains C (Real.cos (Geometry.Basic.VectorAngle.angle a b)))
    (nz:0<length a) (leg:0<length (vsub b a)):
    Real.pi*((index A B S C:ℝ)/512)≤corner a b (0,0):=by
  let f:=test A B S C;let k:=bisect f 9 0 511
  have h0:0≤corner a b (0,0):=(Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1
  by_cases proved:k<512 ∧ f k=true
  · have yes:index A B S C=k:=ite_eq_left proved
    rw [yes]
    let h:=corner a b (0,0);let z:=Real.pi*((k:ℝ)/512)
    obtain ⟨si,co⟩:=ray_encloses k proved.1.le
    have xx:=subBounds_contains la (mulBounds_contains lb c)
    have yy:=mulBounds_contains lb s
    have v:=mulBounds_contains xx si
    have w:=mulBounds_contains yy co
    have fence:((mulBounds (subBounds A (mulBounds B C)) (ray k).sin).hi:ℝ)≤
      ((mulBounds (mulBounds B S) (ray k).cos).lo:ℝ):=by exact_mod_cast (of_decide_eq_true proved.2)
    have inequality:=v.2.trans (fence.trans w.1)
    obtain ⟨g,p⟩:=polar a b nz
    change (length a-length b*Real.cos (Geometry.Basic.VectorAngle.angle a b))*Real.sin z≤
      length b*Real.sin (Geometry.Basic.VectorAngle.angle a b)*Real.cos z at inequality
    rw [←g,←p] at inequality
    have positive:0≤Real.sin (h-z):=by
      apply nonneg_of_mul_nonneg_right (a:=length (vsub b a)) _ leg
      rw [Real.sin_sub];nlinarith only [inequality]
    by_contra! neg
    change h<z at neg
    change 0≤h at h0
    have short:z<Real.pi:=by
      have lt:(k:ℝ)<512:=by exact_mod_cast proved.1
      dsimp [z];nlinarith only [mul_pos Real.pi_pos (sub_pos.mpr lt)]
    have bad:=Real.sin_neg_of_neg_of_neg_pi_lt (by linarith only [neg]:h-z<0) (by linarith only [h0,short]:-Real.pi<h-z)
    exact (not_lt_of_ge positive) bad
  · simpa [index,k,f,proved] using h0

end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays
