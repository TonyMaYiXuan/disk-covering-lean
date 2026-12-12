module

public import DiskCovering.N29.Lower.B17.K10.SecondShellWinding
public import DiskCovering.N29.Lower.B17.SecondFrontierTurn

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (blend dot length sqNorm)
open Geometry.Radial (sqDist_swap)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.DeepCircle B17Unit22.SecondFrontier
open scoped Classical BigOperators
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

def evaluate (x : Face→Point) (z : Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Pair→ℤ) : ℝ :=
  ∑ e,(z e:ℝ)*(Geometry.Basic.SignedAngle.turn (x e.1) (x e.2)/2)

theorem ev_add (x : Face→Point) (a b : Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Pair→ℤ) :
    evaluate x (fun e=>a e+b e)=evaluate x a+evaluate x b := by
  simp [evaluate,add_mul,Finset.sum_add_distrib]
theorem ev_sum {ι : Type*} (I : Finset ι) (x : Face→Point) (a : ι→Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Pair→ℤ) :
    evaluate x (fun e=>∑ i∈I,a i e)=∑ i∈I,evaluate x (a i) := by
  unfold evaluate
  simp only [Int.cast_sum,Finset.sum_mul];rw [Finset.sum_comm]

theorem ev_edge (x : Face→Point) (a b : Face) (w : Point)
    (ha : 1<length (x a)) (hb : 1<length (x b))
    (wa : sqDist w (x a)≤1) (wb : sqDist w (x b)≤1) :
    evaluate x (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.edge a b)=Geometry.Basic.SignedAngle.turn (x a) (x b) := by
  have anti:=Geometry.Basic.SignedAngle.turn_antisymm_of_common_witness (r:=1) (by norm_num) hb ha
    (by simpa using wb) (by simpa using wa)
  simp [evaluate,Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.edge,sub_mul,Finset.sum_sub_distrib,ite_mul,anti]; ring

theorem fee (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) : (Q*r)^2≤1 := by
  have upper := (mul_le_mul_of_nonneg_left cap (show 0≤B17Unit22.DeepCircle.Q by norm_num)).trans (show Q*(Root.cap:ℝ)≤1 by norm_num [Root.cap])
  simpa using (sq_le_sq₀ (mul_nonneg (by norm_num) M.covering.1) (show (0:ℝ)≤1 by norm_num)).mpr upper

theorem ev_cycle (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (F : Frame D S) (f : Face)
    (bound : (Q*r)^2≤1) (outer : ∀ v∈corners C.key f,v.val<10) :
    evaluate (scaledSite C) (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.cycle C.key f)=0 := by
  let v := fun i : Fin 3=>Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.corner C.key f i
  let w := F.center (coreFace C f)
  have mem (i : Fin 3) : v i∈corners C.key f := by
    fin_cases i <;> simp [v,corners,corner,verts]
  have distant (i : Fin 3) : 1<length (scaledSite C (v i)) := by
    let t : RimIndex:=⟨(v i).val,outer _ (mem i)⟩
    have e : Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex t=v i := by apply Fin.ext;rfl
    simpa [circleSites,e] using far C t
  have near (i : Fin 3) : sqDist w (scaledSite C (v i))≤1 :=
    ((F.nearest_paid _ _ (central_label C f _ (mem i))).2).trans bound
  have field (i j : Fin 3) := ev_edge (scaledSite C) (v i) (v j) w (distant i) (distant j) (near i) (near j)
  change evaluate _ (fun e=>
    Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.edge (v 0) (v 1) e+Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.edge (v 1) (v 2) e+Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.edge (v 2) (v 0) e)=0
  rw [ev_add,ev_add,field,field,field]
  exact Geometry.Basic.SignedAngle.triangle_turn_zero_of_common_witness (r:=1) (by norm_num) (distant 0) (distant 1) (distant 2)
    (by simpa using near 0) (by simpa using near 1) (by simpa using near 2)

theorem border_sum (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (F : Frame D S) (R : Realized F C)
    (bound : (Q*r)^2≤1) :
    (∑ j : Fin R.row.walk.length,Geometry.Basic.SignedAngle.turn (circleSites C (R.row.walk.get j).a) (circleSites C (R.row.walk.get j).b))=
      ∑ j : RimIndex,Geometry.Basic.SignedAngle.turn (circleSites C j) (circleSites C (j+1)) := by
  obtain ⟨discardedOuter,chainId⟩:=of_decide_eq_true R.chain_valid
  let x:=scaledSite C
  have full (j : RimIndex) := ev_edge x (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j) (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (j+1)) (F.center (outsideFace C j))
    (far C j) (far C (j+1))
    ((F.nearest_paid _ _ (show shellPoint C j∈(outsideFace C j).val by simp [side,verts,shellPoint])).2.trans bound)
    ((F.nearest_paid _ _ (show shellPoint C (j+1)∈(outsideFace C j).val by simp [side,verts,shellPoint])).2.trans bound)
  have part (j : Fin R.row.walk.length) : let s:=R.row.walk.get j
      evaluate x (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.edge (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex s.a) (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex s.b))=Geometry.Basic.SignedAngle.turn (circleSites C s.a) (circleSites C s.b) := by
    let s:=R.row.walk.get j
    obtain ⟨t,_,_,_,_,near⟩:=R.actual s (List.get_mem ..)
    exact ev_edge _ _ _ _ (far C s.a) (far C s.b) ((near (shellPoint C s.a) (by simp)).2.trans bound)
      ((near (shellPoint C s.b) (by simp)).2.trans bound)
  have z := congrArg (evaluate x) (funext chainId)
  have fullEval : evaluate x fullBorder =
      ∑ j : RimIndex,evaluate x (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.edge (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j) (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (j+1))) := by
    unfold fullBorder
    rw [ev_sum]
  rw [fullEval] at z
  simp only [border,ev_add,ev_sum] at z
  have empty : (∑ f∈discarded R.row,evaluate x (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.cycle C.key f))=0 :=
    Finset.sum_eq_zero fun f h=>ev_cycle C F f bound (discardedOuter f h)
  rw [empty,add_zero] at z
  simp_rw [full,part] at z
  exact z.symm

theorem border_wind (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (F : Frame D S) (R : Realized F C)
    (bound : (Q*r)^2≤1) :
    |∑ j : Fin R.row.walk.length,Geometry.Basic.SignedAngle.turn (circleSites C (R.row.walk.get j).a) (circleSites C (R.row.walk.get j).b)|=1 := by
  rw [border_sum C F R bound];exact wind C

private theorem endpoint_turn {x s : Point} (len : length x=B17Unit22.SecondFrontier.boundary) (near : sqDist x s≤1) :
    |Geometry.Basic.SignedAngle.turn x s|≤(halfStep:ℝ) ∧ |Geometry.Basic.SignedAngle.turn s x|≤(halfStep:ℝ) := by
  have sq : sqDist s x≤(1:ℝ)^2 := by simpa [sqDist_swap] using near
  have rod := DiskCovering.Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (r:=1) (by norm_num) (by rw [len];norm_num [B17Unit22.SecondFrontier.boundary]) sq
  rw [len] at rod
  have phase : 0≤(2*Real.pi)*(halfStep:ℝ) ∧ (2*Real.pi)*(halfStep:ℝ)≤Real.pi/2 := by
    constructor
    · exact mul_nonneg (by positivity) (by norm_num [halfStep])
    · have cap : (halfStep:ℝ)≤1/4 := by norm_num [halfStep]
      linarith only [mul_le_mul_of_nonneg_left cap (show 0≤2*Real.pi by positivity)]
  have sn := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ trigonometry).1
  have asin := (Real.arcsin_le_iff_le_sin (show (800/2009:ℝ)∈Set.Icc (-1) 1 by norm_num)
    (show (2*Real.pi)*(halfStep:ℝ)∈Set.Icc (-(Real.pi/2)) (Real.pi/2) by
      constructor <;> linarith only [phase.1,phase.2,Real.pi_pos])).mpr (by simpa [mul_assoc] using sn)
  have v : Geometry.Basic.VectorAngle.angle x s≤(2*Real.pi)*(halfStep:ℝ) := rod.trans (by convert asin using 1; norm_num [B17Unit22.SecondFrontier.boundary])
  have last : Geometry.Basic.VectorAngle.angle x s/(2*Real.pi)≤(halfStep:ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using v)
  exact ⟨by rwa [Geometry.Basic.SignedAngle.abs_turn],by rwa [Geometry.Basic.SignedAngle.abs_turn,Geometry.Basic.VectorAngle.angle_symm]⟩

structure Winding (F : Frame D S) (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) extends Realized F C where
  point : Fin row.walk.length→Point
  onCircle : ∀ j,length (point j)=B17Unit22.SecondFrontier.boundary
  cut : ∀ j,let e:=row.walk.get j
    ∃ t∈Set.Ioc (0:ℝ) 1,point j=blend t (F.center (realizedFace C e.outer)) (F.center (coreFace C e.inner)) ∧
      sqNorm (point j)≤dot (point j) (F.center (realizedFace C e.outer)) ∧
      sqDist (point j) (circleSites C e.a)=sqDist (point j) (circleSites C e.b) ∧
      ∀ i∈[shellPoint C e.a,shellPoint C e.b],nearest d i (point j) ∧ sqDist (point j) (rho d i)≤(Q*r)^2
  sign : ℝ
  unitSign : sign=1 ∨ sign= -1
  turnSum : (∑ j,sign*Geometry.Basic.SignedAngle.turn (point j) (point (finRotate row.walk.length j)))=1
  angle : ∀ j,|Geometry.Basic.SignedAngle.turn (point j) (point (finRotate row.walk.length j))|≤(gap:ℝ)
  enough : 8≤row.walk.length
  short : row.walk.length=8 → ∀ j,(87424/1000000:ℝ)≤sign*Geometry.Basic.SignedAngle.turn (point j) (point (finRotate row.walk.length j))

theorem winding (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (F : Frame D S) (R : Realized F C)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) : Nonempty (Winding F C) := by
  let w:=R.row.walk
  let e:=fun j : Fin w.length=>w.get j
  let σ:=finRotate w.length
  have meets (j : Fin w.length):=R.actual (e j) (List.get_mem ..)
  choose t tmem data using meets
  let X:=fun j : Fin w.length=>blend (t j) (F.center (realizedFace C (e j).outer)) (F.center (coreFace C (e j).inner))
  let Y:=fun j : Fin w.length=>circleSites C (e j).a
  have rad (j):length (X j)=B17Unit22.SecondFrontier.boundary:=(data j).1
  have joined (j : Fin w.length) : (e j).b=(e (σ j)).a := R.next j
  have a (j) : sqDist (X j) (Y j)≤1:=((data j).2.2.2 (shellPoint C (e j).a) (by simp)).2.trans (fee M cap)
  have b (j) : sqDist (X j) (Y (σ j))≤1:=by
    change sqDist (X j) (circleSites C (e (σ j)).a)≤1
    rw [←joined j];exact ((data j).2.2.2 (shellPoint C (e j).b) (by simp)).2.trans (fee M cap)
  have outside (j) : (1:ℝ)<length (X j):=by rw [rad];norm_num [B17Unit22.SecondFrontier.boundary]
  have swapped:=Geometry.Basic.CyclicCarrierWinding.turn_sum_eq_of_disks σ Y X (fun _=>1) (by simp) outside (by simpa using a) (by simpa using b)
  have ystep (j):Y (σ j)=circleSites C (e j).b:=by dsimp only [Y];rw [←joined j]
  let G:=fun j : Fin w.length=>Geometry.Basic.SignedAngle.turn (X j) (X (σ j))
  have absSum : |∑ j,G j|=1:=by
    change |∑ j,Geometry.Basic.SignedAngle.turn (X j) (X (σ j))|=1
    rw [swapped];simp_rw [ystep];exact border_wind C F R (fee M cap)
  have limit (j): |G j|≤(gap:ℝ):=by
    have xx:=endpoint_turn (rad j) (b j)
    have yy:=endpoint_turn (rad (σ j)) (a (σ j))
    have old (i) := Geometry.Basic.CyclicCarrierWinding.endpoint_dot_positive (r:=1) (by norm_num) (outside i) (by simpa using a i)
    have new' (i) := Geometry.Basic.CyclicCarrierWinding.endpoint_dot_positive (r:=1) (by norm_num) (outside i) (by simpa using b i)
    change |Geometry.Basic.SignedAngle.turn (X j) (X (σ j))|≤_
    rw [←Geometry.Basic.CyclicCarrierWinding.carrier_edge_insert (σ:=σ) (p:=Y) (c:=X) old new' j]
    exact (abs_add_le ..).trans ((add_le_add xx.1 yy.2).trans (by norm_num [halfStep,gap]))
  let s:ℝ:=if 0≤∑ j,G j then 1 else -1
  have unit : s=1 ∨ s= -1:=by dsimp only [s];split <;> simp
  have sum : (∑ j,s*G j)=1:=by
    rw [←Finset.mul_sum,←absSum]
    by_cases h : 0≤∑ j,G j
    · simp [s,h,abs_of_nonneg h]
    · simp [s,h,abs_of_neg (lt_of_not_ge h)]
  have each (j) : s*G j≤(gap:ℝ):=by
    rcases unit with h|h
    · rw [h,one_mul];exact (abs_le.mp (limit j)).2
    · rw [h,neg_one_mul];linarith only [(abs_le.mp (limit j)).1]
  have lim:=Finset.sum_le_sum (s:=Finset.univ) fun j _=>each j
  rw [sum] at lim
  have price : (1:ℝ)≤w.length*(gap:ℝ):=by simpa [nsmul_eq_mul] using lim
  have enough : 8≤w.length:=by
    by_contra! bad
    have small : (w.length:ℝ)≤7:=by exact_mod_cast (show w.length≤7 by omega)
    norm_num [gap] at price;linarith only [small,price]
  refine ⟨{
    toRealized := R
    point := X
    onCircle := rad
    cut := fun j => ⟨t j,tmem j,rfl,(data j).2⟩
    sign := s
    unitSign := unit
    turnSum := sum
    angle := limit
    enough := enough
    short := ?_ }⟩
  intro h j
  have rest:=Finset.sum_le_sum (s:=Finset.univ.erase j) fun i _=>each i
  have card : (Finset.univ.erase j).card=7 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    change w.length-1=7;rw [show w.length=8 from h]
  have fee' : (∑ i∈Finset.univ.erase j,(gap:ℝ))=7*(gap:ℝ):=by simp [card,nsmul_eq_mul]
  rw [fee'] at rest
  have eq:=Finset.sum_erase_add Finset.univ (fun i=>s*G i) (Finset.mem_univ j)
  rw [sum] at eq
  change (87424/1000000:ℝ)≤s*G j
  have gapValue : (gap:ℝ)=130368/1000000 := by norm_num [gap]
  rw [gapValue] at rest
  linarith only [rest,eq]
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
