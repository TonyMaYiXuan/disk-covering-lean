module

public import DiskCovering.N29.Lower.B17.Fan.SharpProbe
meta import DiskCovering.N29.Lower.B17.Fan.SharpProbe

@[expose] public section

section
section
section
/-! Radius-dependent handovers and the coupled normal test for the original
SOO. All three inequalities concern the actual shared squared chord. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine
open Geometry.Basic (cross dot length)
open Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary
open DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanArcs Exact.Interval

def arc (i : Fin 128) : ℚ := (cuts[i.val]?.getD 0:ℚ)/65536

theorem arcs_checked : cuts.size=128 ∧ ∀ i : Fin 128,valid (window i) (arc i)=true := by native_decide

theorem bounded_turn {w : List Int} {p : Nat→Point} (D : Ring w p) {j : Nat} (jm : j∈1::ordinary)
    (i h : Fin 128) (left : Contains (window i) (length (p (chord j).1)))
    (right : Contains (window h) (length (p (chord j).2))) :
    angle p j≤Real.pi*((arc i:ℝ)+(arc h:ℝ))+(if j=1 then (56/125:ℝ) else 0) := by
  have lhs := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanArcs.sound (arcs_checked.2 i) left
  have rhs := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanArcs.sound (arcs_checked.2 h) right
  rcases List.mem_cons.mp jm with rfl | ord
  · have hop := (le_abs_self _).trans (jump_handover D)
    change foot (length (p 0))≤_ at lhs
    change foot (length (p 2))≤_ at rhs
    change angle p 1≤Real.pi*((arc i:ℝ)+(arc h:ℝ))+(56/125:ℝ)
    linarith only [hop,lhs,rhs,DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse.cap_arc]
  · have ids : ∀ k∈ordinary,k≠1 ∧ k<17 ∧ chord k=(k,(k+1)%17) := by native_decide
    obtain ⟨ne,lt,eq⟩ := ids j ord
    have h := (le_abs_self _).trans (handover D ⟨j,lt⟩)
    rw [eq] at lhs rhs
    dsimp only [angle];rw [eq];simp only [ite_eq_right ne,add_zero]
    linarith only [h,lhs,rhs]

theorem frame_test {a b : Point} (F : Frame a b) {z D S C W : ℝ}
    (zd : z=sqDist a b) (dn : 0≤D) (dz : D≤z) (xb : cross a b≤S)
    (di : dot a b≤C) (eq : W=(q:ℝ)^2-1-C) (pos : 0<W) :
    W^2*D≤(4-D)*S^2 := by
  obtain ⟨s,c,N,sp,su,cl,cc,np,_,dist,area,low,_⟩ := F.data
  have zz : z=4*s^2 := zd.trans dist.symm
  have z0 := dn.trans dz
  have h : W≤2*c*N := by linarith only [di,eq,low]
  have eig := (sq_le_sq₀ pos.le (pos.le.trans h)).mpr h
  have cz : z≤4 := by nlinarith only [zz,(sq_le_sq₀ sp.le (by norm_num : (0:ℝ)≤1)).mpr su]
  have aa : 0≤cross a b := by rw [area];positivity
  have top := (sq_le_sq₀ aa (aa.trans xb)).mpr xb
  have same : (2*c*N)^2*z=(4-z)*(cross a b)^2 := by rw [zz,area];nlinarith only [congrArg (fun t : ℝ => 16*s^2*N^2*t) cc]
  calc
    W^2*D≤W^2*z := mul_le_mul_of_nonneg_left dz (sq_nonneg _)
    _≤(2*c*N)^2*z := mul_le_mul_of_nonneg_right eig z0
    _=(4-z)*(cross a b)^2 := same
    _≤(4-D)*S^2 := mul_le_mul (sub_le_sub_left dz 4) top (sq_nonneg _) (sub_nonneg.mpr (dz.trans cz))

theorem diameter {R b z : ℝ} (rr : R∈Set.Icc (0:ℝ) 1) (eq : z=4*R^2*(Real.sin b)^2) : z≤4 := by
  have si := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).mpr (_root_.abs_le.mpr ⟨Real.neg_one_le_sin b,Real.sin_le_one b⟩)
  rw [sq_abs] at si
  have rs := (sq_le_sq₀ rr.1 (by norm_num : (0:ℝ)≤1)).mpr rr.2
  have prod := mul_le_mul rs si (sq_nonneg _) (by norm_num : (0:ℝ)≤1^2)
  nlinarith only [eq,prod]

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine
end

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanArcs Exact.Interval DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter
open Exact.Interval.ScalarTrigInterval

def limit (jump : Bool) (i h : Fin 128) : Nat :=
  let k := cuts[i.val]?.getD 0+cuts[h.val]?.getD 0
  if jump then min (k+9346) 12100 else k

def border (m k : Nat) : ℚ := ((min (64*k) m:Nat):ℚ)/65536

def phase (m k : Nat) : Bounds := ⟨border m k,border m (k+1)⟩

def active (m : Nat) := (m+63)/64

theorem limit_range : ∀ j : Bool,∀ i h : Fin 128,0<limit j i h ∧ limit j i h≤12100 := by native_decide

theorem angular_cell {w : List Int} {p : Nat→Point} (R : Ring w p) {j : Nat} (jm : j∈1::ordinary)
    (i h : Fin 128) (left : Contains (window i) (length (p (chord j).1)))
    (right : Contains (window h) (length (p (chord j).2))) (zero : 0≤angle p j) :
    ∃ k∈List.range (active (limit (decide (j=1)) i h)),
      let P := phase (limit (decide (j=1)) i h) k
      Real.pi*(P.lo:ℝ)≤angle p j ∧ angle p j≤Real.pi*(P.hi:ℝ) := by
  let m := limit (decide (j=1)) i h
  have mr : 0<m ∧ m≤12100 := limit_range _ i h
  let g (k : Nat) := Real.pi*(border m k:ℝ)
  have ear : (56/125:ℝ)≤Real.pi*(9346/65536) := by
    have v := mul_le_mul_of_nonneg_right pi_contains.1 (by norm_num : (0:ℝ)≤9346/65536)
    norm_num [piBounds] at v ⊢;linarith only [v]
  have cap : (29/50:ℝ)≤Real.pi*(12100/65536) := by
    have v := mul_le_mul_of_nonneg_right pi_contains.1 (by norm_num : (0:ℝ)≤12100/65536)
    norm_num [piBounds] at v ⊢;linarith only [v]
  have turn := bounded_turn R jm i h left right
  have upper : angle p j≤Real.pi*((m:ℝ)/65536) := by
    by_cases J : j=1
    · subst j
      have absolute : angle p 1≤29/50 := by simpa [delta] using actual_turn R jm zero
      let w := cuts[i.val]?.getD 0+cuts[h.val]?.getD 0+9346
      have either : m=min w 12100 := by simp [m,limit,w]
      by_cases low : w≤12100
      · rw [either,min_eq_left low];dsimp [w];push_cast
        simp only [arc] at turn
        push_cast at turn;linarith only [turn,ear]
      · rw [either,min_eq_right (le_of_not_ge low)];exact absolute.trans cap
    · dsimp only [m,limit]
      rw [show decide (j=1)=false from decide_eq_false_iff_not.mpr J]
      simp only [Bool.false_eq_true,ite_false]
      push_cast
      simpa only [arc,ite_eq_right J,add_zero,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,add_div] using turn
  have last : (active m-1)+1=active m ∧ min (64*(active m)) m=m := by
    dsimp [active];omega
  have high : angle p j≤g ((active m-1)+1) := by
    dsimp only [g,border]
    rw [last.1,last.2,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    exact upper
  obtain ⟨k,lo,hi⟩ := bin g (angle p j) (by simpa [g,border] using zero) high
  exact ⟨k.val,List.mem_range.mpr (by simpa [last.1] using k.isLt),lo,hi⟩

theorem subbin (a : Fin 32) {u : ℝ} (inc : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band u a) :
    ∃ i : Fin 128,i.val/4=a.val ∧ Contains (window i) u := by
  let g (k : Nat) := (ownerGrid 128 (4*a.val+k):ℝ)
  have ends : ∀ j : Fin 32,ownerGrid 128 (4*j.val)=ownerGrid 32 j.val ∧
      ownerGrid 128 (4*j.val+4)=ownerGrid 32 (j.val+1) := by native_decide
  obtain ⟨k,lo,hi⟩ := bin g u (n:=3) (by simpa [g,(ends a).1] using inc.1)
      (by simpa [g,(ends a).2] using inc.2)
  have hk : k.val<4 := k.isLt
  let i : Fin 128 := ⟨4*a.val+k.val,by omega⟩
  refine ⟨i,?_,?_⟩
  · change (4*a.val+k.val)/4=a.val
    omega
  · change (ownerGrid 128 (4*a.val+k.val):ℝ)≤u ∧
      u≤(ownerGrid 128 (4*a.val+k.val+1):ℝ)
    exact ⟨lo,by simpa only [g,Nat.add_assoc] using hi⟩

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine
end

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine
open Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot
open Exact.Interval DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanPort DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanArcs DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary Exact.Interval.ScalarTrigInterval DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct

/-- The phase samples are shared by all fine radius pairs. -/
def trigBank := (List.range 12101).toArray.map fun (k : Nat) => atPoint ((k:ℚ)/65536)
def pointAt (k : Nat) := (trigBank[k]?).getD (atPoint 0)

theorem pointAt_eq {k : Nat} (hk : k≤12100) : pointAt k=atPoint ((k:ℚ)/65536) := by
  simp [pointAt,trigBank,show k<12101 by omega]

structure Leaf where
  A : Bounds
  B : Bounds
  lo : Nat
  hi : Nat

def sample (i j : Fin 128) (m k : Nat) : Leaf := ⟨window i,window j,min (64*k) m,min (64*(k+1)) m⟩
def loUV (t : Leaf) := t.A.lo*t.B.lo
def hiUV (t : Leaf) := t.A.hi*t.B.hi
def gramHi (t : Leaf) := hiUV t*(pointAt t.lo).cos.hi
def areaHi (t : Leaf) := hiUV t*(pointAt t.hi).sin.hi
def dLow (t : Leaf) := max 0 ((sep (subBounds t.A t.B))^2+2*loUV t*(1-(pointAt t.lo).cos.hi))
def dHigh (t : Leaf) := (absUpper (subBounds t.A t.B))^2+2*hiUV t*(1-(pointAt t.hi).cos.lo)
def slack (t : Leaf) := q^2-1-gramHi t
def normalBad (t : Leaf) := decide (0<slack t ∧ (4-dLow t)*(areaHi t)^2<(slack t)^2*dLow t)

def fareAt (t : Leaf) (k : Nat) : Int :=
  ⌊(unit:ℚ)*loUV t*(pointAt k).sin.lo/2⌋-⌈(unit:ℚ)*(price-eta)*piBounds.hi*((k:ℚ)/65536)⌉

def capRange (lo hi : Nat) : Nat :=
  ((List.range' lo (hi+1-lo)).map DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.top).foldr max 0

theorem range_covers {lo hi k : Nat} (a : lo≤k) (b : k≤hi) : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.top k≤capRange lo hi := by
  have covered (vs : List Nat) (x : Nat) (h : x∈vs) : x≤vs.foldr max 0 := by
    induction vs with
    | nil => simp at h
    | cons z zs ih =>
      rcases List.mem_cons.mp h with rfl|h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)
  apply covered
  apply List.mem_map.mpr
  refine ⟨k,?_,rfl⟩
  rw [List.mem_range'_1];omega

def tariff (t : Leaf) : Int :=
  min (fareAt t t.lo) (fareAt t t.hi)-(capRange (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.sqSlot (dLow t)) (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanChord.sqSlot (dHigh t)):Int)

theorem sine_floor {A B x u w : ℝ} (a0 : 0≤A) (b1 : B≤Real.pi) (ax : A≤x) (xb : x≤B) (up : 0≤u) :
    min (u*Real.sin A-w*A) (u*Real.sin B-w*B)≤u*Real.sin x-w*x := by
  by_cases eq : A=B
  · have same := le_antisymm xb (eq ▸ ax)
    simp [eq,same]
  have ab := lt_of_le_of_ne (ax.trans xb) eq
  let c := (x-A)/(B-A)
  have non : 0≤c := div_nonneg (sub_nonneg.mpr ax) (sub_nonneg.mpr ab.le)
  have top : c≤1 := (div_le_one (sub_pos.mpr ab)).mpr (sub_le_sub_right xb A)
  have weight : (1-c)*A+c*B=x := by dsimp [c];field_simp [sub_ne_zero.mpr ab.ne'];ring
  have s := Geometry.Wheel.FiniteWheelArea.sin_concaveOn.2 (x:=A) (y:=B) ⟨a0,(ax.trans xb).trans b1⟩ ⟨a0.trans (ax.trans xb),b1⟩
              (sub_nonneg.mpr top) non (sub_add_cancel 1 c)
  simp only [smul_eq_mul,weight] at s
  let M := min (u*Real.sin A-w*A) (u*Real.sin B-w*B)
  have h₀ := mul_le_mul_of_nonneg_left (show M≤u*Real.sin A-w*A from min_le_left _ _) (sub_nonneg.mpr top)
  have h₁ := mul_le_mul_of_nonneg_left (show M≤u*Real.sin B-w*B from min_le_right _ _) non
  nlinarith only [h₀,h₁,mul_le_mul_of_nonneg_left s up,congrArg (fun z : ℝ => w*z) weight]

theorem fareAt_le (t : Leaf) {k : Nat} (hk : k≤12100) (p : (0:ℝ)≤loUV t) :
    (fareAt t k:ℝ)≤(unit:ℝ)*((loUV t:ℝ)*Real.sin (Real.pi*((k:ℝ)/65536))/2-
       ((price:ℝ)-(eta:ℝ))*(Real.pi*((k:ℝ)/65536))) := by
  have r' : (k:ℚ)/65536≤1/2 := by
    have b : (k:ℚ)≤12100 := by exact_mod_cast hk
    linarith only [b]
  have sc := (sample_sound (t:=(k:ℚ)/65536) ⟨by positivity,r'⟩).1.1
  have low : (⌊(unit:ℚ)*loUV t*(pointAt k).sin.lo/2⌋:ℝ)≤((unit:ℝ)*(loUV t:ℝ)*((pointAt k).sin.lo:ℝ)/2) := by exact_mod_cast (Int.floor_le _)
  have cap : (unit:ℝ)*((price:ℝ)-(eta:ℝ))*(piBounds.hi:ℝ)*((k:ℝ)/65536)≤(⌈(unit:ℚ)*(price-eta)*piBounds.hi*((k:ℚ)/65536)⌉:ℝ) := by
    have cast := (Rat.cast_le (K:=ℝ)).2 (Int.le_ceil ((unit:ℚ)*(price-eta)*piBounds.hi*((k:ℚ)/65536)))
    simpa only [Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_intCast] using cast
  rw [pointAt_eq hk] at low
  push_cast at sc
  have U := mul_le_mul_of_nonneg_left sc (show 0≤(unit:ℝ)*(loUV t:ℝ) by exact mul_nonneg (by norm_num [unit]) p)
  have Q := mul_le_mul_of_nonneg_right pi_contains.2 (show 0≤(unit:ℝ)*((price:ℝ)-(eta:ℝ))*((k:ℝ)/65536) by norm_num [unit,price,eta];positivity)
  rw [fareAt,Int.cast_sub,pointAt_eq hk]
  nlinarith only [low,cap,U,Q]

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine
end

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine
open Geometry.Basic (cross dot length length_nonneg)
open Exact.Interval DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanPort DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanArcs DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary Exact.Interval.ScalarTrigInterval DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct

structure Domain (t : Leaf) (a b : Point) : Prop where
  ordered : t.lo≤t.hi
  hi_le : t.hi≤12100
  positiveA : 0≤t.A.lo
  positiveB : 0≤t.B.lo
  left : Contains t.A (length a)
  right : Contains t.B (length b)
  phaseLo : Real.pi*((t.lo:ℝ)/65536)≤Geometry.Basic.SignedAngle.value a b
  phaseHi : Geometry.Basic.SignedAngle.value a b≤Real.pi*((t.hi:ℝ)/65536)

structure BoundFacts (t : Leaf) (a b : Point) : Prop where
  distLo : (dLow t:ℝ)≤sqDist a b
  distHi : sqDist a b≤(dHigh t:ℝ)
  gram : dot a b≤(gramHi t:ℝ)
  wedge : cross a b≤(areaHi t:ℝ)
  cost : (min (fareAt t t.lo) (fareAt t t.hi):ℝ)≤
    (unit:ℝ)*(length a*length b*Real.sin (Geometry.Basic.SignedAngle.value a b)/2-((price:ℝ)-(eta:ℝ))*Geometry.Basic.SignedAngle.value a b)

theorem boxes {t : Leaf} {a b : Point} (P : Domain t a b) : BoundFacts t a b := by
  let x := Geometry.Basic.SignedAngle.value a b
  let A := Real.pi*((t.lo:ℝ)/65536)
  let B := Real.pi*((t.hi:ℝ)/65536)
  have ltop := P.ordered.trans P.hi_le
  have range (k : Nat) (hk : k≤12100) : 0≤(k:ℚ)/65536 ∧ (k:ℚ)/65536≤1/2 := by
    have b : (k:ℚ)≤12100 := by exact_mod_cast hk
    exact ⟨by positivity,by linarith only [b]⟩
  have sl := sample_sound (range _ ltop)
  have sh := sample_sound (range _ P.hi_le)
  rw [←pointAt_eq ltop] at sl;rw [←pointAt_eq P.hi_le] at sh
  push_cast at sl sh
  have al : 0≤A := by dsimp [A];positivity
  have top : (t.hi:ℝ)/65536≤1/2 := by
    simpa only [Rat.cast_natCast,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).2 (range _ P.hi_le).2
  have bh : B≤Real.pi/2 := by
    dsimp only [B]
    linarith only [mul_le_mul_of_nonneg_left top Real.pi_pos.le]
  have ax : A≤x := P.phaseLo
  have xb : x≤B := P.phaseHi
  have x0 := al.trans ax
  have bpi : B≤Real.pi := by linarith only [bh,Real.pi_pos]
  have xpi := xb.trans bpi
  have atop := xb.trans bh
  have xneg : -(Real.pi/2)≤x := by linarith only [x0,Real.pi_pos]
  have coL := (Real.cos_le_cos_of_nonneg_of_le_pi al xpi ax).trans sl.2.2
  have coH := sh.2.1.trans (Real.cos_le_cos_of_nonneg_of_le_pi x0 bpi xb)
  have sinH := (Real.sin_le_sin_of_le_of_le_pi_div_two xneg bh xb).trans sh.1.2
  have sn := Real.sin_nonneg_of_nonneg_of_le_pi x0 xpi
  have co := Real.cos_nonneg_of_mem_Icc (show x∈Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨xneg,atop⟩)
  have L : (loUV t:ℝ)≤length a*length b := by
    dsimp [loUV];push_cast;exact mul_le_mul P.left.1 P.right.1 (by exact_mod_cast P.positiveB) (length_nonneg _)
  have H : length a*length b≤(hiUV t:ℝ) := by
    dsimp [hiUV];push_cast;exact mul_le_mul P.left.2 P.right.2 (length_nonneg _) ((length_nonneg _).trans P.left.2)
  have ln : (0:ℝ)≤loUV t := by dsimp [loUV];push_cast;exact mul_nonneg (by exact_mod_cast P.positiveA) (by exact_mod_cast P.positiveB)
  have hn := (mul_nonneg (length_nonneg a) (length_nonneg b)).trans H
  have diff := subBounds_contains P.left P.right
  have dl := sep_bound diff
  have dr := absUpper_sound diff
  have du := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans dr)).mpr dr
  rw [sq_abs] at du
  have cs : ((pointAt t.lo).cos.hi:ℝ)≤1 := by
    rw [pointAt_eq ltop];change ((min 1 _ : ℚ):ℝ)≤1;exact_mod_cast min_le_left (1:ℚ) _
  have mL := mul_le_mul L (sub_le_sub_left coL 1) (sub_nonneg.mpr cs) (mul_nonneg (length_nonneg _) (length_nonneg _))
  have mH := mul_le_mul H (sub_le_sub_left coH 1) (sub_nonneg.mpr (Real.cos_le_one x)) hn
  have gram := mul_le_mul H coL co hn
  have wedge := mul_le_mul H sinH sn hn
  have d := cosine_distance a b
  change sqDist a b=(length a-length b)^2+2*length a*length b*(1-Real.cos x) at d
  refine ⟨?_,?_,?_,?_,?_⟩
  · dsimp only [dLow];push_cast;apply max_le (show 0≤sqDist a b by dsimp [sqDist];positivity);nlinarith only [dl,d,mL]
  · dsimp only [dHigh];push_cast;nlinarith only [du,d,mH]
  · rw [Geometry.Basic.SignedAngle.gram_value];simpa [gramHi,x] using gram
  · rw [signed_sine];simpa [areaHi,x] using wedge
  · have a := fareAt_le t ltop ln
    have b := fareAt_le t P.hi_le ln
    have pos : 0≤(unit:ℝ) := by norm_num [unit]
    have fl := sine_floor al bpi ax xb
      (show 0≤(loUV t:ℝ)/2 by positivity) (w:=(price:ℝ)-(eta:ℝ))
    have bulk := mul_le_mul_of_nonneg_right L sn
    apply (min_le_min a b).trans
    have scale (x y : ℝ) : min ((unit:ℝ)*x) ((unit:ℝ)*y)=(unit:ℝ)*min x y := by
      rcases le_total x y with xy | yx
      · rw [min_eq_left xy,min_eq_left (mul_le_mul_of_nonneg_left xy pos)]
      · rw [min_eq_right yx,min_eq_right (mul_le_mul_of_nonneg_left yx pos)]
    rw [scale]
    apply mul_le_mul_of_nonneg_left _ pos
    have eqA : (loUV t:ℝ)/2*Real.sin A=(loUV t:ℝ)*Real.sin A/2 := by ring
    have eqB : (loUV t:ℝ)/2*Real.sin B=(loUV t:ℝ)*Real.sin B/2 := by ring
    rw [eqA,eqB] at fl
    nlinarith only [bulk,fl]

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine
