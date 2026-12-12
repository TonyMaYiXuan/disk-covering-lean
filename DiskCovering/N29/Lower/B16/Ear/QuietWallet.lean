module

public import DiskCovering.N29.Lower.B16.Ear.QuietAngle
public import DiskCovering.N29.Lower.B16.Ear.QuietDeficit

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed advance demand fromSlot layout ordered rimRow toSlot η)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch cycleNext positiveOwners)
open Geometry.Basic (cross length vsmul vsub)
open Geometry.Rod (orient orient_cyclic)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster Geometry.Basic.VectorAngle
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}
def z (D : PhysicalDiagram d m r) (hb : (positiveOwners d).card=16) (i : Slot) (j : Fin 15) := p d (survivor D hb i j)
def left (_R : Compressed D hb i) (j : Fin 15) (c : Point) :=
  angle (vsub (z D hb i (j+1)) (z D hb i j)) (vsub c (z D hb i j))
def right (_R : Compressed D hb i) (j : Fin 15) (c : Point) :=
  angle (vsub c (z D hb i (j+1))) (vsub (z D hb i j) (z D hb i (j+1)))
def weight (Q : Finset (Fin 15)) (j : Fin 15) : ℝ:=if j∈Q then 1 else 0

theorem forward (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (j : Fin 15) : 0<cross (z D hb i j) (z D hb i (j+1)) := by
  let o:=ownerAt D hb
  have ordinary (s : Slot) : 0<cross (p d (o s)) (p d (o (s+1))) := by
    let s':=finCongr hb.symm s
    have shift {b : ℕ} (h : b=16) (i : Slot) : cycleNext (finCongr h.symm i)=finCongr h.symm (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.nextOwner i) := by
      subst b;exact (show ∀ i : Slot,cycleNext i=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.nextOwner i by decide) i
    have n : D.owner s'≠D.owner (cycleNext s') := D.listed.1.ne (by
      rw [shift hb s];exact (finCongr hb.symm).injective.ne ((show ∀ t:Slot,t≠DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.nextOwner t by decide) s))
    have raw:=DiskCovering.N29.Lower.Classification.B17Unit22.FanAdvance.actual_cross M D.arcs n
    rw [shift hb s] at raw
    change 0<cross (d (o s)) (d (o (s+1))) at raw
    have scale : cross (p d (o s)) (p d (o (s+1)))=(B18.Classification.Eighteen.Chord.q:ℝ)^2*cross (d (o s)) (d (o (s+1))) := by dsimp [p,vsmul,cross,B18.Classification.Eighteen.Chord.q,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q];ring
    rw [scale];exact mul_pos (by norm_num [B18.Classification.Eighteen.Chord.q]) raw
  by_cases first : j=0
  · have order:=ordered M coarse cap one j
    have large (s : Slot) : 1<length (p d (o s)):=by
      have rr:=(DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.radii D hb M coarse cap s).1
      norm_num [B17.Classification.SeventeenEleven.Domain.ownerRange,B18.Classification.Eighteen.Chord.q] at rr
      change 1<length (B17.K11.Classification.SeventeenEleven.scaled d (o s));linarith only [rr]
    have ap : 0<advance D hb i j := by
      have rs:=angle_pos_lt_pi_of_cross_pos (ordinary (fromSlot i j))
      have add:=angle_mem_Icc (p d (o (i+1))) (p d (o ((i+1)+1)))
      simpa only [advance,ite_eq_left first,DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.turn,B17.K11.Classification.SeventeenEleven.scaled,DiskCovering.N29.Lower.Classification.OriginalArea.p,o,B18.Classification.Eighteen.Chord.q,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q] using add_pos_of_pos_of_nonneg rs.1 add.1
    have hi (s : Slot) : Real.arcsin (1/length (p d (o s)))<Real.pi/2:=Real.arcsin_lt_pi_div_two.mpr
      ((div_lt_one (by linarith only [large s])).mpr (large s))
    have bound : advance D hb i j≤Real.arcsin (1/length (p d (o (fromSlot i j))))+
          Real.arcsin (1/length (p d (o (toSlot i j)))) := order.2.2.2.2 first
    have apπ : advance D hb i j<Real.pi:=by linarith only [bound,hi (fromSlot i j),hi (toSlot i j)]
    rw [Geometry.Basic.SignedAngle.cross_value,show Geometry.Basic.SignedAngle.value (z D hb i j) (z D hb i (j+1))=advance D hb i j from order.2.2.1]
    have leftLength : 1<length (z D hb i j) := large (fromSlot i j)
    have rightLength : 1<length (z D hb i (j+1)) := large (toSlot i j)
    exact mul_pos (mul_pos (lt_trans (by norm_num) leftLength) (lt_trans (by norm_num) rightLength))
      (Real.sin_pos_of_pos_of_lt_pi ap apπ)
  · have next:=((layout i).2.2.2 j first).1
    change 0<cross (p d (o (fromSlot i j))) (p d (o (toSlot i j)))
    rw [next];exact ordinary _

theorem balanced (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i)
    (H : Observed D Q hb P i R) (j : Fin 15) (silent : j∈quiet hb i P) :
    left R j (p d (R.w j))+right R (j-1) (p d (R.w (j-1)))=
      left R j (0,0)+right R (j-1) (0,0) := by
  let w:=p d (R.w j);let v:=z D hb i j;let u:=z D hb i (j+1);let l:=z D hb i (j-1)
  have step : j-1+1=j:=by abel
  have spoke:=common A H one j silent
  have a:=positive (R:=R) M one j;have b:=positive (R:=R) M one (j-1)
  change 0<orient l (z D hb i (j-1+1)) (p d (R.w (j-1))) at b;rw [step,spoke] at b
  have ao:=forward M coarse cap one j;have bo:=forward M coarse cap one (j-1)
  rw [step] at bo
  have w₁ : 0<cross (vsub u v) (vsub w v):=a
  have w₂ : 0<cross (vsub w v) (vsub l v):=by
    change 0<orient v w l;exact (orient_cyclic l v w) ▸ b
  have o₁ : 0≤cross (vsub u v) (vsub (0,0) v):=by
    have eq : cross (vsub u v) (vsub (0,0) v)=cross v u:=by dsimp [cross,vsub];ring
    rw [eq];exact ao.le
  have o₂ : 0≤cross (vsub (0,0) v) (vsub l v):=by
    have eq : cross (vsub (0,0) v) (vsub l v)=cross l v:=by dsimp [cross,vsub];ring
    rw [eq];exact bo.le
  have nn : 0<length (vsub (0,0) v):=(lengths_pos_of_cross_pos (show 0<cross (vsub u v) (vsub (0,0) v) by
    have eq : cross (vsub u v) (vsub (0,0) v)=cross v u:=by dsimp [cross,vsub];ring
    rw [eq];exact ao)).2
  have same:=same_sector w₁ w₂ nn o₁ o₂
  simp only [left,right,step,spoke]
  exact same

def correction (R : Compressed D hb i) (P : ShellPatch (positiveOwners d) Q D.labels.1) (j : Fin 15) :=
  weight (quiet hb i P) j*(left R j (p d (R.w j))-left R j (0,0))+
  weight (quiet hb i P) (j+1)*(right R j (p d (R.w j))-right R j (0,0))

theorem cancellation (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i)
    (H : Observed D Q hb P i R) : ∑ j,correction R P j=0 := by
  let U:=quiet hb i P
  let l:=fun j=>left R j (p d (R.w j))-left R j (0,0)
  let t:=fun j=>right R j (p d (R.w j))-right R j (0,0)
  let g:=fun j=>weight U j*t (j-1)
  have shift : ∑ j:Fin 15,g (j+1)=∑ j,g j := Equiv.sum_comp (Equiv.addRight (1:Fin 15)) g
  change (∑ j:Fin 15,(weight U j*l j+weight U (j+1)*t j))=0
  rw [Finset.sum_add_distrib]
  simp only [g,add_sub_cancel_right] at shift
  rw [shift,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  by_cases quietj : j∈U
  · have eq:=balanced A M coarse cap one H j quietj
    simp only [l,t,weight,ite_eq_left quietj,one_mul];linarith only [eq]
  · simp only [weight,ite_eq_right quietj,zero_mul,add_zero]

def Recorded (R : Compressed D hb i) (P : ShellPatch (positiveOwners d) Q D.labels.1) : Prop :=
  ∀ (T : Orientation D.labels) (e : ℝ),
    (∑ j:Fin 15,(cross (z D hb i j) (z D hb i (j+1))/2-
      (area T d (rimRow D hb i R.w j)+(η:ℝ)*innerAngle d (rimRow D hb i R.w j))+e*correction R P j))+
       2*(η:ℝ)*Real.pi=demand R T

theorem identity (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i)
    (H : Observed D Q hb P i R) (T : Orientation D.labels) (e : ℝ) :
    (∑ j:Fin 15,(cross (z D hb i j) (z D hb i (j+1))/2-
      (area T d (rimRow D hb i R.w j)+(η:ℝ)*innerAngle d (rimRow D hb i R.w j))+e*correction R P j))+
       2*(η:ℝ)*Real.pi=demand R T := by
  rw [Finset.sum_add_distrib,←Finset.mul_sum,cancellation A M coarse cap one H,mul_zero,add_zero]
  rfl
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet
namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed advance ordered rimRow side η)
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open Geometry.Basic (cross length length_sq vsub)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster Geometry.Basic.VectorAngle
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

def ChordReadings (R : Compressed D hb i) (T : Orientation D.labels) : Prop :=
  ∀ j : Fin 15,
    let a:=left R j (p d (R.w j))
    let b:=right R j (p d (R.w j))
    let ω:=innerAngle d (rimRow D hb i R.w j)
    let L:=length (vsub (z D hb i j) (z D hb i (j+1)))
    let δ:=advance D hb i j
    a+b+ω=Real.pi ∧ left R j (0,0)+right R j (0,0)+δ=Real.pi ∧
    ∀ t : ℝ,area T d (rimRow D hb i R.w j)+L^2/2*(Real.sin ((a-b)/2))^2+t*ω≤apexCap L t

theorem measured (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    ChordReadings R T := by
  intro j
  let a:=survivor D hb i j;let b:=survivor D hb i (j+1);let w:=R.w j
  let f:=rimRow D hb i R.w j;let x:=p d a;let y:=p d b;let c:=p d w
  let α:=left R j c;let β:=right R j c;let ω:=innerAngle d f;let δ:=advance D hb i j
  let L:=length (vsub x y)
  have f₀ : ({a,b,w}:Finset (Fin n))=f:=labels j
  have f_in : ({a,b,w}:Finset (Fin n))∈D.labels.1:=f₀.symm ▸ R.face j
  have ab : a≠b:=names.ne ((by decide : ∀ k:Fin 15,k≠k+1) j)
  have aw : a≠w:=fun e=>R.outside j (show w∈positiveOwners d by rw [←e]; exact own j)
  have bw : b≠w:=fun e=>R.outside j (show w∈positiveOwners d by rw [←e]; exact own (j+1))
  have mem : f\positiveOwners d={w}:=by
    rw [←f₀];ext k;simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl|rfl|rfl,h⟩
      · exact (h (own j)).elim
      · exact (h (own (j+1))).elim
      · rfl
    · rintro rfl;exact ⟨Or.inr (Or.inr rfl),R.outside j⟩
  have atApex : DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner c x y=ω := by
    change _=innerAngle d f
    rw [innerAngle,mem,Finset.sum_singleton,←f₀]
    exact angle_original M f_in (by simp) (by simp) (by simp) aw.symm bw.symm ab
  have chart : DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.Chart x y c:=DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.actual M D.incidences.recurs cap f_in
    (i:=a) (j:=b) (k:=w) (by simp) (by simp) (by simp) ab aw bw
  obtain ⟨sum,R₀,lo,hi,_,_,sq,area⟩:=chart
  change α+β+DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner c x y=Real.pi at sum
  change sqDist x y=4*R₀^2*(Real.sin (DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner c x y))^2 at sq
  change Geometry.Wheel.WheelTriangleGeometry.triangleArea x y c=R₀^2*(Real.sin (2*α)+Real.sin (2*β)+Real.sin (2*DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner c x y))/2 at area
  rw [atApex] at sum sq area
  have ar : DiskCovering.N29.Lower.Classification.OriginalArea.area T d f=Geometry.Wheel.WheelTriangleGeometry.triangleArea x y c:=by
    rw [←f₀];exact area_three T pos f_in
  obtain ⟨_,dp,_,_,range,_,_,_,_⟩:=side M coarse cap one R T pos j
  change 0<L at dp
  change ω∈Set.Ioo 0 Real.pi at range
  have ds : L^2=sqDist x y:=length_sq _
  have length : L=2*R₀*Real.sin ω:=(sq_eq_sq₀ dp.le (mul_nonneg (by linarith only [lo])
    (Real.sin_pos_of_pos_of_lt_pi range.1 range.2).le)).mp (by nlinarith only [sq,ds])
  have law : DiskCovering.N29.Lower.Classification.OriginalArea.area T d f=2*R₀^2*Real.sin α*Real.sin β*Real.sin ω:=by
    rw [ar,area,DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.sine_identity sum];ring
  have n : 0<orient (0,0) x y := by
    have eq : orient (0,0) x y=cross x y:=by dsimp [orient,cross,vsub];ring
    rw [eq];exact forward M coarse cap one j
  have angles:=Geometry.Basic.TriangleChordAngles.triangle_angle_sum n.ne'
  have simp0 (t : Point) : vsub t (0,0)=t:=by apply Prod.ext <;> simp [vsub]
  simp only [simp0] at angles
  have advance' : Geometry.Basic.VectorAngle.angle x y=δ:=(ordered M coarse cap one j).2.1
  rw [advance'] at angles
  change α+β+ω=Real.pi ∧ left R j (0,0)+right R j (0,0)+δ=Real.pi ∧ _
  refine ⟨sum,?_,?_⟩
  · change angle (vsub y x) (vsub (0,0) x)+angle (vsub (0,0) y) (vsub x y)+δ=Real.pi
    linarith only [angles]
  · intro t;exact skew_cap sum law length dp lo hi range t

/-- Exact rearrangement of both endpoint roles, including the origin skew. -/
theorem local_price {a b χ ψ ω δ h η p e₀ e₁ A flux : ℝ}
    (abω : a+b+ω=Real.pi) (χψδ : χ+ψ+δ=Real.pi) :
    let t:=η-h*(e₀+e₁)/2
    flux-(A+η*ω)-h*(e₀*(a-χ)+e₁*(b-ψ))-(p-η)*δ=
    flux-(A+t*ω)-(p-t)*δ-h*(e₀-e₁)*((a-b)/2)+h*(e₀-e₁)*((χ-ψ)/2) := by
  dsimp only
  linear_combination (norm := ring_nf) (-h*(e₀+e₁)/2)*abω+(h*(e₀+e₁)/2)*χψδ
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet
