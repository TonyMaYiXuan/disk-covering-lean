module

public import DiskCovering.N30.Lower.B18.Caps.Quad.Root
public import DiskCovering.N30.Lower.Classification.B17Profile.Switch.Prices
public import DiskCovering.N30.Lower.Classification.B17Profile.Outer.Topology
public import DiskCovering.N30.Lower.Classification.OwnerTriangle
meta import DiskCovering.N30.Lower.Classification.B17Profile.Switch.Prices
meta import DiskCovering.N30.Lower.B18.Caps.Quad.Root
meta import DiskCovering.N30.Lower.Classification.B17Profile.Outer.Topology

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCollar
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length vsub)

open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.OwnerTriangle B16.StarFaceGeometry B16.TwoFiveStars
open scoped BigOperators

def tariff : Classification.B17Profile.Switch.SeventeenProfile.Tariff := ⟨41/5,1449/1000,0⟩
private theorem checked : Classification.B17Profile.Switch.SeventeenProfile.check (t:=tariff) 22 true ⟨0,2048,0,2048⟩=true := by native_decide

variable {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- The uncut owner step consumes only its single incident SOO face. -/
theorem ordinary (i : Fin D.B) (hU : D.rho<upperRadius) (f : D.Face)
    (single : f∈layer D (Q D) 1) (ha : D.boundary.owner i∈f.val)
    (hb : D.boundary.owner (D.boundary.next i)∈f.val) :
    41/5*g D i-3/20 ≤ cross (p D i) (p D (D.boundary.next i))/(2*upperRadius^2)+maximumArea-area f upperRadius := by
  have src:=Classification.B17Profile.Switch.SeventeenProfile.affine_of_check tariff (by norm_num [tariff]) (by norm_num [tariff]) checked (Classification.B17Profile.Switch.SeventeenProfile.physical D i hU).some
  have out (j : Fin D.B) : D.boundary.owner j∉Q D:=
    fun h=>DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp h (D.boundary.owner_boundary j)
  have eq:=chord_of_pair D (Finset.mem_filter.mp single).2 (boundary_labels D i).2.2 ha hb (out _) (out _) upperRadius
  have cap:=one_face D 0 (by norm_num [upperRadius,upperRadiusQ]) hU.le single
  rw [eq] at cap
  simp only [zero_mul,add_zero] at cap
  norm_num [tariff] at src
  change area f upperRadius≤chordCapacity 0 (length (vsub (p D (D.boundary.next i)) (p D i))/(2*upperRadius)) at cap
  change (41/5:ℝ)*g D i≤cross (p D i) (p D (D.boundary.next i))/(2*upperRadius^2)-
    chordCapacity 0 (length (vsub (p D (D.boundary.next i)) (p D i))/(2*upperRadius))+1449/1000 at src
  linarith only [src,cap,maximum_lower]

/-- The outer ear replaces its two true owner steps by their common chord. -/
theorem ear (i : Fin D.B) (hU : D.rho<upperRadius) (f : D.Face)
    (ha : D.boundary.owner i∈f.val) (hb : D.boundary.owner (D.boundary.next (D.boundary.next i))∈f.val) :
    41/5*(g D i+g D (D.boundary.next i))-597/500 ≤
      cross (p D i) (p D (D.boundary.next (D.boundary.next i)))/(2*upperRadius^2) := by
  obtain ⟨_,hi,rod⟩:=Classification.OwnerTriangle.chord D i hU f ha hb
  let t:=g D i+g D (D.boundary.next i)
  let v := (chordRate:ℝ)/(2*upperRadius^2)
  have diff : 0≤41/5-v:=by norm_num [v,chordRate,width,upperRadius,upperRadiusQ]
  have gap : (41/5-v)*(width:ℝ)≤597/500:=by norm_num [v,chordRate,width,upperRadius,upperRadiusQ]
  have bud:=mul_le_mul_of_nonneg_left hi diff
  have div:=div_le_div_of_nonneg_right rod (show 0≤2*upperRadius^2 by positivity)
  have norm : (chordRate:ℝ)*t/(2*upperRadius^2)=v*t:=by dsimp [v];ring
  change _≤cross _ _/(2*upperRadius^2) at div
  rw [show (chordRate:ℝ)*(g D i+g D (D.boundary.next i))/(2*upperRadius^2)=v*t from norm] at div
  change 41/5*t-597/500≤_
  change (41/5-v)*t≤_ at bud
  linarith only [bud,gap,div]

def margin (b e m n : Nat) : ℚ :=
  2*(3141592/1000000)*(41/5)-(b-m-n-2*e:Nat)*(3/20)-e*(597/500)+
    DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadRoot.offset m+DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadRoot.offset n-(48-b-m-n-e:Nat)*(12990382/10000000)

/-- The same span table settles every outer-ear count modulo the short-side rule
for the unmarked 17-owner boundary. -/
private theorem bounds : ∀ z : Fin 2, ∀ e : Fin 3, ∀ i j : Fin 8,
    let b:=17+z.val
    let m:=i.val+1
    let n:=j.val+1
    (b=18 → e.val≤1) → (b=17 → e.val=0 → 2≤m ∧ 2≤n) →
      m+n+2*e.val≤b → 0<margin b e.val m n := by native_decide

theorem incompatible {b e m n : Nat} (hb : b=17 ∨ b=18) (earLimit : e≤2)
    (single : b=18 → e≤1) (short : b=17 → e=0 → 2≤m ∧ 2≤n)
    (ma : 1≤m ∧ m≤8) (na : 1≤n ∧ n≤8) (fit : m+n+2*e≤b)
    (bill : 2*Real.pi*(41/5)-(b-m-n-2*e:Nat)*(3/20:ℝ)-e*(597/500:ℝ)+
      (DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadRoot.offset m:ℝ)+(DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadRoot.offset n:ℝ)≤(48-b-m-n-e:Nat)*maximumArea) : False := by
  let z : Fin 2:=⟨b-17,by omega⟩
  let f : Fin 3:=⟨e,by omega⟩
  let i : Fin 8:=⟨m-1,by omega⟩
  let j : Fin 8:=⟨n-1,by omega⟩
  have bz : 17+z.val=b:=by dsimp [z];omega
  have mi : i.val+1=m:=by dsimp [i];omega
  have nj : j.val+1=n:=by dsimp [j];omega
  have ok:=bounds z f i j
  dsimp only at ok
  rw [bz,mi,nj] at ok
  have cert:=ok single short fit
  dsimp only [f] at cert
  have cert' : ((0:ℚ):ℝ)<((margin b e m n:ℚ):ℝ):=Rat.cast_lt.mpr cert
  unfold margin at cert'
  push_cast at cert'
  have realCert : 0<2*(3141592/1000000:ℝ)*(41/5)-(b-m-n-2*e:Nat)*(3/20:ℝ)-e*(597/500:ℝ)+
      (DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadRoot.offset m:ℝ)+(DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadRoot.offset n:ℝ)-(48-b-m-n-e:Nat)*(12990382/10000000:ℝ):=by linarith only [cert']
  have A:=mul_le_mul_of_nonneg_left Classification.OwnerAreaBudget.maximum_upper.le (Nat.cast_nonneg (α:=ℝ) (48-b-m-n-e))
  linarith only [realCert,bill,A,Real.pi_gt_d6]

end DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCollar
