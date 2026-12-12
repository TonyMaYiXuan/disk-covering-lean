module

public import DiskCovering.N30.Lower.B18.Lenses.Pair.Geometry
public import DiskCovering.Exact.Root.IntegerDifferenceClosure
meta import DiskCovering.N30.Lower.B18.K8.Path
meta import DiskCovering.N30.Lower.B18.Lenses.Pair.Geometry

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length vsub)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open Four.B18Actual.FourCircle DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.OwnerWindows Exact.Root.IntegerDifferenceClosure
open scoped BigOperators

def use (a b j : Fin 18) : ℚ := if (j-a).val<(b-a).val then 1 else 0
def seam (a b : Fin 18) : Int := if b<a then 1 else 0
def scale : Int := 1000000
def gapTicks : Int := 69967
def ticks : LengthBand → Int | .four=>143634 | .six=>226961 | .eight=>337280

private theorem identities : ∀a b : Fin 18,
    ((∑j,use a b j*wrap j (j+1))=(seam a b:ℚ)) ∧
    (∑j,use a b j)=((b-a).val:ℚ) ∧
    ∀j,use a b (j-1)-use a b j=delta j b-delta j a := by native_decide

noncomputable section

theorem arc (x : Fin 18→ℝ) (a b : Fin 18) :
    (∑j,(use a b j:ℝ)*gaps x j)=x b-x a+seam a b := by
  have coef (j : Fin 18) : (use a b (j-1):ℝ)-(use a b j:ℝ)=(delta j b:ℝ)-(delta j a:ℝ):=by
    exact_mod_cast (identities a b).2.2 j
  have shift : (∑ j : Fin 18,(use a b j:ℝ)*x (j+1))=∑j : Fin 18,(use a b (j-1):ℝ)*x j:=by
    simpa using Equiv.sum_comp (Equiv.addRight (1:Fin 18)) (fun j=>(use a b (j-1):ℝ)*x j)
  have w : (∑j,(use a b j:ℝ)*(wrap j (j+1):ℝ))=(seam a b:ℝ):=by exact_mod_cast (identities a b).1
  simp only [gaps,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,shift,w]
  congr 1
  rw [←Finset.sum_sub_distrib]
  simp_rw [←sub_mul,coef,sub_mul]
  rw [Finset.sum_sub_distrib]
  simp [delta,apply_ite ((↑):ℚ→ℝ)]

theorem bounds (x : Fin 18→ℝ) (pos : ∀i,0≤gaps x i)
    (cap : ∀i,gaps x i≤(maxTurn:ℝ)) (a b : Fin 18) :
    0≤x b-x a+seam a b ∧ x b-x a+seam a b≤(b-a).val*(69967/1000000:ℝ) := by
  have h (j : Fin 18) : 0≤(use a b j:ℝ):=by unfold use;split <;> norm_num
  have exactsum : (∑j,(use a b j:ℝ))=((b-a).val:ℝ):=by exact_mod_cast (identities a b).2.1
  rw [←arc]
  refine ⟨Finset.sum_nonneg (fun j _=>mul_nonneg (h j) (pos j)),?_⟩
  calc
    _≤∑j,(use a b j:ℝ)*(69967/1000000:ℝ):=Finset.sum_le_sum (fun j _=>
      mul_le_mul_of_nonneg_left ((cap j).trans (by norm_num [maxTurn])) (h j))
    _=_:=by rw [←Finset.sum_mul,exactsum]

end

def coarse (a b : Fin 18) : Int := (b-a).val*gapTicks
def enabled (fs : List (List Nat)) (a b : Fin 18) (k : LengthBand) :=
  decide (coarse a b+ticks k<scale ∧ b.val∈K8.B18Actual.EightPath.reaches fs a.val k.steps)

def limit (fs : List (List Nat)) (a b : Fin 18) (k : LengthBand) :=
  if enabled fs a b k then ticks k else coarse a b

def raw (fs : List (List Nat)) (a b : Fin 18) : Int :=
  min (min (coarse a b) (min (limit fs a b .four) (min (limit fs a b .six) (limit fs a b .eight)))-seam a b*scale)
      (seam b a*scale)

abbrev Adjacency := Array (Finset Nat)
def neighbors (fs : List (List Nat)) (i : Nat) := (Caps.B18Actual.CapRodPrice.neighbors (K9.Shell.B18Actual.NineSource.wireRows fs) i).toFinset
def prepare (fs : List (List Nat)) : Adjacency := Array.ofFn (fun i : Fin 88=>neighbors fs i.val)
def cached (fs : List (List Nat)) (G : Adjacency) (i : Nat) :=
  if i<88 then G.getD i ∅ else neighbors fs i

theorem cached_eq (fs : List (List Nat)) (i : Nat) : cached fs (prepare fs) i=neighbors fs i := by
  by_cases hi : i<88
  · simp [cached,prepare,Array.getD_eq_getD_getElem?,hi]
  · simp [cached,hi]

def grow (fs : List (List Nat)) (G : Adjacency) (prior : Finset Nat) :=
  prior ∪ prior.biUnion (cached fs G)

private theorem grow_true (fs : List (List Nat)) (a d : Nat) :
    grow fs (prepare fs) (K8.B18Actual.EightPath.reaches fs a d)=K8.B18Actual.EightPath.reaches fs a (d+1) := by
  simp only [grow,funext (cached_eq fs),K8.B18Actual.EightPath.reaches]; rfl

structure Levels where
  four : Finset Nat
  six : Finset Nat
  eight : Finset Nat
  deriving Inhabited

def layers (fs : List (List Nat)) (G : Adjacency) (a : Nat) : Levels :=
  let two:=fun p=>grow fs G (grow fs G p)
  let four:=two (two {a})
  let six:=two four
  ⟨four,six,two six⟩

private theorem layer_eq (fs : List (List Nat)) (a : Nat) :
    layers fs (prepare fs) a=⟨K8.B18Actual.EightPath.reaches fs a 4,K8.B18Actual.EightPath.reaches fs a 6,K8.B18Actual.EightPath.reaches fs a 8⟩ := by
  unfold layers
  change Levels.mk _ _ _=_
  have zero : ({a} : Finset Nat)=K8.B18Actual.EightPath.reaches fs a 0:=rfl
  rw [zero]
  simp only [grow_true]

def allLayers (fs : List (List Nat)) :=
  let G:=prepare fs
  Array.ofFn (fun a : Fin 18=>layers fs G a.val)

def atLayer (v : Levels) : LengthBand→Finset Nat | .four=>v.four | .six=>v.six | .eight=>v.eight

def lifted (a b : Fin 18) (v : Levels) (k : LengthBand) :=
  if coarse a b+ticks k<scale ∧ b.val∈atLayer v k then ticks k else coarse a b

def matrix (fs : List (List Nat)) :=
  let R:=allLayers fs
  matrixOfFn fun a b=>
    let v:=R.getD a.val default
    min (min (coarse a b) (min (lifted a b v .four) (min (lifted a b v .six) (lifted a b v .eight)))-seam a b*scale)
        (seam b a*scale)

theorem matrix_eq (fs : List (List Nat)) (a b : Fin 18) : matrixGet scale (matrix fs) a b=raw fs a b := by
  have get : (allLayers fs).getD a.val default=layers fs (prepare fs) a.val:=by
    simp [allLayers,Array.getD_eq_getD_getElem?,a.isLt]
  unfold matrix
  rw [matrixOfFn_get,get,layer_eq]
  have eqk (k : LengthBand) : lifted a b ⟨K8.B18Actual.EightPath.reaches fs a.val 4,K8.B18Actual.EightPath.reaches fs a.val 6,K8.B18Actual.EightPath.reaches fs a.val 8⟩ k=limit fs a b k:=by
    have hstep : atLayer ⟨K8.B18Actual.EightPath.reaches fs a.val 4,K8.B18Actual.EightPath.reaches fs a.val 6,K8.B18Actual.EightPath.reaches fs a.val 8⟩ k = K8.B18Actual.EightPath.reaches fs a.val k.steps := by
      cases k <;> rfl
    simp only [lifted,limit,enabled,hstep]
    by_cases h : coarse a b + ticks k < scale ∧ b.val ∈ K8.B18Actual.EightPath.reaches fs a.val k.steps <;> simp [h]
  simp only [raw,eqk .four,eqk .six,eqk .eight]

def closed (fs : List (List Nat)) := closeFrom 18 scale (matrix fs)

noncomputable section
variable {n : Nat} {V : RadialStrictVoronoiCover n radius} {hB : V.B=18} {fs : List (List Nat)}

structure Frame (ρ : ℝ) (fs : List (List Nat)) where
  measure : Caps.B18Actual.CapRodPrice.Measurements ρ fs
  phase : Fin 18→ℝ
  pins : ∀i,measure.point i.val=boundaryPoint (phase i)
  positive : ∀i,0≤gaps phase i
  maximum : ∀i,gaps phase i≤(maxTurn:ℝ)

theorem from_table (T : K9.Shell.B18Actual.NineSource.Table V hB fs) : Nonempty (Frame V.rho fs) := by
  obtain ⟨x,actual,nn,upper⟩:=Planar.B18Actual.OriginalAngle.ordered_max V hB T.start false
  refine ⟨⟨Caps.B18Actual.CapRodPrice.measurements T,x,?_,nn,upper⟩⟩
  intro i
  change T.point i.val=boundaryPoint (x i)
  rw [T.pin_point]
  simpa only [Planar.B18Actual.OriginalAngle.mirror,Planar.B18Actual.OriginalAngle.shift,Bool.false_eq_true,ite_false,K9.Shell.B18Actual.NineSource.Table.pinIndex] using actual i

theorem reflected_table (T : K9.Shell.B18Actual.NineSource.Table V hB (Caps.B18Actual.CapMirror.faces fs)) : Nonempty (Frame V.rho fs) := by
  obtain ⟨x,actual,nn,upper⟩:=Planar.B18Actual.OriginalAngle.ordered_max V hB (T.start+17) true
  refine ⟨⟨Caps.B18Actual.CapMirror.measurements T,x,?_,nn,upper⟩⟩
  intro i
  have v : Caps.B18Actual.CapMirror.vertex i.val=((17:Fin 18)-i).val:=by
    have checked : ∀j : Fin 18,Caps.B18Actual.CapMirror.vertex j.val=((17:Fin 18)-j).val:=by native_decide
    exact checked i
  have label : T.start+((17:Fin 18)-i)=T.start+17-i:=by abel
  change Planar.B18Actual.OriginalAngle.mirror true (T.point (Caps.B18Actual.CapMirror.vertex i.val))=boundaryPoint (x i)
  rw [v,T.pin_point]
  simp only [K9.Shell.B18Actual.NineSource.Table.pinIndex,label]
  exact actual i

theorem frame_bounds (F : Frame V.rho fs) :
    ∀a b : Fin 18,(F.phase b-F.phase a)*1000000≤(matrixGet scale (closed fs) a b:ℝ) := by
  let x:=F.phase
  have pin:=F.pins
  have positive:=F.positive
  have maximum:=F.maximum
  have allowed (a b : Fin 18) (k : LengthBand) :
      (x b-x a+seam a b)*1000000≤(limit fs a b k:ℝ):=by
    have bound:=bounds x positive maximum a b
    unfold limit
    split
    next h=>
      obtain ⟨small,seen⟩:=of_decide_eq_true (show enabled fs a b k=true from h)
      have close:=K8.B18Actual.EightPath.distance F.measure V.radius_nonneg a.val k.steps b.val seen
      change length (vsub (F.measure.point a.val) (F.measure.point b.val))≤(k.steps:ℝ)*V.rho at close
      let endTurn:=x b+(seam a b:ℝ)
      have shift : boundaryPoint endTurn=boundaryPoint (x b):=by
        dsimp [endTurn,seam];split <;> simp [boundaryPoint_period_one]
      have number : (k.cap:ℝ)=(ticks k:ℝ)/1000000:=by cases k <;> norm_num [Classification.OwnerWindows.LengthBand.cap,ticks]
      have good : (0:ℝ)≤k.cap ∧ (k.cap:ℝ)≤1/2:=by cases k <;> norm_num [Classification.OwnerWindows.LengthBand.cap]
      have size : ((b-a).val:ℝ)*69967+(ticks k:ℝ)<1000000:=by exact_mod_cast small
      have turn0 : 0≤endTurn-x a:=by dsimp [endTurn];linarith only [bound.1]
      have turnhi : endTurn-x a<1-(k.cap:ℝ):=by dsimp [endTurn];rw [number];linarith only [bound.2,size]
      have dist : length (vsub (boundaryPoint (x a)) (boundaryPoint endTurn))≤(k.steps:ℝ)*V.rho:=by
        rw [shift,←pin,←pin];exact close
      have arc' := DiskCovering.Geometry.FiniteComplex.FiniteRodArc.shortArc_of_rod_length k.steps upperRadius (k.cap:ℝ) V.rho (x a) endTurn
        good.1 good.2 (V.rho_lt.trans radius_lt_upperRadius).le turn0 (by linarith [good.1]) turnhi dist (margin k)
      dsimp [endTurn] at arc'
      rw [number] at arc'
      linarith only [arc']
    next _=>
      dsimp [coarse,gapTicks]
      push_cast
      linarith only [bound.2]
  have base (a b : Fin 18) : (x b-x a)*1000000≤(raw fs a b:ℝ):=by
    have coarseBound:= (bounds x positive maximum a b).2
    have overall : (x b-x a+seam a b)*1000000≤(coarse a b:ℝ):=by
      dsimp [coarse,gapTicks];push_cast;linarith only [coarseBound]
    have minimum:=le_min overall (le_min (allowed a b .four) (le_min (allowed a b .six) (allowed a b .eight)))
    unfold raw scale
    push_cast
    apply le_min
    · linarith only [minimum]
    · linarith only [(bounds x positive maximum b a).1]
  let angle:=fun i : Nat=>x (Fin.ofNat 18 i)*1000000
  have same (i : Fin 18) : angle i.val=x i*1000000 := by
    have eq : Fin.ofNat 18 i.val=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simp only [angle,eq]
  have closure:=closeFrom_sound (B:=18) scale (matrix fs) angle (fun a b=>by
    rw [matrix_eq,same,same];linarith only [base a b])
  intro a b
  have done:=closure a b
  rw [same,same] at done
  unfold closed
  linarith only [done]

theorem physical (T : K9.Shell.B18Actual.NineSource.Table V hB fs) : ∃x : Fin 18→ℝ,
    (∀i,T.point i.val=boundaryPoint (x i)) ∧
    ∀a b : Fin 18,(x b-x a)*1000000≤(matrixGet scale (closed fs) a b:ℝ) := by
  obtain ⟨x,actual,nn,upper⟩:=Planar.B18Actual.OriginalAngle.ordered_max V hB T.start false
  have pins (i : Fin 18) : T.point i.val=boundaryPoint (x i):=by
    rw [T.pin_point]
    simpa only [Planar.B18Actual.OriginalAngle.mirror,Planar.B18Actual.OriginalAngle.shift,Bool.false_eq_true,ite_false,K9.Shell.B18Actual.NineSource.Table.pinIndex] using actual i
  let frame : Frame V.rho fs:=⟨Caps.B18Actual.CapRodPrice.measurements T,x,pins,nn,upper⟩
  exact ⟨x,pins,frame_bounds (V:=V) frame⟩

end
end DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows
