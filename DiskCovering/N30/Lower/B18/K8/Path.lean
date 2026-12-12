module

public import DiskCovering.N30.Lower.B18.Caps.Mirror
public import DiskCovering.N30.Lower.B18.Planar.OriginalAngle
meta import DiskCovering.N30.Lower.B18.Planar.OriginalAngle
meta import DiskCovering.N30.Lower.B18.Caps.RodPrice
meta import DiskCovering.N30.Lower.B18.Caps.Mirror

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K8.B18Actual.EightPath
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Circle (mirror)

open Caps.B18Actual.CapRodPrice Four.B18Actual.FourAngle Four.B18Actual.FourCircle DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def reaches (fs : List (List Nat)) (root : Nat) : Nat → Finset Nat
  | 0=>{root}
  | k+1=>
    let prior:=reaches fs root k
    prior ∪ prior.biUnion (fun v=>(neighbors (K9.Shell.B18Actual.NineSource.wireRows fs) v).toFinset)

def check (fs : List (List Nat)) :=
  (List.finRange 9).any (fun i=>decide (i.val+9∈reaches fs i.val 8))

theorem distance {ρ : ℝ} {fs : List (List Nat)} (A : Measurements ρ fs) (rr : 0≤ρ)
    (a : Nat) (d : Nat) (v : Nat) (h : v∈reaches fs a d) :
    length (vsub (A.point a) (A.point v))≤(d:ℝ)*ρ := by
  induction d generalizing v with
  | zero =>
    have eq:=Finset.mem_singleton.mp h
    subst v
    simp [length,vsub,sqNorm]
  | succ d ih =>
    rcases Finset.mem_union.mp h with old|new
    · have prev:=ih v old
      push_cast
      linarith
    · obtain ⟨j,prior,edge⟩:=Finset.mem_biUnion.mp new
      have realLeg:=edge_length A rr ((neighbor_iff fs j v).mp (List.mem_toFinset.mp edge))
      have tri:=length_vsub_triangle (A.point a) (A.point j) (A.point v)
      have prev:=ih j prior
      push_cast
      linarith

def firstPin (i : Fin 9) : Fin 18 := ⟨i.val,by omega⟩
def lastPin (i : Fin 9) : Fin 18 := ⟨i.val+9,by omega⟩
private theorem mirror_reaches (fs : List (List Nat)) (a d v : Nat) (h : v∈reaches fs a d) :
    Caps.B18Actual.CapMirror.vertex v∈reaches (Caps.B18Actual.CapMirror.faces fs) (Caps.B18Actual.CapMirror.vertex a) d := by
  induction d generalizing v with
  | zero=>
    have eq : v=a:=Finset.mem_singleton.mp h
    subst v
    exact Finset.mem_singleton_self _
  | succ d ih=>
    rcases Finset.mem_union.mp h with old|new
    · exact Finset.mem_union_left _ (ih v old)
    · obtain ⟨u,path,neighbor⟩:=Finset.mem_biUnion.mp new
      have raw:=(neighbor_iff fs u v).mp (List.mem_toFinset.mp neighbor)
      have both : link (Caps.B18Actual.CapMirror.faces fs) (Caps.B18Actual.CapMirror.vertex u) (Caps.B18Actual.CapMirror.vertex v):=by
        rcases raw with f|r
        · exact Or.inl (Caps.B18Actual.CapMirror.wire _ f)
        · exact Or.inr (Caps.B18Actual.CapMirror.wire _ r)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨Caps.B18Actual.CapMirror.vertex u,ih u path,List.mem_toFinset.mpr ((neighbor_iff _ _ _).mpr both)⟩)

def reverseHalf (i : Fin 9) : Fin 9 := ⟨8-i.val,by omega⟩

private theorem reverse_pins : ∀i : Fin 9,Caps.B18Actual.CapMirror.vertex i.val=(lastPin (reverseHalf i)).val ∧
    Caps.B18Actual.CapMirror.vertex (i.val+9)=(firstPin (reverseHalf i)).val := by native_decide

def halfArc (i : Fin 9) : Fin 153 := ⟨144+i.val,by omega⟩

private theorem named : ∀i : Fin 9,src (halfArc i).val=firstPin i ∧ dst (halfArc i).val=lastPin i ∧
    wrap (firstPin i) (lastPin i)=0 ∧ (∑j,useGap (halfArc i).val j)=9 ∧ (∑j,(1-useGap (halfArc i).val j))=9 := by native_decide

noncomputable section
variable {n : ℕ} {V : RadialStrictVoronoiCover n radius} {hB : V.B=18} {fs : List (List Nat)}

/-- For nine successive original gaps and their nine-gap complement, both sums
are at most .63 turns. A path of at most eight original rods would force the
first halfArc below .337280 turns, contradicting the complementary bound. -/
theorem pin_distance (V : RadialStrictVoronoiCover n radius) (hB : V.B=18) (base : Fin 18) (i : Fin 9) :
    8*V.rho<length (vsub (V.boundary.switch ((base+firstPin i).cast hB.symm))
      (V.boundary.switch ((base+lastPin i).cast hB.symm))) := by
  obtain ⟨x,nodes,_,bounded⟩:=Planar.B18Actual.OriginalAngle.ordered V hB base false
  have pin (j : Fin 18) : V.boundary.switch ((base+j).cast hB.symm)=boundaryPoint (x j):=by
    simpa only [Planar.B18Actual.OriginalAngle.mirror,Planar.B18Actual.OriginalAngle.shift,Bool.false_eq_true,ite_false] using nodes j
  let f:=fun j=>useGap (halfArc i).val j
  have bounds (j : Fin 18) : 0≤f j ∧ f j≤1 := by dsimp only [f,useGap];split <;> norm_num
  obtain ⟨first,last,seam,mass,other⟩:=named i
  have high:=Finset.sum_le_sum (s:=Finset.univ)
    (fun j _=>mul_le_mul_of_nonneg_left (bounded j) (by exact_mod_cast (bounds j).1 : (0:ℝ)≤(f j:ℝ)))
  have low:=Finset.sum_le_sum (s:=Finset.univ)
    (fun j _=>mul_le_mul_of_nonneg_left (bounded j) (show (0:ℝ)≤1-(f j:ℝ) by exact_mod_cast sub_nonneg.mpr (bounds j).2))
  have sumR : (∑j,(f j:ℝ))=9:=by exact_mod_cast mass
  have remR : (∑j,(1-(f j:ℝ)))=9:=by exact_mod_cast other
  rw [←Finset.sum_mul,sumR] at high
  simp_rw [sub_mul,one_mul] at low
  rw [Finset.sum_sub_distrib,total_gaps] at low
  have rest : (∑j : Fin 18,((gapCap:ℝ)-(f j:ℝ)*(gapCap:ℝ)))=9*(gapCap:ℝ) := by
    calc
      _=∑j : Fin 18,(1-(f j:ℝ))*(gapCap:ℝ):=by simp only [sub_mul,one_mul]
      _=_:=by rw [←Finset.sum_mul,remR]
  rw [rest] at low
  change angle (halfArc i).val (gaps x)≤_ at high
  change 1-angle (halfArc i).val (gaps x)≤_ at low
  have eq:=arc_gap (halfArc i) x
  rw [first,last,seam,Rat.cast_zero,add_zero] at eq
  rw [eq] at high low
  norm_num [gapCap] at high low
  by_contra! short
  rw [pin,pin] at short
  have split:=DiskCovering.Geometry.FiniteComplex.FiniteRodArc.shortArc_of_rod_length 8 upperRadius (337280/10^6) V.rho
    (x (firstPin i)) (x (lastPin i)) (by norm_num) (by norm_num)
    (V.rho_lt.trans radius_lt_upperRadius).le (by linarith) (by linarith) (by norm_num;linarith)
    short (by simpa [Classification.OwnerWindows.LengthBand.steps,Classification.OwnerWindows.LengthBand.cap] using Classification.OwnerWindows.margin .eight)
  linarith

theorem excluded (T : K9.Shell.B18Actual.NineSource.Table V hB fs) (found : check fs=true) : False := by
  obtain ⟨i,_,h⟩:=List.any_eq_true.mp found
  have d:=distance (measurements T) V.radius_nonneg i.val 8 (i.val+9) (of_decide_eq_true h)
  have pin:=pin_distance V hB T.start i
  have impossible : 8*V.rho<length (vsub (T.point i.val) (T.point (i.val+9))):=by
    change 8*V.rho<length (vsub (T.point (firstPin i).val) (T.point (lastPin i).val))
    simpa only [T.pin_point,K9.Shell.B18Actual.NineSource.Table.pinIndex] using pin
  change length (vsub (T.point i.val) (T.point (i.val+9)))≤(8:ℝ)*V.rho at d
  linarith

/-- Reflection transports every actual leg and reverses the order of the
two opposite switches. The canonical graph is searched once. -/
theorem excluded_reflected (T : K9.Shell.B18Actual.NineSource.Table V hB (Caps.B18Actual.CapMirror.faces fs))
    (found : check fs=true) : False := by
  obtain ⟨i,_,h⟩:=List.any_eq_true.mp found
  have m:=mirror_reaches fs i.val 8 (i.val+9) (of_decide_eq_true h)
  have d:=distance (measurements T) V.radius_nonneg _ 8 _ m
  change length (vsub (T.point (Caps.B18Actual.CapMirror.vertex i.val)) (T.point (Caps.B18Actual.CapMirror.vertex (i.val+9))))≤8*V.rho at d
  rw [(reverse_pins i).1,(reverse_pins i).2,length_vsub_swap] at d
  have pin:=pin_distance V hB T.start (reverseHalf i)
  have lower : 8*V.rho<length (vsub (T.point (firstPin (reverseHalf i)).val)
      (T.point (lastPin (reverseHalf i)).val)):=by
    simpa only [T.pin_point,K9.Shell.B18Actual.NineSource.Table.pinIndex] using pin
  exact (not_lt_of_ge d) lower

/-- An arbitrary eight-leg walk of the original owner/centre/joint network
cannot join two switches nine positions apart in the eighteen-owner cycle. -/
theorem original_walk (V : RadialStrictVoronoiCover n radius) (hB : V.B=18) (base : Fin 18) (i : Fin 9)
    (w : Fin 9→Classification.OwnerRealizations.Node V)
    (beginning : (w 0).point=V.boundary.switch ((base+firstPin i).cast hB.symm))
    (ending : (w (Fin.last 8)).point=V.boundary.switch ((base+lastPin i).cast hB.symm))
    (legs : ∀j : Fin 8,Classification.OwnerRealizations.Incident V (w j.castSucc) (w j.succ) ∨
      Classification.OwnerRealizations.Incident V (w j.succ) (w j.castSucc)) : False := by
  have step (j : Fin 8) : length (vsub (w j.castSucc).point (w j.succ).point)≤V.rho:=by
    have sq : sqDist (w j.castSucc).point (w j.succ).point≤V.rho^2:=by
      rcases legs j with a|b
      · exact a.bound
      · have other:=b.bound
        have swap : sqDist (w j.castSucc).point (w j.succ).point=sqDist (w j.succ).point (w j.castSucc).point:=by dsimp [sqDist];ring
        rw [swap];exact other
    change sqNorm (vsub (w j.castSucc).point (w j.succ).point)≤V.rho^2 at sq
    rw [←length_sq] at sq
    nlinarith only [sq,V.radius_nonneg,length_nonneg (vsub (w j.castSucc).point (w j.succ).point)]
  have short:=DiskCovering.Geometry.FiniteComplex.FiniteRodArc.fin_rodPath_distance (fun j=>(w j).point) V.rho step
  change length (vsub (w 0).point (w (Fin.last 8)).point)≤8*V.rho at short
  rw [beginning,ending] at short
  exact (not_lt_of_ge short) (pin_distance V hB base i)

end
end DiskCovering.N30.Lower.B18.K8.B18Actual.EightPath
