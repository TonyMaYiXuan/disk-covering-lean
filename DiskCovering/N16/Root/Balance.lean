module

public import DiskCovering.N16.Root.Interface
public import DiskCovering.N16.Root.StressSemantics
public import DiskCovering.N16.Root.ChartBounds
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

@[expose] public section

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace DiskCovering.N16.Root
open Geometry.Basic (cross dot sqNorm sqNorm_eq_zero_iff sqNorm_pos vadd vsmul vsub)
open Energy.Graph (divergence force_work_identity weightedEnergy weightedForce)
open Geometry.Circle (sqDist_scale)

open DiskCovering.N16.Root
namespace Balance

open scoped BigOperators
open Filter
open scoped Topology
noncomputable section

open DiskCovering.N16.Root Root.StressModel

theorem chart_outer_contacts (p : Point) (hp : InRootBox p.1 p.2)
    (hr : ChartRegular p) :
    sqNorm (W p.1 p.2) = p.2^2 ∧
      sqDist (W p.1 p.2) (b p.1 p.2,c p.1 p.2) = 1 ∧
      sqNorm (V p.1 p.2) = p.2^2 ∧
      sqDist (V p.1 p.2) (f p.1 p.2,g p.1 p.2) = 1 := by
  have hrad := root_box_radicands_positive p hp
  have hc2 : (c p.1 p.2)^2 = 1-(p.2-s p.1-1)^2/4 :=
    Real.sq_sqrt (le_of_lt hrad.1)
  have hf2 : (f p.1 p.2)^2 =
      1-(p.2-DiskCovering.N16.Root.h p.1-2)^2/4 := Real.sq_sqrt (le_of_lt hrad.2)
  have hBaxis : sqDist (p.2,0) (b p.1 p.2,c p.1 p.2) = 1 := by
    dsimp [sqDist,b]
    nlinarith [hc2]
  have hEaxis : sqDist (0,p.2) (f p.1 p.2,g p.1 p.2) = 1 := by
    dsimp [sqDist,g]
    nlinarith [hf2]
  have hW := reflected_outer_incidence (R := p.2) hr.b_norm
  have hV := reflected_upper_incidence (R := p.2) hr.c_norm
  have hW' : sqNorm (W p.1 p.2) = p.2^2 ∧
      sqDist (W p.1 p.2) (b p.1 p.2,c p.1 p.2) =
        sqDist (p.2,0) (b p.1 p.2,c p.1 p.2) := by
    simpa [W] using hW
  have hV' : sqNorm (V p.1 p.2) = p.2^2 ∧
      sqDist (V p.1 p.2) (f p.1 p.2,g p.1 p.2) =
        sqDist (0,p.2) (f p.1 p.2,g p.1 p.2) := by
    simpa [V] using hV
  refine ⟨hW'.1,?_,hV'.1,?_⟩
  · rw [hW'.2,hBaxis]
  · rw [hV'.2,hEaxis]

theorem chart_Q_contacts (p : Point) (hp : InRootBox p.1 p.2)
    (hr : ChartRegular p) (hF : F p.1 p.2 = 0) :
    sqDist (s p.1,1) (Q p.1 p.2) = 1 ∧
      sqDist (W p.1 p.2) (Q p.1 p.2) = 1 ∧
      sqDist (V p.1 p.2) (Q p.1 p.2) = 1 := by
  have hC := chart_outer_contacts p hp hr
  exact circumcenter_contacts hr.delta hC.1 hC.2.2.1 hF

def chartParameters (p : Point) : Root.StressModel.Parameters :=
  ![s p.1,1+DiskCovering.N16.Root.h p.1,b p.1 p.2,c p.1 p.2,
    (Q p.1 p.2).1,(Q p.1 p.2).2,f p.1 p.2,g p.1 p.2,p.2]

def chartCenter (p : Point) (i : Fin 16) : Point :=
  Root.StressModel.centers (chartParameters p) i

def tripleFirst (i : Fin 10) : Fin 16 :=
  ⟨(Lower.Candidate.Input.movingTriples i).1, by fin_cases i <;> decide⟩

def tripleSecond (i : Fin 10) : Fin 16 :=
  ⟨(Lower.Candidate.Input.movingTriples i).2.1, by fin_cases i <;> decide⟩

def tripleThird (i : Fin 10) : Fin 16 :=
  ⟨(Lower.Candidate.Input.movingTriples i).2.2, by fin_cases i <;> decide⟩

def pairFirst (i : Fin 12) : Fin 16 :=
  ⟨(Lower.Candidate.Input.movingPairs i).1, by fin_cases i <;> decide⟩

def pairSecond (i : Fin 12) : Fin 16 :=
  ⟨(Lower.Candidate.Input.movingPairs i).2, by fin_cases i <;> decide⟩

def chartTripleWitness (p : Point) : Fin 10 → Point :=
  let s := DiskCovering.N16.Root.s p.1
  let h := DiskCovering.N16.Root.h p.1
  ![(0,h),(0,-h),(s,1),(-s,1),(-s,-1),(s,-1),
    (s+1,0),(-s-1,0),(0,h+2),(0,-h-2)]

def chartPairWitness (p : Point) : Fin 12 → Point :=
  let w := W p.1 p.2
  let v := V p.1 p.2
  ![w,v,(0,p.2),(-v.1,v.2),(-w.1,w.2),(-p.2,0),
    (-w.1,-w.2),(-v.1,-v.2),(0,-p.2),(v.1,-v.2),(w.1,-w.2),(p.2,0)]

theorem chart_triple_contacts (p : Point) (hp : InRootBox p.1 p.2)
    (hF : F p.1 p.2 = 0) (i : Fin 10) :
    sqDist (chartTripleWitness p i) (chartCenter p (tripleFirst i)) = 1 ∧
    sqDist (chartTripleWitness p i) (chartCenter p (tripleSecond i)) = 1 ∧
    sqDist (chartTripleWitness p i) (chartCenter p (tripleThird i)) = 1 := by
  have hi := inner_unit_identity p.1
  have hq := chart_Q_contacts p hp (chart_regular_of_box p hp) hF
  have hrad := root_box_radicands_positive p hp
  have hc2 : (c p.1 p.2)^2 = 1-(p.2-s p.1-1)^2/4 :=
    Real.sq_sqrt (le_of_lt hrad.1)
  have hf2 : (f p.1 p.2)^2 =
      1-(p.2-DiskCovering.N16.Root.h p.1-2)^2/4 := Real.sq_sqrt (le_of_lt hrad.2)
  have hqp : (s p.1-(Q p.1 p.2).1)^2+(1-(Q p.1 p.2).2)^2 = 1 := by
    simpa [sqDist, vsub] using hq.1
  have hT : (s p.1+1-b p.1 p.2)^2+(c p.1 p.2)^2 = 1 := by
    rw [hc2]
    simp [b]
    ring
  have hS : (f p.1 p.2)^2+(DiskCovering.N16.Root.h p.1+2-g p.1 p.2)^2 = 1 := by
    rw [hf2]
    simp [g]
    ring
  fin_cases i <;>
    (refine ⟨?_,?_,?_⟩ <;>
      dsimp [chartTripleWitness, tripleFirst, tripleSecond, tripleThird,
        chartCenter, chartParameters, Root.StressModel.centers,
        Lower.Candidate.Input.movingTriples, sqDist, vsub] <;>
      nlinarith [hi, hqp, hT, hS])

theorem circum_eq_of_equal_contacts {a b c q : Point}
    (hd : cross (vsub b a) (vsub c a) ≠ 0)
    (hab : sqDist q a = sqDist q b)
    (hac : sqDist q a = sqDist q c) :
    Root.StressModel.circum a b c = q := by
  have h1 : 2*((q.1-a.1)*(b.1-a.1)+(q.2-a.2)*(b.2-a.2)) =
      sqNorm (vsub b a) := by
    dsimp [sqDist, sqNorm, vsub] at hab ⊢
    nlinarith
  have h2 : 2*((q.1-a.1)*(c.1-a.1)+(q.2-a.2)*(c.2-a.2)) =
      sqNorm (vsub c a) := by
    dsimp [sqDist, sqNorm, vsub] at hac ⊢
    nlinarith
  have hx : 2*(q.1-a.1)*cross (vsub b a) (vsub c a) =
      sqNorm (vsub b a)*(c.2-a.2) - (b.2-a.2)*sqNorm (vsub c a) := by
    dsimp [sqNorm, cross, vsub] at h1 h2 ⊢
    linear_combination h1*(c.2-a.2) - h2*(b.2-a.2)
  have hy : 2*(q.2-a.2)*cross (vsub b a) (vsub c a) =
      (b.1-a.1)*sqNorm (vsub c a) - sqNorm (vsub b a)*(c.1-a.1) := by
    dsimp [sqNorm, cross, vsub] at h1 h2 ⊢
    linear_combination h2*(b.1-a.1) - h1*(c.1-a.1)
  have hx' : 2*(q.1-a.1)*cross (vsub b a) (vsub c a) =
      sqNorm (vsub b a)*(vsub c a).2 - (vsub b a).2*sqNorm (vsub c a) := by
    simpa [vsub] using hx
  have hy' : 2*(q.2-a.2)*cross (vsub b a) (vsub c a) =
      (vsub b a).1*sqNorm (vsub c a) - sqNorm (vsub b a)*(vsub c a).1 := by
    simpa [vsub] using hy
  have hd' : 2*cross (vsub b a) (vsub c a) ≠ 0 :=
    mul_ne_zero (by norm_num) hd
  apply Prod.ext
  · dsimp [Root.StressModel.circum]
    rw [← hx']
    field_simp [hd']
    ring
  · dsimp [Root.StressModel.circum]
    rw [← hy']
    field_simp [hd']
    ring

theorem chart_triple_det_ne (p : Point) (hp : InRootBox p.1 p.2) (i : Fin 10) :
    cross (vsub (chartCenter p (tripleSecond i)) (chartCenter p (tripleFirst i)))
      (vsub (chartCenter p (tripleThird i)) (chartCenter p (tripleFirst i))) ≠ 0 := by
  obtain ⟨hslo,hshi,hhlo,hhhi,hblo,hbhi,hclo,hchi,hflo,hfhi,hghi⟩ :=
    root_box_shape_ranges p hp
  obtain ⟨hwxl,hwxu,hwyl,hwyu,hvxl,hvxu,hvyl,hvyu,hqxl,hqxu,hqyl,hqyu⟩ :=
    root_auxiliary_coordinate_ranges_of_box p hp
  fin_cases i
  case «0» =>
    have hdet : cross (vsub (chartCenter p (tripleSecond 0))
        (chartCenter p (tripleFirst 0)))
        (vsub (chartCenter p (tripleThird 0)) (chartCenter p (tripleFirst 0))) =
        -2*s p.1*(1+DiskCovering.N16.Root.h p.1) := by
      simp [chartCenter, chartParameters, Root.StressModel.centers, tripleFirst,
        tripleSecond, tripleThird, Lower.Candidate.Input.movingTriples, cross, vsub]
      ring
    have hdetn : cross (vsub (chartCenter p (tripleSecond 0))
        (chartCenter p (tripleFirst 0)))
        (vsub (chartCenter p (tripleThird 0)) (chartCenter p (tripleFirst 0))) ≠ 0 := by
      rw [hdet]
      exact mul_ne_zero (mul_ne_zero (by norm_num)
        (ne_of_gt (by linarith [hslo]))) (ne_of_gt (by linarith [hhlo]))
    simpa [tripleFirst, tripleSecond, tripleThird] using hdetn
  case «1» =>
    have hdet : cross (vsub (chartCenter p (tripleSecond 1))
        (chartCenter p (tripleFirst 1)))
        (vsub (chartCenter p (tripleThird 1)) (chartCenter p (tripleFirst 1))) =
        2*s p.1*(1+DiskCovering.N16.Root.h p.1) := by
      simp [chartCenter, chartParameters, Root.StressModel.centers, tripleFirst,
        tripleSecond, tripleThird, Lower.Candidate.Input.movingTriples, cross, vsub]
      ring
    have hdetn : cross (vsub (chartCenter p (tripleSecond 1))
        (chartCenter p (tripleFirst 1)))
        (vsub (chartCenter p (tripleThird 1)) (chartCenter p (tripleFirst 1))) ≠ 0 := by
      rw [hdet]
      exact mul_ne_zero (mul_ne_zero (by norm_num)
        (ne_of_gt (by linarith [hslo]))) (ne_of_gt (by linarith [hhlo]))
    simpa [tripleFirst, tripleSecond, tripleThird] using hdetn
  case «9» =>
    have hdet : cross (vsub (chartCenter p (tripleSecond 9))
        (chartCenter p (tripleFirst 9)))
        (vsub (chartCenter p (tripleThird 9)) (chartCenter p (tripleFirst 9))) =
        2*f p.1 p.2*(g p.1 p.2-DiskCovering.N16.Root.h p.1-1) := by
      simp [chartCenter, chartParameters, Root.StressModel.centers, tripleFirst,
        tripleSecond, tripleThird, Lower.Candidate.Input.movingTriples, cross, vsub]
      ring
    have hdetn : cross (vsub (chartCenter p (tripleSecond 9))
        (chartCenter p (tripleFirst 9)))
        (vsub (chartCenter p (tripleThird 9)) (chartCenter p (tripleFirst 9))) ≠ 0 := by
      rw [hdet]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hflo))
        (ne_of_gt (by linarith [hghi, hhhi]))
    simpa [tripleFirst, tripleSecond, tripleThird] using hdetn
  all_goals
    simp [chartCenter, chartParameters, Root.StressModel.centers,
      tripleFirst, tripleSecond, tripleThird, Lower.Candidate.Input.movingTriples,
      cross, vsub]
    by_contra hd
    nlinarith [hslo, hshi, hhlo, hhhi, hblo, hbhi, hclo, hchi,
      hflo, hfhi, hghi, hqxl, hqxu, hqyl, hqyu]

theorem chart_circum_eq (p : Point) (hp : InRootBox p.1 p.2)
    (hF : F p.1 p.2 = 0) (i : Fin 10) :
    Root.StressModel.circum (chartCenter p (tripleFirst i))
      (chartCenter p (tripleSecond i)) (chartCenter p (tripleThird i)) =
        chartTripleWitness p i := by
  have hcontacts := chart_triple_contacts p hp hF i
  apply circum_eq_of_equal_contacts (chart_triple_det_ne p hp i)
  · exact hcontacts.1.trans hcontacts.2.1.symm
  · exact hcontacts.1.trans hcontacts.2.2.symm

theorem chart_face_constraint_zero (p : Point) (hp : InRootBox p.1 p.2)
    (hF : F p.1 p.2 = 0) (i : Fin 10) :
    Root.StressModel.constraint (chartParameters p) ⟨i.val, by omega⟩ = 0 := by
  have hcirc := chart_circum_eq p hp hF i
  have hcontact := (chart_triple_contacts p hp hF i).1
  fin_cases i <;>
    (simp [chartCenter, chartParameters, Root.StressModel.centers,
      chartTripleWitness, tripleFirst, tripleSecond, tripleThird,
      Lower.Candidate.Input.movingTriples] at hcirc hcontact;
      simp [Root.StressModel.constraint, chartParameters, Root.StressModel.centers,
        Lower.Candidate.Input.movingTriples, hcirc, hcontact])

theorem boundary_eq_of_contact {a b q : Point} {R : ℝ}
    (hnn : sqNorm (vsub b a) ≠ 0)
    (hcircle : sqNorm q = R^2)
    (hequid : sqDist q a = sqDist q b)
    (horient : 0 < cross q (vsub b a)) :
    Root.StressModel.boundary a b R = q ∧
      0 < Real.sqrt ((R^2-sqNorm (vsmul
        (((sqNorm b-sqNorm a)/2)/sqNorm (vsub b a)) (vsub b a))) /
          sqNorm (vsub b a)) := by
  let n := vsub b a
  let nn := sqNorm n
  let k := (sqNorm b-sqNorm a)/2
  let foot := vsmul (k/nn) n
  let alpha := cross q n/nn
  have hn0 : n ≠ (0,0) := by
    intro hn0
    apply hnn
    simp [n, hn0, sqNorm]
  have hnpos : 0 < nn := by
    simpa [nn] using (sqNorm_pos n hn0)
  have hdot : dot q n = k := by
    dsimp [sqDist, dot, vsub, n, sqNorm, k] at hequid ⊢
    nlinarith
  have hfootdot : dot foot n = k := by
    dsimp [foot, nn, k, dot, vsmul, sqNorm]
    have hnsq : n.1^2+n.2^2 ≠ 0 := by
      simpa [nn, sqNorm] using (ne_of_gt hnpos)
    field_simp [hnsq]
  have horth : dot (vsub q foot) n = 0 := by
    dsimp [dot, vsub] at hdot hfootdot ⊢
    nlinarith
  have hcross : cross (vsub q foot) n = cross q n := by
    dsimp [cross, vsub, foot, vsmul]
    ring
  have hx : nn*(vsub q foot).1 = cross q n*n.2 := by
    dsimp [dot] at horth
    dsimp [nn, cross, sqNorm] at hcross ⊢
    linear_combination horth*n.1 + hcross*n.2
  have hy : nn*(vsub q foot).2 = -cross q n*n.1 := by
    dsimp [dot] at horth
    dsimp [nn, cross, sqNorm] at hcross ⊢
    linear_combination horth*n.2 - hcross*n.1
  have hvx : (vsub q foot).1 = alpha*n.2 := by
    dsimp [alpha]
    field_simp [ne_of_gt hnpos]
    nlinarith [hx]
  have hvy : (vsub q foot).2 = -alpha*n.1 := by
    dsimp [alpha]
    field_simp [ne_of_gt hnpos]
    nlinarith [hy]
  have hqrepr : q = vadd foot (vsmul alpha (n.2,-n.1)) := by
    apply Prod.ext
    · have hh := hvx
      dsimp [vsub] at hh
      dsimp [vadd, vsmul]
      linarith
    · have hh := hvy
      dsimp [vsub] at hh
      dsimp [vadd, vsmul]
      linarith
  have hfootorth : dot foot (n.2,-n.1) = 0 := by
    dsimp [foot, dot, vsmul]
    ring
  have henergy : sqNorm q = sqNorm foot + alpha^2*nn := by
    rw [hqrepr]
    dsimp [dot] at hfootorth
    dsimp [sqNorm, vadd, vsmul, nn]
    linear_combination (2*alpha)*hfootorth
  have hrad : (R^2-sqNorm foot)/nn = alpha^2 := by
    field_simp [ne_of_gt hnpos]
    nlinarith [hcircle, henergy]
  have halpha : 0 < alpha := div_pos horient hnpos
  have hheight : Real.sqrt ((R^2-sqNorm foot)/nn) = alpha := by
    rw [hrad, Real.sqrt_sq_eq_abs, abs_of_pos halpha]
  refine ⟨?_,?_⟩
  change (foot.1 + Real.sqrt ((R^2-sqNorm foot)/nn)*n.2,
    foot.2 - Real.sqrt ((R^2-sqNorm foot)/nn)*n.1) = q
  rw [hheight]
  · apply Prod.ext
    · have h := congrArg Prod.fst hqrepr
      simpa [vadd, vsmul] using h.symm
    · have h := congrArg Prod.snd hqrepr
      dsimp [vadd, vsmul, alpha] at h ⊢
      field_simp [ne_of_gt hnpos] at h ⊢
      nlinarith [h]
  · rw [hheight]
    exact halpha

def mirrorX (p : Point) : Point := (-p.1,p.2)
def mirrorY (p : Point) : Point := (p.1,-p.2)
def negatePoint (p : Point) : Point := (-p.1,-p.2)

theorem sqDist_mirrorX (a b : Point) :
    sqDist (mirrorX a) (mirrorX b) = sqDist a b := by
  simp [sqDist, mirrorX]
  ring

theorem sqDist_mirrorY (a b : Point) :
    sqDist (mirrorY a) (mirrorY b) = sqDist a b := by
  simp [sqDist, mirrorY]
  ring

theorem sqDist_negate (a b : Point) :
    sqDist (negatePoint a) (negatePoint b) = sqDist a b := by
  simp [sqDist, negatePoint]
  ring

theorem sqNorm_mirrorX (a : Point) : sqNorm (mirrorX a) = sqNorm a := by
  simp [sqNorm, mirrorX]

theorem sqNorm_mirrorY (a : Point) : sqNorm (mirrorY a) = sqNorm a := by
  simp [sqNorm, mirrorY]

theorem sqNorm_negate (a : Point) : sqNorm (negatePoint a) = sqNorm a := by
  simp [sqNorm, negatePoint]

theorem chart_pair_contacts (p : Point) (hp : InRootBox p.1 p.2)
    (hF : F p.1 p.2 = 0) (i : Fin 12) :
    sqNorm (chartPairWitness p i) = p.2^2 ∧
    sqDist (chartPairWitness p i) (chartCenter p (pairFirst i)) = 1 ∧
    sqDist (chartPairWitness p i) (chartCenter p (pairSecond i)) = 1 := by
  have houter := chart_outer_contacts p hp (chart_regular_of_box p hp)
  have hq := chart_Q_contacts p hp (chart_regular_of_box p hp) hF
  have hrad := root_box_radicands_positive p hp
  have hc2 : (c p.1 p.2)^2 = 1-(p.2-s p.1-1)^2/4 :=
    Real.sq_sqrt (le_of_lt hrad.1)
  have hf2 : (f p.1 p.2)^2 =
      1-(p.2-DiskCovering.N16.Root.h p.1-2)^2/4 := Real.sq_sqrt (le_of_lt hrad.2)
  have hBaxis : (p.2-b p.1 p.2)^2+(c p.1 p.2)^2 = 1 := by
    rw [hc2]
    simp [b]
    ring
  have hCaxis : (f p.1 p.2)^2+(p.2-g p.1 p.2)^2 = 1 := by
    rw [hf2]
    simp [g]
    ring
  have hWB : sqDist (W p.1 p.2) (b p.1 p.2,c p.1 p.2) = 1 := houter.2.1
  have hVC : sqDist (V p.1 p.2) (f p.1 p.2,g p.1 p.2) = 1 := houter.2.2.2
  have hWQ : sqDist (W p.1 p.2) (Q p.1 p.2) = 1 := hq.2.1
  have hVQ : sqDist (V p.1 p.2) (Q p.1 p.2) = 1 := hq.2.2
  have hBaxisD : sqDist (p.2,0) (b p.1 p.2,c p.1 p.2) = 1 := by
    simpa [sqDist] using hBaxis
  have hCaxisD : sqDist (0,p.2) (f p.1 p.2,g p.1 p.2) = 1 := by
    simpa [sqDist] using hCaxis
  have hWnorm : sqNorm (W p.1 p.2) = p.2^2 := houter.1
  have hVnorm : sqNorm (V p.1 p.2) = p.2^2 := houter.2.2.1
  have hRB : sqDist (p.2,0) (b p.1 p.2,-c p.1 p.2) = 1 := by
    simpa [mirrorY] using (sqDist_mirrorY (p.2,0) (b p.1 p.2,c p.1 p.2)).trans hBaxisD
  have hRC : sqDist (0,p.2) (-f p.1 p.2,g p.1 p.2) = 1 := by
    simpa [mirrorX] using (sqDist_mirrorX (0,p.2) (f p.1 p.2,g p.1 p.2)).trans hCaxisD
  have hBaxisX : sqDist (-p.2,0) (-b p.1 p.2,c p.1 p.2) = 1 := by
    simpa [mirrorX] using (sqDist_mirrorX (p.2,0) (b p.1 p.2,c p.1 p.2)).trans hBaxisD
  have hBaxisNeg : sqDist (-p.2,0) (-b p.1 p.2,-c p.1 p.2) = 1 := by
    simpa [negatePoint] using (sqDist_negate (p.2,0) (b p.1 p.2,c p.1 p.2)).trans hBaxisD
  have hCaxisNeg : sqDist (0,-p.2) (-f p.1 p.2,-g p.1 p.2) = 1 := by
    simpa [negatePoint] using (sqDist_negate (0,p.2) (f p.1 p.2,g p.1 p.2)).trans hCaxisD
  have hCaxisY : sqDist (0,-p.2) (f p.1 p.2,-g p.1 p.2) = 1 := by
    simpa [mirrorY] using (sqDist_mirrorY (0,p.2) (f p.1 p.2,g p.1 p.2)).trans hCaxisD
  fin_cases i
  case «0» =>
    refine ⟨?_,?_,?_⟩
    · simpa [chartPairWitness,sqNorm] using hWnorm
    · simpa [chartPairWitness,pairFirst,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs] using hWB
    · simpa [chartPairWitness,pairSecond,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs] using hWQ
  case «1» =>
    refine ⟨?_,?_,?_⟩
    · simpa [chartPairWitness,sqNorm] using hVnorm
    · simpa [chartPairWitness,pairFirst,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs] using hVQ
    · simpa [chartPairWitness,pairSecond,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs] using hVC
  case «2» =>
    refine ⟨?_,?_,?_⟩
    · simp [chartPairWitness,sqNorm]
    · simpa [chartPairWitness,pairFirst,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs] using hCaxisD
    · simpa [chartPairWitness,pairSecond,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs] using hRC
  case «3» =>
    refine ⟨?_,?_,?_⟩
    · simpa [chartPairWitness,mirrorX] using (sqNorm_mirrorX (V p.1 p.2)).trans hVnorm
    · simpa [chartPairWitness,pairFirst,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs,mirrorX] using
          (sqDist_mirrorX (V p.1 p.2) (f p.1 p.2,g p.1 p.2)).trans hVC
    · simpa [chartPairWitness,pairSecond,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs,mirrorX] using
          (sqDist_mirrorX (V p.1 p.2) (Q p.1 p.2)).trans hVQ
  case «4» =>
    refine ⟨?_,?_,?_⟩
    · simpa [chartPairWitness,mirrorX] using (sqNorm_mirrorX (W p.1 p.2)).trans hWnorm
    · simpa [chartPairWitness,pairFirst,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs,mirrorX] using
          (sqDist_mirrorX (W p.1 p.2) (Q p.1 p.2)).trans hWQ
    · simpa [chartPairWitness,pairSecond,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs,mirrorX] using
          (sqDist_mirrorX (W p.1 p.2) (b p.1 p.2,c p.1 p.2)).trans hWB
  case «5» =>
    refine ⟨?_,?_,?_⟩
    · simp [chartPairWitness,sqNorm]
    · simpa [chartPairWitness,pairFirst,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs,mirrorX] using hBaxisX
    · simpa [chartPairWitness,pairSecond,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs,negatePoint] using hBaxisNeg
  case «6» =>
    refine ⟨?_,?_,?_⟩
    · simpa [chartPairWitness,negatePoint] using (sqNorm_negate (W p.1 p.2)).trans hWnorm
    · simpa [chartPairWitness,pairFirst,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs,negatePoint] using
          (sqDist_negate (W p.1 p.2) (b p.1 p.2,c p.1 p.2)).trans hWB
    · simpa [chartPairWitness,pairSecond,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs,negatePoint] using
          (sqDist_negate (W p.1 p.2) (Q p.1 p.2)).trans hWQ
  case «7» =>
    refine ⟨?_,?_,?_⟩
    · simpa [chartPairWitness,negatePoint] using (sqNorm_negate (V p.1 p.2)).trans hVnorm
    · simpa [chartPairWitness,pairFirst,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs,negatePoint] using
          (sqDist_negate (V p.1 p.2) (Q p.1 p.2)).trans hVQ
    · simpa [chartPairWitness,pairSecond,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs,negatePoint] using
          (sqDist_negate (V p.1 p.2) (f p.1 p.2,g p.1 p.2)).trans hVC
  case «8» =>
    refine ⟨?_,?_,?_⟩
    · simp [chartPairWitness,sqNorm]
    · simpa [chartPairWitness,pairFirst,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs,negatePoint] using hCaxisNeg
    · simpa [chartPairWitness,pairSecond,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs,mirrorY] using hCaxisY
  case «9» =>
    refine ⟨?_,?_,?_⟩
    · simpa [chartPairWitness,mirrorY] using (sqNorm_mirrorY (V p.1 p.2)).trans hVnorm
    · simpa [chartPairWitness,pairFirst,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs,mirrorY] using
          (sqDist_mirrorY (V p.1 p.2) (f p.1 p.2,g p.1 p.2)).trans hVC
    · simpa [chartPairWitness,pairSecond,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs,mirrorY] using
          (sqDist_mirrorY (V p.1 p.2) (Q p.1 p.2)).trans hVQ
  case «10» =>
    refine ⟨?_,?_,?_⟩
    · simpa [chartPairWitness,mirrorY] using (sqNorm_mirrorY (W p.1 p.2)).trans hWnorm
    · simpa [chartPairWitness,pairFirst,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs,mirrorY] using
          (sqDist_mirrorY (W p.1 p.2) (Q p.1 p.2)).trans hWQ
    · simpa [chartPairWitness,pairSecond,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs,mirrorY] using
          (sqDist_mirrorY (W p.1 p.2) (b p.1 p.2,c p.1 p.2)).trans hWB
  case «11» =>
    refine ⟨?_,?_,?_⟩
    · simp [chartPairWitness,sqNorm]
    · simpa [chartPairWitness,pairFirst,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs,mirrorY] using hRB
    · simpa [chartPairWitness,pairSecond,chartCenter,chartParameters,
        Root.StressModel.centers,Lower.Candidate.Input.movingPairs] using hBaxisD

theorem chart_pair_orientation (p : Point) (hp : InRootBox p.1 p.2)
    (i : Fin 12) :
    0 < cross (chartPairWitness p i)
      (vsub (chartCenter p (pairSecond i)) (chartCenter p (pairFirst i))) := by
  obtain ⟨_,_,hRlo,_⟩ := root_box_bounds_of_point p hp
  obtain ⟨_,_,_,_,hblo,_,hclo,hchi,hflo,hfhi,hghi⟩ := root_box_shape_ranges p hp
  have hbase := root_orientation_cross_signs p hp hblo hclo hchi hflo hfhi hghi
  dsimp [cross] at hbase
  have hRpos : 0 < p.2 := by linarith
  have hRcpos : 0 < p.2*c p.1 p.2 := mul_pos hRpos hclo
  have hRfpos : 0 < p.2*f p.1 p.2 := mul_pos hRpos hflo
  fin_cases i <;>
    simp [chartPairWitness, pairFirst, pairSecond, chartCenter, chartParameters,
      Root.StressModel.centers, Lower.Candidate.Input.movingPairs, cross, vsub
] <;>
    first | positivity
          | nlinarith [hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2,
              hRcpos, hRfpos]

theorem chart_boundary_eq (p : Point) (hp : InRootBox p.1 p.2)
    (hF : F p.1 p.2 = 0) (i : Fin 12) :
    Root.StressModel.boundary (chartCenter p (pairFirst i))
      (chartCenter p (pairSecond i)) p.2 = chartPairWitness p i := by
  have hcontacts := chart_pair_contacts p hp hF i
  have horient := chart_pair_orientation p hp i
  have hseg : vsub (chartCenter p (pairSecond i)) (chartCenter p (pairFirst i)) ≠
      (0,0) := by
    intro hz
    rw [hz] at horient
    simp [cross] at horient
  have hnn : sqNorm (vsub (chartCenter p (pairSecond i))
      (chartCenter p (pairFirst i))) ≠ 0 := by
    intro hz
    exact hseg ((sqNorm_eq_zero_iff _).mp hz)
  exact (boundary_eq_of_contact hnn hcontacts.1
    (hcontacts.2.1.trans hcontacts.2.2.symm) horient).1

theorem chart_boundary_height_pos (p : Point) (hp : InRootBox p.1 p.2)
    (hF : F p.1 p.2 = 0) (i : Fin 12) :
    0 < Real.sqrt ((p.2^2-sqNorm (vsmul
      (((sqNorm (chartCenter p (pairSecond i))-
        sqNorm (chartCenter p (pairFirst i)))/2) /
        sqNorm (vsub (chartCenter p (pairSecond i)) (chartCenter p (pairFirst i))))
      (vsub (chartCenter p (pairSecond i)) (chartCenter p (pairFirst i))))) /
        sqNorm (vsub (chartCenter p (pairSecond i)) (chartCenter p (pairFirst i)))) := by
  have hcontacts := chart_pair_contacts p hp hF i
  have horient := chart_pair_orientation p hp i
  have hseg : vsub (chartCenter p (pairSecond i)) (chartCenter p (pairFirst i)) ≠
      (0,0) := by
    intro hz
    rw [hz] at horient
    simp [cross] at horient
  have hnn : sqNorm (vsub (chartCenter p (pairSecond i))
      (chartCenter p (pairFirst i))) ≠ 0 := by
    intro hz
    exact hseg ((sqNorm_eq_zero_iff _).mp hz)
  have hdata := boundary_eq_of_contact hnn hcontacts.1
    (hcontacts.2.1.trans hcontacts.2.2.symm) horient
  simpa [vsub, vsmul] using hdata.2

theorem chart_pair_constraint_zero (p : Point) (hp : InRootBox p.1 p.2)
    (hF : F p.1 p.2 = 0) (i : Fin 12) :
    Root.StressModel.constraint (chartParameters p) ⟨10+i.val, by omega⟩ = 0 := by
  have hbnd := chart_boundary_eq p hp hF i
  have hcontacts := chart_pair_contacts p hp hF i
  fin_cases i <;>
    (simp [chartCenter, chartParameters, Root.StressModel.centers,
      chartPairWitness, pairFirst, pairSecond, Lower.Candidate.Input.movingPairs] at hbnd hcontacts;
      simp [Root.StressModel.constraint, chartParameters, Root.StressModel.centers,
        Lower.Candidate.Input.movingPairs, hbnd, hcontacts])

theorem chart_constraint_zero (p : Point) (hp : InRootBox p.1 p.2)
    (hF : F p.1 p.2 = 0) (i : Fin 22) :
    Root.StressModel.constraint (chartParameters p) i = 0 := by
  by_cases hi : i.val < 10
  · have hf := chart_face_constraint_zero p hp hF ⟨i.val,hi⟩
    simpa [Root.StressModel.constraint, hi] using hf
  · let j : Fin 12 := ⟨i.val-10, by omega⟩
    have hb := chart_pair_constraint_zero p hp hF j
    simpa [Root.StressModel.constraint, hi, j] using hb

theorem chart_orbitSum_zero (p : Point) (hp : InRootBox p.1 p.2)
    (hF : F p.1 p.2 = 0) (k : Fin 8) :
    Root.StressModel.orbitSum k (chartParameters p) = 0 := by
  unfold Root.StressModel.orbitSum
  apply Finset.sum_eq_zero
  intro i hi
  simp [chart_constraint_zero p hp hF i]

theorem chartParameters_exactRoot :
    chartParameters (exactRoot.t,exactRoot.R) = Root.StressModel.parameters := rfl

@[fun_prop] theorem stress_centers_differentiable (i : Fin 16) :
    Differentiable ℝ (fun z : Root.StressModel.Parameters => Root.StressModel.centers z i) := by
  fin_cases i <;> simp [Root.StressModel.centers] <;> fun_prop

@[fun_prop] theorem stress_centers_differentiableAt (i : Fin 16)
    (z : Root.StressModel.Parameters) :
    DifferentiableAt ℝ (fun p : Root.StressModel.Parameters => Root.StressModel.centers p i) z := by
  fin_cases i <;> simp [Root.StressModel.centers] <;> fun_prop

private theorem chart_contDiffAt (h : Root.RootFiniteFacts) :
    ContDiffAt ℝ 1 (fun p : Point => s p.1) (exactRoot.t, exactRoot.R) ∧
    ContDiffAt ℝ 1 (fun p : Point => Root.h p.1) (exactRoot.t, exactRoot.R) ∧
    ContDiffAt ℝ 1 (fun p : Point => b p.1 p.2) (exactRoot.t, exactRoot.R) ∧
    ContDiffAt ℝ 1 (fun p : Point => c p.1 p.2) (exactRoot.t, exactRoot.R) ∧
    ContDiffAt ℝ 1 (fun p : Point => f p.1 p.2) (exactRoot.t, exactRoot.R) ∧
    ContDiffAt ℝ 1 (fun p : Point => g p.1 p.2) (exactRoot.t, exactRoot.R) ∧
    ContDiffAt ℝ 1 (fun p : Point => Q p.1 p.2) (exactRoot.t, exactRoot.R) := by
  let z : Point := (exactRoot.t, exactRoot.R)
  have hS : ContDiffAt ℝ 1 (fun p : Point => s p.1) z := by
    unfold s
    fun_prop (disch := positivity)
  have hH : ContDiffAt ℝ 1 (fun p : Point => Root.h p.1) z := by
    unfold Root.h
    fun_prop (disch := positivity)
  have hB : ContDiffAt ℝ 1 (fun p : Point => b p.1 p.2) z := by
    unfold b
    fun_prop
  have hC : ContDiffAt ℝ 1 (fun p : Point => c p.1 p.2) z := by
    have hrad := exactRoot_radicands_positive.1.ne'
    unfold c
    fun_prop (disch := assumption)
  have hF : ContDiffAt ℝ 1 (fun p : Point => f p.1 p.2) z := by
    have hrad := exactRoot_radicands_positive.2.ne'
    unfold f
    fun_prop (disch := assumption)
  have hG : ContDiffAt ℝ 1 (fun p : Point => g p.1 p.2) z := by
    unfold g
    fun_prop
  have hW : ContDiffAt ℝ 1 (fun p : Point => W p.1 p.2) z := by
    have hb := h.regular.b_norm
    unfold W
    fun_prop (disch := assumption)
  have hV : ContDiffAt ℝ 1 (fun p : Point => V p.1 p.2) z := by
    have hc := h.regular.c_norm
    unfold V
    fun_prop (disch := assumption)
  have hQ : ContDiffAt ℝ 1 (fun p : Point => Q p.1 p.2) z := by
    have hdelta := h.regular.delta
    have hD : ContDiffAt ℝ 1 (fun p : Point => Root.delta p.1 p.2) z := by
      unfold Root.delta
      fun_prop
    unfold Q
    fun_prop (disch := assumption)
  exact ⟨hS, hH, hB, hC, hF, hG, hQ⟩

theorem rootCurveFunction_contDiffAt (h : Root.RootFiniteFacts) :
    ContDiffAt ℝ 1 rootCurveFunction (exactRoot.t, exactRoot.R) := by
  obtain ⟨hS, _, _, _, _, _, hQ⟩ := chart_contDiffAt h
  unfold rootCurveFunction F sqDist
  fun_prop

theorem rootCurve_fderiv_right (h : Root.RootFiniteFacts) :
    fderiv ℝ rootCurveFunction (exactRoot.t, exactRoot.R) (0,1) =
      deriv (fun x => F exactRoot.t x) exactRoot.R := by
  have hf := ((rootCurveFunction_contDiffAt h).differentiableAt (by norm_num)).hasFDerivAt
  have hconst : HasDerivAt (fun _ : ℝ => exactRoot.t) 0 exactRoot.R := by
    simpa using (hasDerivAt_const exactRoot.R exactRoot.t)
  have hp : HasDerivAt (fun x => (exactRoot.t,x)) (0,1) exactRoot.R := by
    exact HasDerivAt.prodMk hconst (hasDerivAt_id exactRoot.R)
  have hc := hf.comp exactRoot.R hp.hasFDerivAt
  have hc' : fderiv ℝ rootCurveFunction (exactRoot.t, exactRoot.R) (0,1) =
      deriv (rootCurveFunction ∘ fun x => (exactRoot.t,x)) exactRoot.R := by
    simpa [ContinuousLinearMap.comp_apply] using hc.hasDerivAt.deriv.symm
  calc
    _ = deriv (rootCurveFunction ∘ fun x => (exactRoot.t,x)) exactRoot.R := hc'
    _ = deriv (fun x => F exactRoot.t x) exactRoot.R := rfl

theorem rootCurve_fderiv_left (h : Root.RootFiniteFacts) :
    fderiv ℝ rootCurveFunction (exactRoot.t, exactRoot.R) (1,0) =
      deriv (fun x => F x exactRoot.R) exactRoot.t := by
  have hf := ((rootCurveFunction_contDiffAt h).differentiableAt (by norm_num)).hasFDerivAt
  have hconst : HasDerivAt (fun _ : ℝ => exactRoot.R) 0 exactRoot.t := by
    simpa using (hasDerivAt_const exactRoot.t exactRoot.R)
  have hp : HasDerivAt (fun x => (x,exactRoot.R)) (1,0) exactRoot.t := by
    exact HasDerivAt.prodMk (hasDerivAt_id exactRoot.t) hconst
  have hc := hf.comp exactRoot.t hp.hasFDerivAt
  have hc' : fderiv ℝ rootCurveFunction (exactRoot.t, exactRoot.R) (1,0) =
      deriv (rootCurveFunction ∘ fun x => (x,exactRoot.R)) exactRoot.t := by
    simpa [ContinuousLinearMap.comp_apply] using hc.hasDerivAt.deriv.symm
  calc
    _ = deriv (rootCurveFunction ∘ fun x => (x,exactRoot.R)) exactRoot.t := hc'
    _ = deriv (fun x => F x exactRoot.R) exactRoot.t := rfl

def scalarContinuousLinearMap (a : ℝ) : ℝ →L[ℝ] ℝ :=
  a • ContinuousLinearMap.id ℝ ℝ

theorem scalarContinuousLinearMap_equiv (a : ℝ) (ha : a ≠ 0) :
    ∃ e : ℝ ≃L[ℝ] ℝ, (e : ℝ →L[ℝ] ℝ) = scalarContinuousLinearMap a := by
  let A := scalarContinuousLinearMap a
  have hker : A.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    have hax : a*x = a*y := by simpa [A, scalarContinuousLinearMap] using hxy
    exact mul_left_cancel₀ ha hax
  have hrange : A.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    refine ⟨a⁻¹*y, ?_⟩
    simp [A, scalarContinuousLinearMap, ha]
  refine ⟨ContinuousLinearEquiv.ofBijective A hker hrange, ?_⟩
  exact ContinuousLinearEquiv.coe_ofBijective A hker hrange

theorem root_curve_exists (h : Root.RootFiniteFacts) :
    ∃ ψ : ℝ → ℝ,
      ψ exactRoot.t = exactRoot.R ∧
      HasStrictDerivAt ψ 0 exactRoot.t ∧
      ∀ᶠ t in 𝓝 exactRoot.t, F t (ψ t) = 0 := by
  let p : Point := (exactRoot.t,exactRoot.R)
  let L : Point →L[ℝ] ℝ := fderiv ℝ rootCurveFunction p
  have hrootF : rootCurveFunction p = 0 := by
    simp [rootCurveFunction, p, exactRoot.stationary.1]
  have hstrict : HasStrictFDerivAt rootCurveFunction L p := by
    exact (rootCurveFunction_contDiffAt h).hasStrictFDerivAt_fderiv (by norm_num)
  have hLr : 0 < L (0,1) := by
    change 0 < fderiv ℝ rootCurveFunction p (0,1)
    rw [rootCurve_fderiv_right h]
    exact h.root_curve_regular
  have hLt : L (1,0) = 0 := by
    change fderiv ℝ rootCurveFunction p (1,0) = 0
    rw [rootCurve_fderiv_left h]
    exact exactRoot.stationary.2
  have hLinr : L.comp (ContinuousLinearMap.inr ℝ ℝ ℝ) =
      scalarContinuousLinearMap (L (0,1)) := by
    apply ContinuousLinearMap.ext
    intro x
    change L (0,x) = L (0,1) * x
    have hx : ((0:ℝ),x) = x • ((0:ℝ),(1:ℝ)) := by ext <;> simp
    rw [hx, map_smul]
    simp [smul_eq_mul, mul_comm]
  have hInvertible :
      (L.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    obtain ⟨e,he⟩ := scalarContinuousLinearMap_equiv (L (0,1)) (ne_of_gt hLr)
    refine ⟨e, ?_⟩
    rw [he, ← hLinr]
  let ψ := hstrict.implicitFunctionOfProdDomain hInvertible
  have hψstrict : HasStrictFDerivAt ψ
      (-(L.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).inverse ∘L
        (L.comp (ContinuousLinearMap.inl ℝ ℝ ℝ))) exactRoot.t :=
    hstrict.hasStrictFDerivAt_implicitFunctionOfProdDomain hInvertible
  have hLinl : L.comp (ContinuousLinearMap.inl ℝ ℝ ℝ) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change L (x,0) = 0
    have hx : ((x:ℝ),(0:ℝ)) = x • ((1:ℝ),(0:ℝ)) := by ext <;> simp
    rw [hx, map_smul, hLt]
    simp
  have hψstrict0 : HasStrictFDerivAt ψ (0 : ℝ →L[ℝ] ℝ) exactRoot.t := by
    simpa [hLinl] using hψstrict
  have hψ : HasStrictDerivAt ψ 0 exactRoot.t := by
    exact hψstrict0.hasStrictDerivAt
  have hψtend := hstrict.tendsto_implicitFunctionOfProdDomain hInvertible
  have hψcont := hψ.hasDerivAt.continuousAt.tendsto
  have hψval : ψ exactRoot.t = exactRoot.R := tendsto_nhds_unique hψcont hψtend
  have hevent := hstrict.eventually_apply_implicitFunctionOfProdDomain hInvertible
  refine ⟨ψ,hψval,hψ,?_⟩
  filter_upwards [hevent] with t ht
  calc
    F t (ψ t) = rootCurveFunction (t,ψ t) := rfl
    _ = rootCurveFunction p := ht
    _ = 0 := hrootF

theorem rootCurve_box_eventually (ψ : ℝ → ℝ)
    (hψval : ψ exactRoot.t = exactRoot.R)
    (hψ : HasStrictDerivAt ψ 0 exactRoot.t) :
    ∀ᶠ t in 𝓝 exactRoot.t, InRootBox t (ψ t) := by
  have hi := exactRoot_interior
  have htmem : Set.Ioo ((tCenter-boxRadius : ℚ) : ℝ)
      ((tCenter+boxRadius : ℚ) : ℝ) ∈ 𝓝 exactRoot.t :=
    Ioo_mem_nhds hi.1 hi.2.1
  have hRmem : Set.Ioo ((RCenter-boxRadius : ℚ) : ℝ)
      ((RCenter+boxRadius : ℚ) : ℝ) ∈ 𝓝 exactRoot.R :=
    Ioo_mem_nhds hi.2.2.1 hi.2.2.2
  have hψmem : Set.Ioo ((RCenter-boxRadius : ℚ) : ℝ)
      ((RCenter+boxRadius : ℚ) : ℝ) ∈ 𝓝 (ψ exactRoot.t) := by
    simpa [hψval] using hRmem
  have hψevent := hψ.hasDerivAt.continuousAt.preimage_mem_nhds hψmem
  filter_upwards [htmem,hψevent] with t ht hR
  exact ⟨le_of_lt ht.1,le_of_lt ht.2,le_of_lt hR.1,le_of_lt hR.2⟩

theorem chartParameters_differentiableAt (h : Root.RootFiniteFacts) :
    DifferentiableAt ℝ chartParameters (exactRoot.t,exactRoot.R) := by
  obtain ⟨hS, hH, hB, hC, hF, hG, hQ⟩ := chart_contDiffAt h
  have hS' := hS.differentiableAt (by norm_num)
  have hH' := hH.differentiableAt (by norm_num)
  have hB' := hB.differentiableAt (by norm_num)
  have hC' := hC.differentiableAt (by norm_num)
  have hF' := hF.differentiableAt (by norm_num)
  have hG' := hG.differentiableAt (by norm_num)
  have hQ' := hQ.differentiableAt (by norm_num)
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i <;> simp [chartParameters] <;> fun_prop

/-- The multiplier-weighted sum of the eight orbit constraints. -/
def lagrangian (z : Root.StressModel.Parameters) : ℝ :=
  ∑ k : Fin 8, Root.StressModel.multipliers k * Root.StressModel.orbitSum k z

theorem chart_lagrangian_zero (p : Point) (hp : InRootBox p.1 p.2)
    (hF : F p.1 p.2 = 0) : lagrangian (chartParameters p) = 0 := by
  simp [lagrangian, chart_orbitSum_zero p hp hF]

private theorem differentiableAt_circum {a b c : Root.StressModel.Parameters → Point} {z : Root.StressModel.Parameters}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z)
    (hc : DifferentiableAt ℝ c z)
    (hdet : 2 * cross (vsub (b z) (a z)) (vsub (c z) (a z)) ≠ 0) :
    DifferentiableAt ℝ (fun p => Root.StressModel.circum (a p) (b p) (c p)) z := by
  unfold Root.StressModel.circum
  dsimp only
  unfold cross sqNorm vsub at *
  fun_prop (disch := assumption)

private theorem differentiableAt_boundary {a b : Root.StressModel.Parameters → Point} {R : Root.StressModel.Parameters → ℝ}
    {z : Root.StressModel.Parameters} (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z)
    (hR : DifferentiableAt ℝ R z)
    (hnorm : sqNorm (vsub (b z) (a z)) ≠ 0)
    (hrad : ((R z)^2 - sqNorm (vsmul
      (((sqNorm (b z) - sqNorm (a z))/2) / sqNorm (vsub (b z) (a z)))
      (vsub (b z) (a z)))) / sqNorm (vsub (b z) (a z)) ≠ 0) :
    DifferentiableAt ℝ (fun p => Root.StressModel.boundary (a p) (b p) (R p)) z := by
  unfold Root.StressModel.boundary
  dsimp only
  unfold sqNorm vsub vsmul at *
  fun_prop (disch := first | assumption | norm_num)

lemma stressBoundary_differentiableAt (i : Fin 12) :
    DifferentiableAt ℝ (fun z => Root.StressModel.boundary
      (Root.StressModel.centers z (pairFirst i)) (Root.StressModel.centers z (pairSecond i)) (z 8))
      (chartParameters (exactRoot.t,exactRoot.R)) := by
  let p : Point := (exactRoot.t,exactRoot.R)
  have hor := chart_pair_orientation p exactRoot.inBox i
  have hseg : vsub (chartCenter p (pairSecond i)) (chartCenter p (pairFirst i)) ≠ (0,0) := by
    intro hz
    rw [hz] at hor
    simp [cross] at hor
  have hnorm : sqNorm (vsub (chartCenter p (pairSecond i))
      (chartCenter p (pairFirst i))) ≠ 0 :=
    ne_of_gt (sqNorm_pos _ hseg)
  have hh := chart_boundary_height_pos p exactRoot.inBox exactRoot.stationary.1 i
  have hrad : 0 <
      (p.2^2-sqNorm (vsmul
        (((sqNorm (chartCenter p (pairSecond i))-sqNorm (chartCenter p (pairFirst i)))/2)/
          sqNorm (vsub (chartCenter p (pairSecond i)) (chartCenter p (pairFirst i))))
        (vsub (chartCenter p (pairSecond i)) (chartCenter p (pairFirst i))))) /
      sqNorm (vsub (chartCenter p (pairSecond i)) (chartCenter p (pairFirst i))) :=
    Real.sqrt_pos.mp hh
  have hnorm' : sqNorm (vsub (Root.StressModel.centers (chartParameters p) (pairSecond i))
      (Root.StressModel.centers (chartParameters p) (pairFirst i))) ≠ 0 := by
    simpa [chartCenter] using hnorm
  let aa : Point := Root.StressModel.centers (chartParameters p) (pairFirst i)
  let bb : Point := Root.StressModel.centers (chartParameters p) (pairSecond i)
  let nn : Point := vsub bb aa
  let foot : Point := vsmul (((sqNorm bb-sqNorm aa)/2)/sqNorm nn) nn
  have hrad' : 0 < ((chartParameters p 8)^2-sqNorm foot)/sqNorm nn := by
    simpa [aa,bb,nn,foot,chartCenter,chartParameters,p] using hrad
  exact differentiableAt_boundary (stress_centers_differentiableAt _ _)
    (stress_centers_differentiableAt _ _) (by fun_prop) hnorm' (ne_of_gt hrad')

lemma stressCircum_differentiableAt (i : Fin 10) :
    DifferentiableAt ℝ (fun z => Root.StressModel.circum
      (Root.StressModel.centers z (tripleFirst i))
      (Root.StressModel.centers z (tripleSecond i))
      (Root.StressModel.centers z (tripleThird i)))
      (chartParameters (exactRoot.t,exactRoot.R)) := by
  let p : Point := (exactRoot.t,exactRoot.R)
  have hdet : cross (vsub (chartCenter p (tripleSecond i))
      (chartCenter p (tripleFirst i)))
      (vsub (chartCenter p (tripleThird i))
        (chartCenter p (tripleFirst i))) ≠ 0 :=
    chart_triple_det_ne p exactRoot.inBox i
  have hdet' : 2*cross
      (vsub (Root.StressModel.centers (chartParameters p) (tripleSecond i))
        (Root.StressModel.centers (chartParameters p) (tripleFirst i)))
      (vsub (Root.StressModel.centers (chartParameters p) (tripleThird i))
        (Root.StressModel.centers (chartParameters p) (tripleFirst i))) ≠ 0 := by
    simpa [chartCenter] using mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hdet
  exact differentiableAt_circum (stress_centers_differentiableAt _ _)
    (stress_centers_differentiableAt _ _) (stress_centers_differentiableAt _ _) hdet'

lemma triple_index_first (i : Fin 10) :
    (⟨(Lower.Candidate.Input.movingTriples i).1 % 16,
      Nat.mod_lt _ (by decide)⟩ : Fin 16) = tripleFirst i := by
  apply Fin.ext
  dsimp [tripleFirst]
  exact Nat.mod_eq_of_lt (tripleFirst i).isLt

lemma triple_index_second (i : Fin 10) :
    (⟨(Lower.Candidate.Input.movingTriples i).2.1 % 16,
      Nat.mod_lt _ (by decide)⟩ : Fin 16) = tripleSecond i := by
  apply Fin.ext
  dsimp [tripleSecond]
  exact Nat.mod_eq_of_lt (tripleSecond i).isLt

lemma triple_index_third (i : Fin 10) :
    (⟨(Lower.Candidate.Input.movingTriples i).2.2 % 16,
      Nat.mod_lt _ (by decide)⟩ : Fin 16) = tripleThird i := by
  apply Fin.ext
  dsimp [tripleThird]
  exact Nat.mod_eq_of_lt (tripleThird i).isLt

lemma pair_index_first (i : Fin 12) :
    (⟨(Lower.Candidate.Input.movingPairs i).1 % 16,
      Nat.mod_lt _ (by decide)⟩ : Fin 16) = pairFirst i := by
  apply Fin.ext
  dsimp [pairFirst]
  exact Nat.mod_eq_of_lt (pairFirst i).isLt

lemma pair_index_second (i : Fin 12) :
    (⟨(Lower.Candidate.Input.movingPairs i).2 % 16,
      Nat.mod_lt _ (by decide)⟩ : Fin 16) = pairSecond i := by
  apply Fin.ext
  dsimp [pairSecond]
  exact Nat.mod_eq_of_lt (pairSecond i).isLt

lemma face_constraint_eq (z : Root.StressModel.Parameters) (j : Fin 10) :
    Root.StressModel.constraint z ⟨j.val, by omega⟩ =
      sqDist (Root.StressModel.circum (Root.StressModel.centers z (tripleFirst j))
        (Root.StressModel.centers z (tripleSecond j)) (Root.StressModel.centers z (tripleThird j)))
        (Root.StressModel.centers z (tripleFirst j))-1 := by
  have hj : (↑j : ℕ) < 10 := j.isLt
  have hji : (⟨j.val,hj⟩ : Fin 10) = j := Fin.ext rfl
  simp only [Root.StressModel.constraint, dite_eq_left hj]
  rw [hji, triple_index_first j, triple_index_second j, triple_index_third j]

lemma pair_constraint_eq (z : Root.StressModel.Parameters) (j : Fin 12) :
    Root.StressModel.constraint z ⟨10+j.val, by omega⟩ =
      sqDist (Root.StressModel.boundary (Root.StressModel.centers z (pairFirst j))
        (Root.StressModel.centers z (pairSecond j)) (z 8))
        (Root.StressModel.centers z (pairFirst j))-1 := by
  have hnot : ¬ (10+j.val < 10) := by omega
  have hji : (⟨(10+j.val)-10, by omega⟩ : Fin 12) = j := by
    apply Fin.ext
    simp
  simp only [Root.StressModel.constraint, dite_eq_right hnot]
  rw [hji, pair_index_first j, pair_index_second j]

private theorem differentiableAt_sqDist_sub_one
    {a b : Root.StressModel.Parameters → Point} {z : Root.StressModel.Parameters}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    DifferentiableAt ℝ (fun p => sqDist (a p) (b p) - 1) z := by
  unfold sqDist
  fun_prop

theorem lagrangian_and_orbitSums_differentiable_at_root
    (_h : Root.RootFiniteFacts) :
    DifferentiableAt ℝ lagrangian Root.StressModel.parameters ∧
      (∀ k : Fin 8, DifferentiableAt ℝ (fun z => Root.StressModel.orbitSum k z)
        Root.StressModel.parameters) := by
  rw [← chartParameters_exactRoot]
  have hfaceConstraint : ∀ j : Fin 10,
      DifferentiableAt ℝ
        (fun z => Root.StressModel.constraint z ⟨j.val, by omega⟩)
        (chartParameters (exactRoot.t,exactRoot.R)) := by
    intro j
    simp only [face_constraint_eq]
    exact differentiableAt_sqDist_sub_one (stressCircum_differentiableAt j)
      (stress_centers_differentiableAt (tripleFirst j) _)
  have hpairConstraint : ∀ j : Fin 12,
      DifferentiableAt ℝ
        (fun z => Root.StressModel.constraint z ⟨10+j.val, by omega⟩)
        (chartParameters (exactRoot.t,exactRoot.R)) := by
    intro j
    simp only [pair_constraint_eq]
    exact differentiableAt_sqDist_sub_one (stressBoundary_differentiableAt j)
      (stress_centers_differentiableAt (pairFirst j) _)
  have hconstraint : ∀ i : Fin 22,
      DifferentiableAt ℝ (fun z => Root.StressModel.constraint z i)
        (chartParameters (exactRoot.t,exactRoot.R)) := by
    intro i
    by_cases hi : i.val < 10
    · have hj : (⟨i.val,hi⟩ : Fin 10).val = i.val := rfl
      simpa [Root.StressModel.constraint, hi, hj] using hfaceConstraint ⟨i.val,hi⟩
    · have hj : 10 + (i.val-10) = i.val := by omega
      simpa [Root.StressModel.constraint, hi, hj] using
        hpairConstraint ⟨i.val-10, by omega⟩
  have horbit : ∀ k : Fin 8,
      DifferentiableAt ℝ (fun z => Root.StressModel.orbitSum k z)
        (chartParameters (exactRoot.t,exactRoot.R)) := by
    intro k
    unfold Root.StressModel.orbitSum
    apply DifferentiableAt.fun_sum
    intro i hi
    by_cases heq : Lower.Candidate.Input.movingOrbits i = k
    · simp [heq]
      exact hconstraint i
    · simp [heq]
  have hlag : DifferentiableAt ℝ lagrangian Root.StressModel.parameters := by
    unfold lagrangian
    apply DifferentiableAt.fun_sum
    intro k hk
    exact (horbit k).const_mul _
  exact ⟨hlag, horbit⟩

theorem lagrangian_differentiable_at_root (h : Root.RootFiniteFacts) :
    DifferentiableAt ℝ lagrangian Root.StressModel.parameters :=
  (lagrangian_and_orbitSums_differentiable_at_root h).1

theorem orbitSums_differentiable_at_root (h : Root.RootFiniteFacts)
    (k : Fin 8) :
    DifferentiableAt ℝ (fun z => Root.StressModel.orbitSum k z) Root.StressModel.parameters :=
  (lagrangian_and_orbitSums_differentiable_at_root h).2 k

theorem multiplier_stationarity_row (h : Root.RootFiniteFacts)
    (i : Fin 8) :
    ∑ k : Fin 8,
      Root.StressModel.orbitPartial ⟨i.val + 1, by omega⟩ k *
        Root.StressModel.multipliers k = Root.StressModel.radiusCoordinate i := by
  have hm := Root.root_multiplier_equation h
  have hr := congrFun hm i
  simpa [Root.StressModel.stationarityMatrix, Matrix.mulVec, dotProduct] using hr

theorem lagrangian_partial (i : Fin 9)
    (hdiff : ∀ k : Fin 8,
      DifferentiableAt ℝ
        (fun x => Root.StressModel.orbitSum k
          (Function.update Root.StressModel.parameters i x))
        (Root.StressModel.parameters i)) :
    deriv (fun x => lagrangian
      (Function.update Root.StressModel.parameters i x)) (Root.StressModel.parameters i) =
      ∑ k : Fin 8,
        Root.StressModel.orbitPartial i k * Root.StressModel.multipliers k := by
  unfold lagrangian Root.StressModel.orbitPartial
  rw [deriv_fun_sum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [deriv_const_mul_field]
    ring
  · intro k hk
    exact (hdiff k).const_mul _



theorem update_hasDerivAt (z : Root.StressModel.Parameters) (i : Fin 9) :
    HasDerivAt (fun x => Function.update z i x) (Pi.single i (1 : ℝ)) (z i) := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases hij : j = i
  · subst j
    simpa [Function.update_self, Pi.single_eq_same] using (hasDerivAt_id' (z i))
  · simpa [Function.update_of_ne hij, Pi.single_eq_of_ne hij] using
      (hasDerivAt_const (z i) (z j))

theorem clm_pi_sum (A : Root.StressModel.Parameters →L[ℝ] ℝ)
    (z : Root.StressModel.Parameters) :
    A z = ∑ i : Fin 9, z i * A (Pi.single i (1 : ℝ)) := by
  have hz : z = ∑ i : Fin 9, Pi.single i (z i) := by
    funext j
    simp
  rw [hz]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show Pi.single i (z i) = z i • Pi.single i (1 : ℝ) by
    ext j
    by_cases hji : j = i <;> simp [hji]]
  simp [map_smul, smul_eq_mul]

theorem fderiv_update_eq_deriv {f : Root.StressModel.Parameters → ℝ}
    {A : Root.StressModel.Parameters →L[ℝ] ℝ} {z : Root.StressModel.Parameters}
    (hf : HasFDerivAt f A z) (i : Fin 9) :
    A (Pi.single i (1 : ℝ)) =
      deriv (fun x => f (Function.update z i x)) (z i) := by
  have hu := update_hasDerivAt z i
  have hz : Function.update z i (z i) = z := Function.update_eq_self i z
  rw [← hz] at hf
  have hc := hf.comp_hasDerivAt (z i) hu
  simpa [Function.comp_def] using hc.deriv.symm

theorem lagrangian_coordinate_partial (h : Root.RootFiniteFacts)
    (i : Fin 8) :
    deriv (fun x => lagrangian
      (Function.update Root.StressModel.parameters ⟨i.val+1, by omega⟩ x))
      (Root.StressModel.parameters ⟨i.val+1, by omega⟩) =
        Root.StressModel.radiusCoordinate i := by
  let j : Fin 9 := ⟨i.val+1, by omega⟩
  have hu := update_hasDerivAt Root.StressModel.parameters j
  have hdiff : ∀ k : Fin 8,
      DifferentiableAt ℝ
        (fun x => Root.StressModel.orbitSum k (Function.update Root.StressModel.parameters j x))
        (Root.StressModel.parameters j) := by
    intro k
    have hupd : Function.update Root.StressModel.parameters j
        (Root.StressModel.parameters j) = Root.StressModel.parameters :=
      Function.update_eq_self j Root.StressModel.parameters
    have hOrbit := orbitSums_differentiable_at_root h k
    rw [← hupd] at hOrbit
    exact hOrbit.comp (Root.StressModel.parameters j) hu.differentiableAt
  rw [lagrangian_partial j hdiff]
  exact multiplier_stationarity_row h i

theorem lagrangian_s_partial (h : Root.RootFiniteFacts) :
    (fderiv ℝ lagrangian Root.StressModel.parameters)
      (Pi.single (0 : Fin 9) (1 : ℝ)) = 0 := by
  obtain ⟨ψ,hψval,hψ,hFev⟩ := root_curve_exists h
  let p : Point := (exactRoot.t,exactRoot.R)
  let d : Root.StressModel.Parameters := fderiv ℝ chartParameters p (1,0)
  have hline : HasDerivAt (fun t => (t,ψ t)) (1,0) exactRoot.t := by
    exact HasDerivAt.prodMk (hasDerivAt_id' exactRoot.t) hψ.hasDerivAt
  have hchartF : HasFDerivAt chartParameters
      (fderiv ℝ chartParameters p) p :=
    (chartParameters_differentiableAt h).hasFDerivAt
  have hpoint : p = (fun t => (t,ψ t)) exactRoot.t := by
    dsimp [p]
    simp [hψval]
  have hchartCurve : HasDerivAt (fun t => chartParameters (t,ψ t)) d exactRoot.t := by
    simpa [d, Function.comp_def] using
      hchartF.comp_hasDerivAt_of_eq exactRoot.t hline hpoint
  have hparams : Root.StressModel.parameters = chartParameters (exactRoot.t,ψ exactRoot.t) := by
    rw [← chartParameters_exactRoot, hψval]
  let A : Root.StressModel.Parameters →L[ℝ] ℝ :=
    fderiv ℝ lagrangian Root.StressModel.parameters
  have hL : HasFDerivAt lagrangian A Root.StressModel.parameters := by
    simpa [A] using (lagrangian_differentiable_at_root h).hasFDerivAt
  let φ : ℝ → ℝ := fun t => lagrangian (chartParameters (t,ψ t))
  have hchain : HasDerivAt φ (A d) exactRoot.t := by
    simpa [φ, A, Function.comp_def] using
      hL.comp_hasDerivAt_of_eq exactRoot.t hchartCurve hparams
  have hbox := rootCurve_box_eventually ψ hψval hψ
  have hzero : φ =ᶠ[𝓝 exactRoot.t] (fun _ => (0:ℝ)) := by
    filter_upwards [hbox,hFev] with t hb hf
    exact chart_lagrangian_zero (t,ψ t) (by simpa using hb) hf
  have hconst : HasDerivAt (fun _ : ℝ => (0:ℝ)) (A d) exactRoot.t :=
    hchain.congr_of_eventuallyEq hzero.symm
  have hzeroD : HasDerivAt (fun _ : ℝ => (0:ℝ)) (0:ℝ) exactRoot.t :=
    hasDerivAt_const exactRoot.t (0:ℝ)
  have hAd : A d = 0 := hconst.unique hzeroD
  have hcoord0 := (hasDerivAt_pi.mp hchartCurve) (⟨0,by decide⟩ : Fin 9)
  have hcoord0' : HasDerivAt (fun t => s t) (d ⟨0,by decide⟩) exactRoot.t := by
    simpa [chartParameters] using hcoord0
  have hslope : deriv s exactRoot.t =
      (-4*exactRoot.t)/(1+exactRoot.t^2)^2 := by
    unfold s
    let t := exactRoot.t
    have hc : DifferentiableAt ℝ (fun _ : ℝ => (1:ℝ)) t := differentiableAt_const 1
    have hx : DifferentiableAt ℝ (fun x : ℝ => x^2) t := differentiableAt_id.pow 2
    have hnum : deriv (fun x : ℝ => 1-x^2) t = -2*t := by
      change deriv ((fun _ : ℝ => (1:ℝ)) - fun x : ℝ => x^2) t = _
      rw [deriv_sub hc hx]
      simp
    have hden : deriv (fun x : ℝ => 1+x^2) t = 2*t := by
      change deriv ((fun _ : ℝ => (1:ℝ)) + fun x : ℝ => x^2) t = _
      rw [deriv_add hc hx]
      simp
    have hden0 : (1+t^2) ≠ 0 := by positivity
    have hnumD : DifferentiableAt ℝ (fun x : ℝ => 1-x^2) t := by fun_prop
    have hdenD : DifferentiableAt ℝ (fun x : ℝ => 1+x^2) t := by fun_prop
    change deriv ((fun x : ℝ => 1-x^2) / (fun x => 1+x^2)) t = _
    rw [deriv_div hnumD hdenD hden0, hnum, hden]
    ring
  have hd0 : d ⟨0,by decide⟩ = (-4*exactRoot.t)/(1+exactRoot.t^2)^2 := by
    calc
      d ⟨0,by decide⟩ = deriv (fun t => s t) exactRoot.t := by
        simpa using hcoord0'.deriv.symm
      _ = _ := hslope
  have hcoord8 := (hasDerivAt_pi.mp hchartCurve) (⟨8,by decide⟩ : Fin 9)
  have hcoord8' : HasDerivAt ψ (d ⟨8,by decide⟩) exactRoot.t := by
    simpa [chartParameters] using hcoord8
  have hd8 : d ⟨8,by decide⟩ = 0 := hcoord8'.unique hψ.hasDerivAt
  have hgrad : ∀ i : Fin 8,
      A (Pi.single i.succ (1:ℝ)) = Root.StressModel.radiusCoordinate i := by
    intro i
    rw [fderiv_update_eq_deriv hL i.succ]
    exact lagrangian_coordinate_partial h i
  have htail : (∑ i : Fin 8, d i.succ * A (Pi.single i.succ (1:ℝ))) =
      d ⟨8,by decide⟩ := by
    simp_rw [hgrad]
    simp [Root.StressModel.radiusCoordinate, Fin.sum_univ_succ]
  have hsum : A d =
      d ⟨0,by decide⟩ * A (Pi.single (0:Fin 9) (1:ℝ)) + d ⟨8,by decide⟩ := by
    rw [clm_pi_sum A d, Fin.sum_univ_succ, htail]
    simp
  have hprod : d ⟨0,by decide⟩ * A (Pi.single (0:Fin 9) (1:ℝ)) = 0 := by
    rw [hsum,hd8] at hAd
    simpa using hAd
  have ht : 0 < exactRoot.t := exactRoot_box_bounds.1
  have hslope_ne : (-4*exactRoot.t)/(1+exactRoot.t^2)^2 ≠ 0 := by
    apply div_ne_zero
    · exact mul_ne_zero (by norm_num) (ne_of_gt ht)
    · positivity
  have hd0ne : d ⟨0,by decide⟩ ≠ 0 := by
    rw [hd0]
    exact hslope_ne
  exact (mul_eq_zero.mp hprod).resolve_left hd0ne

def scaleZ (u : ℝ) (z : Root.StressModel.Parameters) : Root.StressModel.Parameters := fun i => u*z i

lemma centers_scale (u : ℝ) (z : Root.StressModel.Parameters) (i : Fin 16) :
    Root.StressModel.centers (scaleZ u z) i = vsmul u (Root.StressModel.centers z i) := by
  fin_cases i <;> simp [Root.StressModel.centers, scaleZ, vsmul]

lemma circum_scale (u : ℝ) (a b c : Point) (hu : u ≠ 0)
    (hd : cross (vsub b a) (vsub c a) ≠ 0) :
    Root.StressModel.circum (vsmul u a) (vsmul u b) (vsmul u c) =
      vsmul u (Root.StressModel.circum a b c) := by
  have hd2 : 2*cross (vsub b a) (vsub c a) ≠ 0 :=
    mul_ne_zero (by norm_num) hd
  have hcross : cross (vsub (vsmul u b) (vsmul u a))
      (vsub (vsmul u c) (vsmul u a)) = u^2*cross (vsub b a) (vsub c a) := by
    simp [vsmul, vsub, cross]
    ring
  have hdu : 2*cross (vsub (vsmul u b) (vsmul u a))
      (vsub (vsmul u c) (vsmul u a)) ≠ 0 := by
    rw [hcross]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hu) hd)
  apply Prod.ext <;>
    simp [Root.StressModel.circum, vsmul, vsub, cross, sqNorm] <;>
    field_simp [hd2, hdu]

lemma boundary_scale (u : ℝ) (a b : Point) (R : ℝ) (hu : u ≠ 0) :
    Root.StressModel.boundary (vsmul u a) (vsmul u b) (u*R) =
      vsmul u (Root.StressModel.boundary a b R) := by
  apply Prod.ext <;>
    simp [Root.StressModel.boundary, vsmul, vsub, sqNorm] <;>
    field_simp [hu]

lemma face_sqdist_scale (u : ℝ) (z : Root.StressModel.Parameters) (a b c : Fin 16)
    (hu : u ≠ 0)
    (hd : cross (vsub (Root.StressModel.centers z b) (Root.StressModel.centers z a))
      (vsub (Root.StressModel.centers z c) (Root.StressModel.centers z a)) ≠ 0) :
    sqDist (Root.StressModel.circum (Root.StressModel.centers (scaleZ u z) a)
      (Root.StressModel.centers (scaleZ u z) b) (Root.StressModel.centers (scaleZ u z) c))
      (Root.StressModel.centers (scaleZ u z) a) =
    u^2 * sqDist (Root.StressModel.circum (Root.StressModel.centers z a)
      (Root.StressModel.centers z b) (Root.StressModel.centers z c)) (Root.StressModel.centers z a) := by
  simp_rw [centers_scale]
  rw [circum_scale u _ _ _ hu hd, sqDist_scale]

lemma pair_sqdist_scale (u : ℝ) (z : Root.StressModel.Parameters) (a b : Fin 16)
    (hu : u ≠ 0) :
    sqDist (Root.StressModel.boundary (Root.StressModel.centers (scaleZ u z) a)
      (Root.StressModel.centers (scaleZ u z) b) ((scaleZ u z) 8))
      (Root.StressModel.centers (scaleZ u z) a) =
    u^2*sqDist (Root.StressModel.boundary (Root.StressModel.centers z a)
      (Root.StressModel.centers z b) (z 8)) (Root.StressModel.centers z a) := by
  simp_rw [centers_scale]
  have hR : (scaleZ u z) 8 = u*z 8 := rfl
  rw [hR, boundary_scale u _ _ _ hu, sqDist_scale]

lemma face_constraint_scale (u : ℝ) (z : Root.StressModel.Parameters) (j : Fin 10)
    (hu : u ≠ 0)
    (hd : cross (vsub (Root.StressModel.centers z (tripleSecond j))
      (Root.StressModel.centers z (tripleFirst j)))
      (vsub (Root.StressModel.centers z (tripleThird j))
        (Root.StressModel.centers z (tripleFirst j))) ≠ 0) :
    Root.StressModel.constraint (scaleZ u z) ⟨j.val, by omega⟩ + 1 =
      u^2*(Root.StressModel.constraint z ⟨j.val, by omega⟩ + 1) := by
  rw [face_constraint_eq, face_constraint_eq]
  have hs := face_sqdist_scale u z (tripleFirst j) (tripleSecond j)
    (tripleThird j) hu hd
  linarith

lemma pair_constraint_scale (u : ℝ) (z : Root.StressModel.Parameters) (j : Fin 12)
    (hu : u ≠ 0) :
    Root.StressModel.constraint (scaleZ u z) ⟨10+j.val, by omega⟩ + 1 =
      u^2*(Root.StressModel.constraint z ⟨10+j.val, by omega⟩ + 1) := by
  rw [pair_constraint_eq, pair_constraint_eq]
  have hs := pair_sqdist_scale u z (pairFirst j) (pairSecond j) hu
  linarith

lemma root_constraint_scale (u : ℝ) (hu : u ≠ 0) :
    ∀ i : Fin 22,
      Root.StressModel.constraint (scaleZ u Root.StressModel.parameters) i + 1 =
        u^2*(Root.StressModel.constraint Root.StressModel.parameters i + 1) := by
  have hdet : ∀ j : Fin 10,
      cross (vsub (Root.StressModel.centers Root.StressModel.parameters (tripleSecond j))
        (Root.StressModel.centers Root.StressModel.parameters (tripleFirst j)))
      (vsub (Root.StressModel.centers Root.StressModel.parameters (tripleThird j))
        (Root.StressModel.centers Root.StressModel.parameters (tripleFirst j))) ≠ 0 := by
    intro j
    simpa [chartCenter, chartParameters_exactRoot] using
      chart_triple_det_ne (exactRoot.t,exactRoot.R) exactRoot.inBox j
  intro i
  by_cases hi : i.val < 10
  · let j : Fin 10 := ⟨i.val,hi⟩
    have hij : (⟨j.val, by omega⟩ : Fin 22) = i := by apply Fin.ext; rfl
    rw [← hij]
    exact face_constraint_scale u Root.StressModel.parameters j hu (hdet j)
  · let j : Fin 12 := ⟨i.val-10, by omega⟩
    have hij : (⟨10+j.val, by omega⟩ : Fin 22) = i := by
      apply Fin.ext
      simp [j]
      omega
    rw [← hij]
    exact pair_constraint_scale u Root.StressModel.parameters j hu

theorem lagrangian_scale_root (u : ℝ) (hu : u ≠ 0) :
    lagrangian (scaleZ u Root.StressModel.parameters) =
      (u^2-1) * (∑ i : Fin 22,
        Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits i)) := by
  have hzero : ∀ i : Fin 22, Root.StressModel.constraint Root.StressModel.parameters i = 0 := by
    intro i
    have hc := chart_constraint_zero (exactRoot.t,exactRoot.R)
      exactRoot.inBox exactRoot.stationary.1 i
    simpa [chartParameters_exactRoot] using hc
  have hcs : ∀ i : Fin 22,
      Root.StressModel.constraint (scaleZ u Root.StressModel.parameters) i = u^2-1 := by
    intro i
    have hs := root_constraint_scale u hu i
    rw [hzero i] at hs
    linarith
  unfold lagrangian Root.StressModel.orbitSum
  calc
    _ = ∑ k : Fin 8, Root.StressModel.multipliers k * ∑ i : Fin 22,
          if Lower.Candidate.Input.movingOrbits i = k then (u^2-1) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      by_cases heq : Lower.Candidate.Input.movingOrbits i = k <;> simp [heq, hcs i]
    _ = ∑ i : Fin 22, ∑ k : Fin 8,
          Root.StressModel.multipliers k *
            (if Lower.Candidate.Input.movingOrbits i = k then (u^2-1) else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ i : Fin 22,
          Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits i)*(u^2-1) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [mul_comm]
    _ = (u^2-1) * (∑ i : Fin 22,
          Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits i)) := by
      rw [← Finset.sum_mul]
      ring

theorem lagrangian_fderiv_parameter_value (h : Root.RootFiniteFacts) :
    (fderiv ℝ lagrangian Root.StressModel.parameters) Root.StressModel.parameters =
      Root.StressModel.parameters 8 := by
  let A : Root.StressModel.Parameters →L[ℝ] ℝ :=
    fderiv ℝ lagrangian Root.StressModel.parameters
  have hL : HasFDerivAt lagrangian A Root.StressModel.parameters := by
    simpa [A] using (lagrangian_differentiable_at_root h).hasFDerivAt
  have hgrad : ∀ i : Fin 8,
      A (Pi.single i.succ (1:ℝ)) = Root.StressModel.radiusCoordinate i := by
    intro i
    rw [fderiv_update_eq_deriv hL i.succ]
    exact lagrangian_coordinate_partial h i
  have hs : A (Pi.single (0:Fin 9) (1:ℝ)) = 0 := lagrangian_s_partial h
  have htail : (∑ i : Fin 8, Root.StressModel.parameters i.succ *
      A (Pi.single i.succ (1:ℝ))) = Root.StressModel.parameters 8 := by
    simp_rw [hgrad]
    simp [Root.StressModel.radiusCoordinate, Fin.sum_univ_succ]
  have hsum : A Root.StressModel.parameters =
      Root.StressModel.parameters 0 * A (Pi.single (0:Fin 9) (1:ℝ)) +
        ∑ i : Fin 8, Root.StressModel.parameters i.succ * A (Pi.single i.succ (1:ℝ)) := by
    rw [clm_pi_sum A Root.StressModel.parameters, Fin.sum_univ_succ]
  calc
    A Root.StressModel.parameters = _ := hsum
    _ = Root.StressModel.parameters 8 := by rw [hs, htail]; ring

theorem lagrangian_scale_derivative (h : Root.RootFiniteFacts) :
    2 * (∑ i : Fin 22, Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits i)) =
      exactRoot.R := by
  let z := Root.StressModel.parameters
  let A : Root.StressModel.Parameters →L[ℝ] ℝ := fderiv ℝ lagrangian z
  have hL : HasFDerivAt lagrangian A z := by
    simpa [A,z] using (lagrangian_differentiable_at_root h).hasFDerivAt
  have hscale : HasDerivAt (fun u => scaleZ u z) z (1:ℝ) := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa [scaleZ, z] using (hasDerivAt_id' (1:ℝ)).mul_const (z i)
  have hAt : z = scaleZ 1 z := by
    funext i
    simp [scaleZ]
  let φ : ℝ → ℝ := fun u => lagrangian (scaleZ u z)
  have hchain : HasDerivAt φ (A z) 1 := by
    simpa [φ,A,z,Function.comp_def] using
      hL.comp_hasDerivAt_of_eq 1 hscale hAt
  let M : ℝ := ∑ i : Fin 22,
      Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits i)
  have hpolyDiff : DifferentiableAt ℝ (fun u : ℝ => (u^2-1)*M) 1 := by fun_prop
  have hpolyDeriv : deriv (fun u : ℝ => (u^2-1)*M) 1 = 2*M := by simp
  have hpoly : HasDerivAt (fun u : ℝ => (u^2-1)*M) (2*M) 1 :=
    hpolyDiff.hasDerivAt.congr_deriv hpolyDeriv
  have hIoo : Set.Ioo (0:ℝ) 2 ∈ 𝓝 (1:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hevent : φ =ᶠ[𝓝 (1:ℝ)] (fun u => (u^2-1)*M) := by
    filter_upwards [hIoo] with u hu
    have hsc := lagrangian_scale_root u (ne_of_gt hu.1)
    simpa [φ,M,z] using hsc
  have hpolyOnPhi : HasDerivAt φ (2*M) 1 := hpoly.congr_of_eventuallyEq hevent
  have hAeq : A z = 2*M := hchain.unique hpolyOnPhi
  have hparam := lagrangian_fderiv_parameter_value h
  have htotal : 2*M = exactRoot.R := by
    calc
      2*M = A z := hAeq.symm
      _ = Root.StressModel.parameters 8 := by simpa [z] using hparam
      _ = exactRoot.R := by simp [Root.StressModel.parameters]
  simpa [M] using htotal

theorem multiplier_orbit_count :
    (∑ i : Fin 22, Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits i)) =
      (∑ i : Fin 12, Root.StressModel.multipliers (Lower.Candidate.Input.boundaryOrbits i)) +
      ∑ i : Fin 10, Root.StressModel.multipliers (Lower.Candidate.Input.faceOrbits i) := by
  simp [Fin.sum_univ_succ, Lower.Candidate.Input.movingOrbits,
    Lower.Candidate.Input.boundaryOrbits, Lower.Candidate.Input.faceOrbits]
  ring_nf

theorem root_balance_multiplier_sum (h : Root.RootFiniteFacts) :
    2*radius *
      ((∑ i : Fin 12, Root.StressModel.multipliers (Lower.Candidate.Input.boundaryOrbits i)) +
       ∑ i : Fin 10, Root.StressModel.multipliers (Lower.Candidate.Input.faceOrbits i)) = 1 := by
  rw [← multiplier_orbit_count]
  have hR := lagrangian_scale_derivative h
  have hr : radius*exactRoot.R = 1 := by
    simpa only [radius, DiskCovering.N16.Root.radius] using exactRoot.radius_mul_R
  calc
    2*radius*(∑ i : Fin 22, Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits i)) =
        radius*(2*(∑ i : Fin 22, Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits i))) := by ring
    _ = radius*exactRoot.R := by rw [hR]
    _ = 1 := hr

private theorem rootBalance_sqDist_diff (q a b : Point) :
    sqDist q a - sqDist q b =
      2*dot (vsub q a) (vsub b a) - sqNorm (vsub b a) := by
  dsimp [sqDist, sqNorm, dot, vsub]
  ring

private theorem rootBalance_dot_vadd (x y n : Point) :
    dot (vadd x y) n = dot x n + dot y n := by
  dsimp [dot, vadd]
  ring

private theorem rootBalance_dot_vsmul (r : ℝ) (x n : Point) :
    dot (vsmul r x) n = r*dot x n := by
  dsimp [dot, vsmul]
  ring

private theorem rootBalance_dot_vsub (x y n : Point) :
    dot (vsub x y) n = dot x n-dot y n := by
  dsimp [dot, vsub]
  ring

/-- The circumcenter formula equalizes its three defining distances. -/
theorem circum_equidistant (a b c : Point)
    (hd : cross (vsub b a) (vsub c a) ≠ 0) :
    sqDist (Root.StressModel.circum a b c) a =
      sqDist (Root.StressModel.circum a b c) b ∧
    sqDist (Root.StressModel.circum a b c) a =
      sqDist (Root.StressModel.circum a b c) c := by
  let u := vsub b a
  let v := vsub c a
  let d := 2*cross u v
  let x := sqNorm u*v.2-u.2*sqNorm v
  let y := u.1*sqNorm v-sqNorm u*v.1
  let q := Root.StressModel.circum a b c
  have hd' : d ≠ 0 := by dsimp [d,u,v]; exact mul_ne_zero (by norm_num) hd
  have hqv : vsub q a = (x/d,y/d) := by
    apply Prod.ext <;> dsimp [q, Root.StressModel.circum, vsub, x, y, d, u, v] <;> ring
  have hu : dot (vsub q a) u = sqNorm u/2 := by
    rw [hqv]
    change (x/d)*u.1+(y/d)*u.2 = sqNorm u/2
    field_simp [hd']
    dsimp [x,y,d,cross,sqNorm]
    ring
  have hv : dot (vsub q a) v = sqNorm v/2 := by
    rw [hqv]
    change (x/d)*v.1+(y/d)*v.2 = sqNorm v/2
    field_simp [hd']
    dsimp [x,y,d,cross,sqNorm]
    ring
  constructor
  · have hh := rootBalance_sqDist_diff q a b
    rw [hu] at hh
    dsimp [u] at hh
    have heq : sqDist q a-sqDist q b=0 := by
      dsimp [sqNorm] at hh
      nlinarith [hh]
    exact sub_eq_zero.mp heq
  · have hh := rootBalance_sqDist_diff q a c
    rw [hv] at hh
    dsimp [v] at hh
    have heq : sqDist q a-sqDist q c=0 := by
      dsimp [sqNorm] at hh
      nlinarith [hh]
    exact sub_eq_zero.mp heq

/-- The boundary-circle formula equalizes its two center distances. -/
theorem boundary_equidistant (a b : Point) (R : ℝ)
    (hn : sqNorm (vsub b a) ≠ 0) :
    sqDist (Root.StressModel.boundary a b R) a =
      sqDist (Root.StressModel.boundary a b R) b := by
  let n := vsub b a
  let k := (sqNorm b-sqNorm a)/2
  let foot := vsmul (k/sqNorm n) n
  let perp : Point := (n.2,-n.1)
  let height := Real.sqrt ((R^2-sqNorm foot)/sqNorm n)
  have hdotSelf : dot n n = sqNorm n := by
    dsimp [dot, sqNorm]
    ring
  have hcancel : (k/sqNorm n)*sqNorm n = k := div_mul_cancel₀ k hn
  have hperp : dot perp n = 0 := by
    dsimp [perp, dot]
    ring
  have hform : Root.StressModel.boundary a b R =
      vadd (vsmul (k/sqNorm n) n) (vsmul height perp) := by
    change (foot.1+height*n.2,foot.2-height*n.1) =
      (foot.1+height*perp.1,foot.2+height*perp.2)
    apply Prod.ext <;> simp [perp]; ring
  have hdot : dot (Root.StressModel.boundary a b R) n = k := by
    calc
      dot (Root.StressModel.boundary a b R) n =
          dot (vsmul (k/sqNorm n) n) n + dot (vsmul height perp) n := by
            rw [hform, rootBalance_dot_vadd]
      _ = (k/sqNorm n)*dot n n + height*dot perp n := by
            simp only [rootBalance_dot_vsmul]
      _ = k := by rw [hdotSelf,hperp]; nlinarith [hcancel]
  have hnormdiff : sqNorm b-sqNorm a = 2*dot a n+sqNorm n := by
    dsimp [dot, sqNorm, n, vsub]
    ring
  have hdotSub : dot (vsub (Root.StressModel.boundary a b R) a) n =
      sqNorm n/2 := by
    rw [rootBalance_dot_vsub, hdot]
    dsimp [k]
    nlinarith [hnormdiff]
  have hh := rootBalance_sqDist_diff (Root.StressModel.boundary a b R) a b
  rw [hdotSub] at hh
  have heq : sqDist (Root.StressModel.boundary a b R) a-
      sqDist (Root.StressModel.boundary a b R) b=0 := by
    dsimp [sqNorm] at hh
    nlinarith [hh]
  exact sub_eq_zero.mp heq

def stressAnchorPair : Fin 12 → Fin 12 := ![2,3,4,5,6,7,8,9,10,11,0,1]
def stressFaceForWitness : Fin 10 → Fin 10 := ![8,3,7,4,9,5,6,2,0,1]
def stressTripleCoord (i : Fin 10) (k : Fin 3) : Fin 16 :=
  if k.val=0 then tripleFirst i else if k.val=1 then tripleSecond i else tripleThird i
def faceCandidateCoord (i : Fin 10) (k : Fin 3) : Fin 16 :=
  ⟨(if k.val=0 then (Lower.Candidate.Input.activeFaces i).1
    else if k.val=1 then (Lower.Candidate.Input.activeFaces i).2.1
    else (Lower.Candidate.Input.activeFaces i).2.2) % 16, by omega⟩
def faceVertexInStress : Fin 10 → Fin 3 → Fin 3 := ![
  ![1,2,0], ![2,1,0], ![1,2,0], ![2,0,1], ![1,2,0],
  ![2,1,0], ![2,1,0], ![2,1,0], ![2,1,0], ![1,2,0]]
theorem pair_first_candidate_binding (i : Fin 12) :
    Lower.Candidate.Input.centerOrder ⟨i.val, by omega⟩ = pairFirst (stressAnchorPair i) := by
  fin_cases i <;> decide
theorem pair_second_candidate_binding (i : Fin 12) :
    Lower.Candidate.Input.centerOrder ⟨(i.val+1)%12, by omega⟩ = pairSecond (stressAnchorPair i) := by
  fin_cases i <;> decide
theorem boundary_orbit_binding (i : Fin 12) :
    Lower.Candidate.Input.boundaryOrbits i =
      Lower.Candidate.Input.movingOrbits ⟨10+(stressAnchorPair i).val, by omega⟩ := by
  fin_cases i <;> decide
theorem face_orbit_binding (i : Fin 10) :
    Lower.Candidate.Input.faceOrbits i =
      Lower.Candidate.Input.movingOrbits ⟨(stressFaceForWitness i).val, by omega⟩ := by
  fin_cases i <;> decide
theorem face_center_binding (i : Fin 10) (k : Fin 3) :
    Lower.Candidate.Input.centerOrder (faceCandidateCoord i k) =
      stressTripleCoord (stressFaceForWitness i) (faceVertexInStress i k) := by
  fin_cases i <;> fin_cases k <;> decide

def stressGraphPoint (z : Root.StressModel.Parameters) (v : Lower.Candidate.Node) : Point :=
  if h0 : v.val < 12 then
    let i : Fin 12 := ⟨v.val,h0⟩
    let j := stressAnchorPair i
    vsmul radius (Lower.Candidate.rotateRight (Root.StressModel.boundary
      (Root.StressModel.centers z (pairFirst j)) (Root.StressModel.centers z (pairSecond j)) (z 8)))
  else if h1 : v.val < 28 then
    let i : Fin 16 := ⟨v.val-12, by omega⟩
    vsmul radius (Lower.Candidate.rotateRight
      (Root.StressModel.centers z (Lower.Candidate.Input.centerOrder i)))
  else
    let i : Fin 10 := ⟨v.val-28, by omega⟩
    let j := stressFaceForWitness i
    vsmul radius (Lower.Candidate.rotateRight (Root.StressModel.circum
      (Root.StressModel.centers z (tripleFirst j))
      (Root.StressModel.centers z (tripleSecond j))
      (Root.StressModel.centers z (tripleThird j))))

theorem stressGraphPoint_anchor (z : Root.StressModel.Parameters) (i : Fin 12) :
    stressGraphPoint z (Lower.Candidate.anchorNode i) =
      vsmul radius (Lower.Candidate.rotateRight (Root.StressModel.boundary
        (Root.StressModel.centers z (pairFirst (stressAnchorPair i)))
        (Root.StressModel.centers z (pairSecond (stressAnchorPair i))) (z 8))) := by
  simp [stressGraphPoint, Lower.Candidate.anchorNode]
theorem stressGraphPoint_center (z : Root.StressModel.Parameters) (i : Fin 16) :
    stressGraphPoint z ⟨12+i.val, by omega⟩ =
      vsmul radius (Lower.Candidate.rotateRight
        (Root.StressModel.centers z (Lower.Candidate.Input.centerOrder i))) := by
  have h0 : ¬ (12+i.val < 12) := by omega
  have h1 : 12+i.val < 28 := by omega
  simp [stressGraphPoint, h0, h1]
theorem stressGraphPoint_witness (z : Root.StressModel.Parameters) (i : Fin 10) :
    stressGraphPoint z ⟨28+i.val, by omega⟩ =
      vsmul radius (Lower.Candidate.rotateRight (Root.StressModel.circum
        (Root.StressModel.centers z (tripleFirst (stressFaceForWitness i)))
        (Root.StressModel.centers z (tripleSecond (stressFaceForWitness i)))
        (Root.StressModel.centers z (tripleThird (stressFaceForWitness i))))) := by
  have h0 : ¬ (28+i.val < 12) := by omega
  have h1 : ¬ (28+i.val < 28) := by omega
  simp [stressGraphPoint, h0, h1]

theorem sqDist_scale_rotate (r : ℝ) (a b : Point) :
    sqDist (vsmul r (Lower.Candidate.rotateRight a))
      (vsmul r (Lower.Candidate.rotateRight b)) = r^2*sqDist a b := by
  dsimp [sqDist, vsub, vsmul, Lower.Candidate.rotateRight]
  ring

theorem boundary_pair_energy (z : Root.StressModel.Parameters) (i : Fin 12)
    (hn : sqNorm (vsub (Root.StressModel.centers z (pairSecond (stressAnchorPair i)))
      (Root.StressModel.centers z (pairFirst (stressAnchorPair i)))) ≠ 0) :
    Root.StressModel.weights (boundaryEdge0 i) * sqDist
      (stressGraphPoint z (Lower.Candidate.Input.edges (boundaryEdge0 i)).1)
      (stressGraphPoint z (Lower.Candidate.Input.edges (boundaryEdge0 i)).2) +
    Root.StressModel.weights (boundaryEdge1 i) * sqDist
      (stressGraphPoint z (Lower.Candidate.Input.edges (boundaryEdge1 i)).1)
      (stressGraphPoint z (Lower.Candidate.Input.edges (boundaryEdge1 i)).2) =
      2*radius^3*Root.StressModel.multipliers
        (Lower.Candidate.Input.movingOrbits ⟨10+(stressAnchorPair i).val, by omega⟩) *
        (Root.StressModel.constraint z ⟨10+(stressAnchorPair i).val, by omega⟩+1) := by
  let j := stressAnchorPair i
  have hs0 : stressGraphPoint z (Lower.Candidate.Input.edges (boundaryEdge0 i)).1 =
      vsmul radius (Lower.Candidate.rotateRight (Root.StressModel.boundary
        (Root.StressModel.centers z (pairFirst j)) (Root.StressModel.centers z (pairSecond j)) (z 8))) := by
    rw [boundary_edge0_source]
    simpa [j] using stressGraphPoint_anchor z i
  have ht0 : stressGraphPoint z (Lower.Candidate.Input.edges (boundaryEdge0 i)).2 =
      vsmul radius (Lower.Candidate.rotateRight (Root.StressModel.centers z (pairFirst j))) := by
    rw [boundary_edge0_target]
    change stressGraphPoint z (⟨12+i.val, by omega⟩ : Lower.Candidate.Node) = _
    simpa [pair_first_candidate_binding i] using
      (stressGraphPoint_center z (⟨i.val, by omega⟩ : Fin 16))
  have hs1 : stressGraphPoint z (Lower.Candidate.Input.edges (boundaryEdge1 i)).1 =
      vsmul radius (Lower.Candidate.rotateRight (Root.StressModel.boundary
        (Root.StressModel.centers z (pairFirst j)) (Root.StressModel.centers z (pairSecond j)) (z 8))) := by
    rw [boundary_edge1_source]
    simpa [j] using stressGraphPoint_anchor z i
  have ht1 : stressGraphPoint z (Lower.Candidate.Input.edges (boundaryEdge1 i)).2 =
      vsmul radius (Lower.Candidate.rotateRight (Root.StressModel.centers z (pairSecond j))) := by
    rw [boundary_edge1_target]
    change stressGraphPoint z (⟨12+(i.val+1)%12, by omega⟩ : Lower.Candidate.Node) = _
    simpa [pair_second_candidate_binding i] using
      (stressGraphPoint_center z (⟨(i.val+1)%12, by omega⟩ : Fin 16))
  rw [boundary_edge0_weight, boundary_edge1_weight, hs0, ht0, hs1, ht1,
      ]
  simp_rw [sqDist_scale_rotate]
  have heq := boundary_equidistant
    (Root.StressModel.centers z (pairFirst j)) (Root.StressModel.centers z (pairSecond j)) (z 8) hn
  have hc := pair_constraint_eq z j
  rw [boundary_orbit_binding]
  rw [hc, heq]
  ring

theorem face_edge_target_binding (z : Root.StressModel.Parameters) (i : Fin 10) (k : Fin 3) :
    stressGraphPoint z (Lower.Candidate.Input.edges (faceEdge i k)).2 =
      vsmul radius (Lower.Candidate.rotateRight
        (Root.StressModel.centers z
          (stressTripleCoord (stressFaceForWitness i) (faceVertexInStress i k)))) := by
  fin_cases i <;> fin_cases k <;>
    simp [
      stressGraphPoint, Lower.Candidate.Input.edges,
      faceEdge, stressFaceForWitness, faceVertexInStress, stressTripleCoord,
      tripleFirst, tripleSecond, tripleThird, 
      Lower.Candidate.Input.centerOrder, Lower.Candidate.Input.movingTriples]

theorem face_edge_source_binding (z : Root.StressModel.Parameters) (i : Fin 10) (k : Fin 3) :
    stressGraphPoint z (Lower.Candidate.Input.edges (faceEdge i k)).1 =
      vsmul radius (Lower.Candidate.rotateRight (Root.StressModel.circum
        (Root.StressModel.centers z (tripleFirst (stressFaceForWitness i)))
        (Root.StressModel.centers z (tripleSecond (stressFaceForWitness i)))
        (Root.StressModel.centers z (tripleThird (stressFaceForWitness i))))) := by
  rw [face_edge_source]
  have hnode : Lower.Candidate.freeNode ⟨16+i.val, by omega⟩ =
      (⟨28+i.val, by omega⟩ : Lower.Candidate.Node) := by
    apply Fin.ext
    simp [Lower.Candidate.freeNode]
    omega
  rw [hnode]
  exact stressGraphPoint_witness z i

theorem face_energy_group (z : Root.StressModel.Parameters) (i : Fin 10)
    (hdet : ∀ j : Fin 10, cross (vsub (Root.StressModel.centers z (tripleSecond j))
      (Root.StressModel.centers z (tripleFirst j)))
      (vsub (Root.StressModel.centers z (tripleThird j))
        (Root.StressModel.centers z (tripleFirst j))) ≠ 0) :
    (∑ k : Fin 3, Root.StressModel.weights (faceEdge i k) * sqDist
      (stressGraphPoint z (Lower.Candidate.Input.edges (faceEdge i k)).1)
      (stressGraphPoint z (Lower.Candidate.Input.edges (faceEdge i k)).2)) =
      2*radius^3*Root.StressModel.multipliers
        (Lower.Candidate.Input.movingOrbits ⟨(stressFaceForWitness i).val, by omega⟩) *
        (Root.StressModel.constraint z ⟨(stressFaceForWitness i).val, by omega⟩+1) := by
  let j := stressFaceForWitness i
  let q := Root.StressModel.circum
    (Root.StressModel.centers z (tripleFirst j))
    (Root.StressModel.centers z (tripleSecond j))
    (Root.StressModel.centers z (tripleThird j))
  have hcontact : ∀ k : Fin 3,
      sqDist q (Root.StressModel.centers z
        (stressTripleCoord j (faceVertexInStress i k))) =
      sqDist q (Root.StressModel.centers z (tripleFirst j)) := by
    intro k
    have heq := circum_equidistant
      (Root.StressModel.centers z (tripleFirst j))
      (Root.StressModel.centers z (tripleSecond j))
      (Root.StressModel.centers z (tripleThird j)) (hdet j)
    rcases heq with ⟨h12,h13⟩
    fin_cases i <;> fin_cases k <;>
      simp_all [q,j,stressFaceForWitness,faceVertexInStress,stressTripleCoord,
        tripleFirst,tripleSecond,tripleThird,Lower.Candidate.Input.movingTriples]
  have hsrc : ∀ k : Fin 3, stressGraphPoint z
      (Lower.Candidate.Input.edges (faceEdge i k)).1 =
        vsmul radius (Lower.Candidate.rotateRight q) := by
    intro k
    simpa [q,j] using face_edge_source_binding z i k
  have htgt : ∀ k : Fin 3, stressGraphPoint z
      (Lower.Candidate.Input.edges (faceEdge i k)).2 =
        vsmul radius (Lower.Candidate.rotateRight
          (Root.StressModel.centers z (stressTripleCoord j (faceVertexInStress i k)))) := by
    intro k
    simpa [j] using face_edge_target_binding z i k
  have hc := face_constraint_eq z j
  have hsum0 :
      (∑ k : Fin 3, Root.StressModel.weights (faceEdge i k) * sqDist
        (stressGraphPoint z (Lower.Candidate.Input.edges (faceEdge i k)).1)
        (stressGraphPoint z (Lower.Candidate.Input.edges (faceEdge i k)).2)) =
      ((2*radius*Root.StressModel.multipliers
        (Lower.Candidate.Input.movingOrbits ⟨j.val, by omega⟩)) *
        (radius^2*sqDist q (Root.StressModel.centers z (tripleFirst j)))) *
        (∑ k : Fin 3, Root.StressModel.faceAlpha i k) := by
    calc
      _ = ∑ k : Fin 3,
          ((2*radius*Root.StressModel.multipliers
            (Lower.Candidate.Input.movingOrbits ⟨j.val, by omega⟩)) *
            (radius^2*sqDist q (Root.StressModel.centers z (tripleFirst j)))) *
            Root.StressModel.faceAlpha i k := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [face_edge_weight i k, face_orbit_binding i, hsrc k, htgt k,
          sqDist_scale_rotate, hcontact k]
        ring
      _ = _ := by rw [← Finset.mul_sum]
  calc
    _ = ((2*radius*Root.StressModel.multipliers
        (Lower.Candidate.Input.movingOrbits ⟨j.val, by omega⟩)) *
        (radius^2*sqDist q (Root.StressModel.centers z (tripleFirst j)))) *
        (∑ k : Fin 3, Root.StressModel.faceAlpha i k) := hsum0
    _ = 2*radius^3*Root.StressModel.multipliers
        (Lower.Candidate.Input.movingOrbits ⟨j.val, by omega⟩) *
        sqDist q (Root.StressModel.centers z (tripleFirst j)) := by
      rw [face_alpha_sum]
      ring
    _ = 2*radius^3*Root.StressModel.multipliers
        (Lower.Candidate.Input.movingOrbits ⟨j.val, by omega⟩) *
        (Root.StressModel.constraint z ⟨j.val, by omega⟩+1) := by
      rw [hc]
      dsimp [q]
      ring
    _ = _ := by rfl

def movingPairIndex (i : Fin 12) : Fin 22 := ⟨10+i.val, by omega⟩
def movingFaceIndex (i : Fin 10) : Fin 22 := ⟨i.val, by omega⟩

theorem lagrangian_constraint_sum (z : Root.StressModel.Parameters) :
    lagrangian z = ∑ i : Fin 22,
      Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits i) *
        Root.StressModel.constraint z i := by
  unfold lagrangian Root.StressModel.orbitSum
  calc
    _ = ∑ k : Fin 8, ∑ i : Fin 22,
        Root.StressModel.multipliers k *
          (if Lower.Candidate.Input.movingOrbits i = k then Root.StressModel.constraint z i else 0) := by
      simp_rw [Finset.mul_sum]
    _ = ∑ i : Fin 22, ∑ k : Fin 8,
        Root.StressModel.multipliers k *
          (if Lower.Candidate.Input.movingOrbits i = k then Root.StressModel.constraint z i else 0) := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp

theorem lagrangian_plus_multiplier_total (z : Root.StressModel.Parameters) :
    lagrangian z + (∑ i : Fin 22,
      Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits i)) =
      ∑ i : Fin 22, Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits i) *
        (Root.StressModel.constraint z i+1) := by
  rw [lagrangian_constraint_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem sum_stressAnchorPair (f : Fin 12 → ℝ) :
    (∑ i : Fin 12, f (stressAnchorPair i)) = ∑ i : Fin 12, f i := by
  simp [Fin.sum_univ_succ, stressAnchorPair]
  ring

theorem sum_stressFaceForWitness (f : Fin 10 → ℝ) :
    (∑ i : Fin 10, f (stressFaceForWitness i)) = ∑ i : Fin 10, f i := by
  simp [Fin.sum_univ_succ, stressFaceForWitness]
  ring

theorem sum_fin22_split (f : Fin 22 → ℝ) :
    (∑ i : Fin 22, f i) =
      (∑ i : Fin 10, f ⟨i.val, by omega⟩) +
      (∑ i : Fin 12, f ⟨10+i.val, by omega⟩) := by
  simp [Fin.sum_univ_succ]
  ring

theorem stressGraphEnergy_eq_lagrangian (z : Root.StressModel.Parameters)
    (hdet : ∀ j : Fin 10, cross (vsub (Root.StressModel.centers z (tripleSecond j))
      (Root.StressModel.centers z (tripleFirst j)))
      (vsub (Root.StressModel.centers z (tripleThird j))
        (Root.StressModel.centers z (tripleFirst j))) ≠ 0)
    (hpair : ∀ i : Fin 12,
      sqNorm (vsub (Root.StressModel.centers z (pairSecond i))
        (Root.StressModel.centers z (pairFirst i))) ≠ 0) :
    weightedEnergy Lower.Candidate.Input.edges Root.StressModel.weights (stressGraphPoint z) =
      2*radius^3*(lagrangian z +
        ∑ i : Fin 22, Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits i)) := by
  let edgeEnergy : Lower.Candidate.Edge → ℝ := fun e =>
    Root.StressModel.weights e * sqDist (stressGraphPoint z (Lower.Candidate.Input.edges e).1)
      (stressGraphPoint z (Lower.Candidate.Input.edges e).2)
  have hB :
      (∑ i : Fin 12, (edgeEnergy (boundaryEdge0 i) + edgeEnergy (boundaryEdge1 i))) =
      2*radius^3 * (∑ i : Fin 12,
        Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits (movingPairIndex (stressAnchorPair i))) *
          (Root.StressModel.constraint z (movingPairIndex (stressAnchorPair i))+1)) := by
    calc
      _ = ∑ i : Fin 12,
          (2*radius^3*Root.StressModel.multipliers
            (Lower.Candidate.Input.movingOrbits (movingPairIndex (stressAnchorPair i))) *
            (Root.StressModel.constraint z (movingPairIndex (stressAnchorPair i))+1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        simpa [edgeEnergy,movingPairIndex] using boundary_pair_energy z i (hpair (stressAnchorPair i))
      _ = _ := by
        simp [Fin.sum_univ_succ]
        ring
  have hF :
      (∑ i : Fin 10, ∑ k : Fin 3, edgeEnergy (faceEdge i k)) =
      2*radius^3 * (∑ i : Fin 10,
        Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits
          (movingFaceIndex (stressFaceForWitness i))) *
          (Root.StressModel.constraint z (movingFaceIndex (stressFaceForWitness i))+1)) := by
    calc
      _ = ∑ i : Fin 10,
          (2*radius^3*Root.StressModel.multipliers
            (Lower.Candidate.Input.movingOrbits (movingFaceIndex (stressFaceForWitness i))) *
            (Root.StressModel.constraint z (movingFaceIndex (stressFaceForWitness i))+1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        simpa [edgeEnergy,movingFaceIndex] using face_energy_group z i hdet
      _ = _ := by
        simp [Fin.sum_univ_succ]
        ring
  unfold weightedEnergy
  rw [edge_sum_partition edgeEnergy]
  rw [← Finset.sum_add_distrib]
  calc
    _ = (∑ i : Fin 12, (edgeEnergy (boundaryEdge0 i) + edgeEnergy (boundaryEdge1 i))) +
        ∑ i : Fin 10, ∑ k : Fin 3, edgeEnergy (faceEdge i k) := by rfl
    _ = 2*radius^3 * (∑ i : Fin 12,
          Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits (movingPairIndex (stressAnchorPair i))) *
            (Root.StressModel.constraint z (movingPairIndex (stressAnchorPair i))+1)) +
        2*radius^3 * (∑ i : Fin 10,
          Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits
            (movingFaceIndex (stressFaceForWitness i))) *
            (Root.StressModel.constraint z (movingFaceIndex (stressFaceForWitness i))+1)) := by rw [hB,hF]
    _ = 2*radius^3 * ((∑ i : Fin 12,
          Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits (movingPairIndex i)) *
            (Root.StressModel.constraint z (movingPairIndex i)+1)) +
        (∑ i : Fin 10,
          Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits (movingFaceIndex i)) *
            (Root.StressModel.constraint z (movingFaceIndex i)+1))) := by
      rw [sum_stressAnchorPair (fun i =>
          Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits (movingPairIndex i)) *
            (Root.StressModel.constraint z (movingPairIndex i)+1))]
      rw [sum_stressFaceForWitness (fun i =>
          Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits (movingFaceIndex i)) *
            (Root.StressModel.constraint z (movingFaceIndex i)+1))]
      ring
    _ = 2*radius^3 * (∑ i : Fin 22,
          Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits i) *
            (Root.StressModel.constraint z i+1)) := by
      rw [sum_fin22_split (fun i : Fin 22 =>
        Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits i) *
          (Root.StressModel.constraint z i+1))]
      simp only [movingPairIndex, movingFaceIndex]
      ring
    _ = 2*radius^3 * (lagrangian z +
        ∑ i : Fin 22, Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits i)) := by
      rw [lagrangian_plus_multiplier_total]


theorem chartPairWitness_binding (i : Fin 12) :
    vsmul radius (Lower.Candidate.rotateRight
      (chartPairWitness (exactRoot.t,exactRoot.R) (stressAnchorPair i))) =
      Lower.Candidate.starAnchor i := by
  have hR : exactRoot.radius * exactRoot.R=1 := exactRoot.radius_mul_R
  fin_cases i <;>
    simp [stressAnchorPair, chartPairWitness, Lower.Candidate.starAnchor,
      pointV, pointW, W, V, Lower.Candidate.rotateRight, vsmul, radius, DiskCovering.N16.Root.radius, hR]
theorem chartTripleWitness_binding (i : Fin 10) :
    vsmul radius (Lower.Candidate.rotateRight
      (chartTripleWitness (exactRoot.t,exactRoot.R) (stressFaceForWitness i))) =
      Lower.Candidate.starWitness i := by
  fin_cases i <;>
    simp [stressFaceForWitness, chartTripleWitness, Lower.Candidate.starWitness,
      Lower.Candidate.rotateRight, vsmul, radius, DiskCovering.N16.Root.radius] <;>
    first | (left; ring) | ring

lemma stressGraphAnchor_root (i : Fin 12) :
    stressGraphPoint Root.StressModel.parameters ⟨i.val,by omega⟩ = Lower.Candidate.starAnchor i := by
  let j := stressAnchorPair i
  have hR8 : Root.StressModel.parameters 8 = exactRoot.R := by
    simp [Root.StressModel.parameters]
  have hbnd : Root.StressModel.boundary
      (Root.StressModel.centers Root.StressModel.parameters (pairFirst j))
      (Root.StressModel.centers Root.StressModel.parameters (pairSecond j))
      (Root.StressModel.parameters 8) = chartPairWitness (exactRoot.t,exactRoot.R) j := by
    have hb := chart_boundary_eq (exactRoot.t,exactRoot.R) exactRoot.inBox
      exactRoot.stationary.1 j
    simpa [chartCenter, chartParameters_exactRoot, hR8] using hb
  simp only [stressGraphPoint, dite_eq_left i.isLt]
  rw [hbnd]
  exact chartPairWitness_binding i

lemma rawCenter_import (i : Fin 16) :
    Root.StressModel.centers Root.StressModel.parameters i = rawCenters exactRoot i := by
  fin_cases i <;> simp [Root.StressModel.centers, Root.StressModel.parameters, rawCenters] <;> ring

lemma stressGraphCenter_root (i : Fin 16) :
    stressGraphPoint Root.StressModel.parameters ⟨12+i.val,by omega⟩ = Lower.Candidate.starCenter i := by
  have h0 : ¬ (12+i.val < 12) := by omega
  have h1 : 12+i.val < 28 := by omega
  simp only [stressGraphPoint, dite_eq_right h0, dite_eq_left h1]
  have hidx : (⟨12+i.val-12, by omega⟩ : Fin 16) = i := by
    apply Fin.ext
    simp
  rw [congrArg Lower.Candidate.Input.centerOrder hidx]
  change vsmul radius (Lower.Candidate.rotateRight
      (Root.StressModel.centers Root.StressModel.parameters (Lower.Candidate.Input.centerOrder i))) =
    Lower.Candidate.rotateRight (normalizedCenters exactRoot (Lower.Candidate.Input.centerOrder i))
  rw [rawCenter_import]
  simp only [normalizedCenters, radius, DiskCovering.N16.Root.radius]
  rw [← Lower.Candidate.rotateRight_vsmul]

lemma stressGraphWitness_root (i : Fin 10) :
    stressGraphPoint Root.StressModel.parameters ⟨28+i.val,by omega⟩ = Lower.Candidate.starWitness i := by
  let j := stressFaceForWitness i
  have hci : Root.StressModel.circum
      (Root.StressModel.centers Root.StressModel.parameters (tripleFirst j))
      (Root.StressModel.centers Root.StressModel.parameters (tripleSecond j))
      (Root.StressModel.centers Root.StressModel.parameters (tripleThird j)) =
      chartTripleWitness (exactRoot.t,exactRoot.R) j := by
    have hc := chart_circum_eq (exactRoot.t,exactRoot.R) exactRoot.inBox
      exactRoot.stationary.1 j
    simpa [chartCenter, chartParameters_exactRoot] using hc
  have h0 : ¬ (28+i.val < 12) := by omega
  have h1 : ¬ (28+i.val < 28) := by omega
  simp only [stressGraphPoint, dite_eq_right h0, dite_eq_right h1]
  have hidx : (⟨28+i.val-28, by omega⟩ : Fin 10) = i := by
    apply Fin.ext
    simp
  rw [congrArg stressFaceForWitness hidx]
  change vsmul radius (Lower.Candidate.rotateRight (Root.StressModel.circum
      (Root.StressModel.centers Root.StressModel.parameters (tripleFirst j))
      (Root.StressModel.centers Root.StressModel.parameters (tripleSecond j))
      (Root.StressModel.centers Root.StressModel.parameters (tripleThird j)))) =
    Lower.Candidate.starWitness i
  have hci' : Root.StressModel.circum
      (Root.StressModel.centers Root.StressModel.parameters
        (tripleFirst (stressFaceForWitness i)))
      (Root.StressModel.centers Root.StressModel.parameters
        (tripleSecond (stressFaceForWitness i)))
      (Root.StressModel.centers Root.StressModel.parameters
        (tripleThird (stressFaceForWitness i))) =
      chartTripleWitness (exactRoot.t,exactRoot.R) (stressFaceForWitness i) := by
    simpa [j] using hci
  rw [hci']
  exact chartTripleWitness_binding i

theorem stressGraphPoint_root (v : Lower.Candidate.Node) :
    stressGraphPoint Root.StressModel.parameters v = Lower.Candidate.star v := by
  by_cases h0 : v.val < 12
  · let i : Fin 12 := ⟨v.val,h0⟩
    have hv : (⟨i.val,by omega⟩ : Lower.Candidate.Node) = v := by apply Fin.ext; rfl
    rw [← hv]
    simpa [Lower.Candidate.star] using stressGraphAnchor_root i
  · by_cases h1 : v.val < 28
    · let i : Fin 16 := ⟨v.val-12, by omega⟩
      have hv : (⟨12+i.val,by omega⟩ : Lower.Candidate.Node) = v := by
        apply Fin.ext
        dsimp [i]
        omega
      rw [← hv]
      have hnot0 : ¬ (12+i.val < 12) := by omega
      have hlt1 : 12+i.val < 28 := by omega
      have hstar : Lower.Candidate.star (⟨12+i.val,by omega⟩ : Lower.Candidate.Node) = Lower.Candidate.starCenter i := by
        simp [Lower.Candidate.star, hnot0, hlt1]
      rw [hstar]
      exact stressGraphCenter_root i
    · let i : Fin 10 := ⟨v.val-28, by omega⟩
      have hv : (⟨28+i.val,by omega⟩ : Lower.Candidate.Node) = v := by
        apply Fin.ext
        dsimp [i]
        omega
      rw [← hv]
      have hnot0 : ¬ (28+i.val < 12) := by omega
      have hnot1 : ¬ (28+i.val < 28) := by omega
      have hstar : Lower.Candidate.star (⟨28+i.val,by omega⟩ : Lower.Candidate.Node) = Lower.Candidate.starWitness i := by
        simp [Lower.Candidate.star, hnot0, hnot1]
      rw [hstar]
      exact stressGraphWitness_root i


private theorem graphPoint_linear_differentiableAt (q : Point) :
    DifferentiableAt ℝ (fun p : Point => vsmul radius (Lower.Candidate.rotateRight p)) q := by
  apply DifferentiableAt.prodMk <;>
    simp [Lower.Candidate.rotateRight]

lemma stressCenter_differentiableAt (i : Fin 16) :
    DifferentiableAt ℝ (fun z => Root.StressModel.centers z i)
      (chartParameters (exactRoot.t,exactRoot.R)) := by
  fin_cases i <;>
    simp [Root.StressModel.centers] <;>
    apply DifferentiableAt.prodMk <;> fun_prop

lemma stressGraphPoint_differentiableAt (_h : RootFiniteFacts) (v : Lower.Candidate.Node) :
    DifferentiableAt ℝ (fun z => stressGraphPoint z v) Root.StressModel.parameters := by
  rw [← chartParameters_exactRoot]
  by_cases h0 : v.val < 12
  · let i : Fin 12 := ⟨v.val,h0⟩
    have hv : v = Lower.Candidate.anchorNode i := by
      apply Fin.ext
      rfl
    rw [hv]
    let q := Root.StressModel.boundary
      (Root.StressModel.centers (chartParameters (exactRoot.t,exactRoot.R))
        (pairFirst (stressAnchorPair i)))
      (Root.StressModel.centers (chartParameters (exactRoot.t,exactRoot.R))
        (pairSecond (stressAnchorPair i)))
      (chartParameters (exactRoot.t,exactRoot.R) 8)
    have hb := stressBoundary_differentiableAt (stressAnchorPair i)
    have hlin := graphPoint_linear_differentiableAt q
    have hcomp := hlin.comp (chartParameters (exactRoot.t,exactRoot.R)) hb
    simp_rw [stressGraphPoint_anchor]
    change DifferentiableAt ℝ
      ((fun p : Point => vsmul radius (Lower.Candidate.rotateRight p)) ∘
        (fun z => Root.StressModel.boundary
          (Root.StressModel.centers z (pairFirst (stressAnchorPair i)))
          (Root.StressModel.centers z (pairSecond (stressAnchorPair i))) (z 8)))
      (chartParameters (exactRoot.t,exactRoot.R))
    exact hcomp
  · by_cases h1 : v.val < 28
    · let i : Fin 16 := ⟨v.val-12, by omega⟩
      have hv : v = (⟨12+i.val, by omega⟩ : Lower.Candidate.Node) := by
        apply Fin.ext
        dsimp [i]
        omega
      rw [hv]
      simp_rw [stressGraphPoint_center]
      let q := Root.StressModel.centers (chartParameters (exactRoot.t,exactRoot.R))
        (Lower.Candidate.Input.centerOrder i)
      have hc := stressCenter_differentiableAt (Lower.Candidate.Input.centerOrder i)
      have hlin := graphPoint_linear_differentiableAt q
      have hcomp := hlin.comp (chartParameters (exactRoot.t,exactRoot.R)) hc
      change DifferentiableAt ℝ
        ((fun p : Point => vsmul radius (Lower.Candidate.rotateRight p)) ∘
          (fun z => Root.StressModel.centers z (Lower.Candidate.Input.centerOrder i)))
        (chartParameters (exactRoot.t,exactRoot.R))
      exact hcomp
    · let i : Fin 10 := ⟨v.val-28, by omega⟩
      have hv : v = (⟨28+i.val, by omega⟩ : Lower.Candidate.Node) := by
        apply Fin.ext
        dsimp [i]
        omega
      rw [hv]
      simp_rw [stressGraphPoint_witness]
      let j := stressFaceForWitness i
      let q := Root.StressModel.circum
        (Root.StressModel.centers (chartParameters (exactRoot.t,exactRoot.R)) (tripleFirst j))
        (Root.StressModel.centers (chartParameters (exactRoot.t,exactRoot.R)) (tripleSecond j))
        (Root.StressModel.centers (chartParameters (exactRoot.t,exactRoot.R)) (tripleThird j))
      have hc := stressCircum_differentiableAt j
      have hlin := graphPoint_linear_differentiableAt q
      have hcomp := hlin.comp (chartParameters (exactRoot.t,exactRoot.R)) hc
      change DifferentiableAt ℝ
        ((fun p : Point => vsmul radius (Lower.Candidate.rotateRight p)) ∘
          (fun z => Root.StressModel.circum
            (Root.StressModel.centers z (tripleFirst j))
            (Root.StressModel.centers z (tripleSecond j))
            (Root.StressModel.centers z (tripleThird j))))
        (chartParameters (exactRoot.t,exactRoot.R))
      exact hcomp


lemma sqDist_hasDerivAt {X Y : ℝ → Point} {dX dY : Point} {t : ℝ}
    (hX1 : HasDerivAt (fun u => (X u).1) dX.1 t)
    (hX2 : HasDerivAt (fun u => (X u).2) dX.2 t)
    (hY1 : HasDerivAt (fun u => (Y u).1) dY.1 t)
    (hY2 : HasDerivAt (fun u => (Y u).2) dY.2 t) :
    HasDerivAt (fun u => sqDist (X u) (Y u))
      (2*dot (vsub (X t) (Y t)) (vsub dX dY)) t := by
  have h1 := (hX1.sub hY1).pow 2
  have h2 := (hX2.sub hY2).pow 2
  have hs := h1.add h2
  let fc : ℝ → ℝ := fun u => ((X u).1-(Y u).1)^2+((X u).2-(Y u).2)^2
  have hfc : fc =
      ((fun u => (X u).1)-(fun u => (Y u).1))^2 +
       ((fun u => (X u).2)-(fun u => (Y u).2))^2 := by
    funext u
    rfl
  have hfun : (fun u => sqDist (X u) (Y u)) = fc := by
    funext u
    simp [fc,sqDist]
  have hsum := hs.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun u => congrFun hfc u))
  have hsum' : HasDerivAt fc
      (2*((X t).1-(Y t).1)*(dX.1-dY.1)+2*((X t).2-(Y t).2)*(dX.2-dY.2)) t := by
    simpa [fc,sub_eq_add_neg] using hsum
  have hderiv :
      2*((X t).1-(Y t).1)*(dX.1-dY.1)+2*((X t).2-(Y t).2)*(dX.2-dY.2) =
        2*dot (vsub (X t) (Y t)) (vsub dX dY) := by
    dsimp [dot,vsub]
    ring
  have hfinal := (hsum'.congr_deriv hderiv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun u => congrFun hfun u))
  exact hfinal

theorem weightedEnergy_hasDerivAt_work {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq V] (edges : E → V × V) (w : E → ℝ) (a d : V → Point)
    (p : ℝ → V → Point) (t : ℝ)
    (hpath1 : ∀ v, HasDerivAt (fun u => (p u v).1) (d v).1 t)
    (hpath2 : ∀ v, HasDerivAt (fun u => (p u v).2) (d v).2 t)
    (hbase : ∀ v, p t v = a v) :
    HasDerivAt (fun u => weightedEnergy edges w (p u))
      (2*∑ v, dot (divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges w a) v) (d v)) t := by
  let A : E → ℝ → ℝ := fun e u => w e * sqDist (p u (edges e).1) (p u (edges e).2)
  let A' : E → ℝ := fun e => w e *
    (2*dot (vsub (a (edges e).1) (a (edges e).2))
      (vsub (d (edges e).1) (d (edges e).2)))
  have hsum : HasDerivAt (fun u => ∑ e : E, A e u) (∑ e : E, A' e) t := by
    apply HasDerivAt.fun_sum
    intro e he
    have hdist := sqDist_hasDerivAt
      (hpath1 (edges e).1) (hpath2 (edges e).1)
      (hpath1 (edges e).2) (hpath2 (edges e).2)
    have hdist' : HasDerivAt (fun u => sqDist (p u (edges e).1) (p u (edges e).2))
        (2*dot (vsub (a (edges e).1) (a (edges e).2))
          (vsub (d (edges e).1) (d (edges e).2))) t := by
      have hX : p t (edges e).1 = a (edges e).1 := hbase (edges e).1
      have hY : p t (edges e).2 = a (edges e).2 := hbase (edges e).2
      simpa [hX,hY] using hdist
    simpa [A,A'] using hdist'.const_mul (w e)
  have hsum' : HasDerivAt (fun u => weightedEnergy edges w (p u))
      (∑ e : E, A' e) t := by
    simpa [weightedEnergy,A] using hsum
  have hEq : (∑ e : E, A' e) =
      2*∑ v, dot (divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges w a) v) (d v) := by
    calc
      _ = ∑ e : E, 2*dot (weightedForce edges w a e)
          (vsub (d (edges e).1) (d (edges e).2)) := by
        apply Finset.sum_congr rfl
        intro e he
        simp [A', weightedForce, dot, vsmul, vsub]
        ring
      _ = 2*∑ e : E, dot (weightedForce edges w a e)
          (vsub (d (edges e).1) (d (edges e).2)) := by rw [← Finset.mul_sum]
      _ = 2*∑ v, dot (divergence (fun e => (edges e).1) (fun e => (edges e).2)
          (weightedForce edges w a) v) (d v) := by rw [force_work_identity]
  rw [← hEq]
  exact hsum'

noncomputable def stressPointVelocity (k : Fin 9) (v : Lower.Candidate.Node) : Point :=
  (fderiv ℝ (fun z : Root.StressModel.Parameters => stressGraphPoint z v)
    Root.StressModel.parameters) (Pi.single k (1:ℝ))

theorem stressGraphPoint_update_hasDerivAt (h : RootFiniteFacts)
    (k : Fin 9) (v : Lower.Candidate.Node) :
    HasDerivAt (fun t => stressGraphPoint (Function.update Root.StressModel.parameters k t) v)
      (stressPointVelocity k v) (Root.StressModel.parameters k) := by
  let f : Root.StressModel.Parameters → Point := fun z => stressGraphPoint z v
  have hf : HasFDerivAt f (fderiv ℝ f Root.StressModel.parameters) Root.StressModel.parameters := by
    simpa [f] using (stressGraphPoint_differentiableAt h v).hasFDerivAt
  have hu := update_hasDerivAt Root.StressModel.parameters k
  have hbase : Function.update Root.StressModel.parameters k (Root.StressModel.parameters k) =
      Root.StressModel.parameters := Function.update_eq_self k Root.StressModel.parameters
  rw [← hbase] at hf
  have hcomp := hf.comp_hasDerivAt (Root.StressModel.parameters k) hu
  simpa [f, Function.comp_def, stressPointVelocity] using hcomp

theorem stressGraphPoint_update_fst_hasDerivAt (h : RootFiniteFacts)
    (k : Fin 9) (v : Lower.Candidate.Node) :
    HasDerivAt (fun t => (stressGraphPoint (Function.update Root.StressModel.parameters k t) v).1)
      (stressPointVelocity k v).1 (Root.StressModel.parameters k) := by
  have hvec := stressGraphPoint_update_hasDerivAt h k v
  simpa [stressPointVelocity] using hvec.hasFDerivAt.fst.hasDerivAt

theorem stressGraphPoint_update_snd_hasDerivAt (h : RootFiniteFacts)
    (k : Fin 9) (v : Lower.Candidate.Node) :
    HasDerivAt (fun t => (stressGraphPoint (Function.update Root.StressModel.parameters k t) v).2)
      (stressPointVelocity k v).2 (Root.StressModel.parameters k) := by
  have hvec := stressGraphPoint_update_hasDerivAt h k v
  simpa [stressPointVelocity] using hvec.hasFDerivAt.snd.hasDerivAt

def faceDetAt (z : Root.StressModel.Parameters) (i : Fin 10) : ℝ :=
  cross (vsub (Root.StressModel.centers z (tripleSecond i))
    (Root.StressModel.centers z (tripleFirst i)))
    (vsub (Root.StressModel.centers z (tripleThird i))
      (Root.StressModel.centers z (tripleFirst i)))
def pairNormAt (z : Root.StressModel.Parameters) (i : Fin 12) : ℝ :=
  sqNorm (vsub (Root.StressModel.centers z (pairSecond i))
    (Root.StressModel.centers z (pairFirst i)))

theorem root_stress_geometry_eventually (k : Fin 9) :
    ∀ᶠ t in 𝓝 (Root.StressModel.parameters k),
      (∀ i : Fin 10, faceDetAt (Function.update Root.StressModel.parameters k t) i ≠ 0) ∧
      (∀ i : Fin 12, pairNormAt (Function.update Root.StressModel.parameters k t) i ≠ 0) := by
  let path : ℝ → Root.StressModel.Parameters := fun t => Function.update Root.StressModel.parameters k t
  have hupdate : ContinuousAt path (Root.StressModel.parameters k) := by
    have hd := update_hasDerivAt Root.StressModel.parameters k
    simpa [path] using hd.continuousAt
  have hdet : ∀ i : Fin 10,
      ∀ᶠ t in 𝓝 (Root.StressModel.parameters k), faceDetAt (path t) i ≠ 0 := by
    intro i
    have hdetRoot : faceDetAt Root.StressModel.parameters i ≠ 0 := by
      simpa [faceDetAt, chartParameters_exactRoot, chartCenter] using
        chart_triple_det_ne (exactRoot.t,exactRoot.R) exactRoot.inBox i
    have hcontZ : ContinuousAt (fun z : Root.StressModel.Parameters => faceDetAt z i)
        Root.StressModel.parameters := by
      fin_cases i <;>
        simp [faceDetAt, Root.StressModel.centers, tripleFirst, tripleSecond, tripleThird,
          Lower.Candidate.Input.movingTriples, cross, vsub] <;> fun_prop
    have hbase : path (Root.StressModel.parameters k)=Root.StressModel.parameters := by
      funext j
      simp [path]
    have hcontZ' : ContinuousAt (fun z : Root.StressModel.Parameters => faceDetAt z i)
        (path (Root.StressModel.parameters k)) := by
      simpa [hbase] using hcontZ
    have hcont : ContinuousAt (fun t => faceDetAt (path t) i) (Root.StressModel.parameters k) :=
      hcontZ'.comp hupdate
    have hdetRoot' : faceDetAt (path (Root.StressModel.parameters k)) i ≠ 0 := by
      simpa [hbase] using hdetRoot
    exact hcont.eventually_ne hdetRoot' 
  have hpair : ∀ i : Fin 12,
      ∀ᶠ t in 𝓝 (Root.StressModel.parameters k), pairNormAt (path t) i ≠ 0 := by
    intro i
    have hpairRoot : pairNormAt Root.StressModel.parameters i ≠ 0 := by
      have hor := chart_pair_orientation (exactRoot.t,exactRoot.R) exactRoot.inBox i
      have hseg : vsub (chartCenter (exactRoot.t,exactRoot.R) (pairSecond i))
          (chartCenter (exactRoot.t,exactRoot.R) (pairFirst i)) ≠ (0,0) := by
        intro hz
        rw [hz] at hor
        simp [cross] at hor
      have hn := sqNorm_pos _ hseg
      simpa [pairNormAt, chartParameters_exactRoot, chartCenter] using ne_of_gt hn
    have hcontZ : ContinuousAt (fun z : Root.StressModel.Parameters => pairNormAt z i)
        Root.StressModel.parameters := by
      fin_cases i <;>
        simp [pairNormAt, Root.StressModel.centers, pairFirst, pairSecond,
          Lower.Candidate.Input.movingPairs, sqNorm, vsub] <;> fun_prop
    have hbase : path (Root.StressModel.parameters k)=Root.StressModel.parameters := by
      funext j
      simp [path]
    have hcontZ' : ContinuousAt (fun z : Root.StressModel.Parameters => pairNormAt z i)
        (path (Root.StressModel.parameters k)) := by
      simpa [hbase] using hcontZ
    have hcont : ContinuousAt (fun t => pairNormAt (path t) i) (Root.StressModel.parameters k) :=
      hcontZ'.comp hupdate
    have hpairRoot' : pairNormAt (path (Root.StressModel.parameters k)) i ≠ 0 := by
      simpa [hbase] using hpairRoot
    exact hcont.eventually_ne hpairRoot' 
  have hdets := Filter.eventually_all.2 hdet
  have hpairs := Filter.eventually_all.2 hpair
  exact hdets.and hpairs

theorem root_shape_work_zero_of_lagrangian_deriv (h : RootFiniteFacts) (k : Fin 9)
    (hL : HasDerivAt (fun t => lagrangian (Function.update Root.StressModel.parameters k t))
      0 (Root.StressModel.parameters k)) :
    2*∑ v : Lower.Candidate.Node,
      dot (divergence (fun e => (Lower.Candidate.Input.edges e).1)
        (fun e => (Lower.Candidate.Input.edges e).2)
        (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star) v)
        (stressPointVelocity k v) = 0 := by
  let path : ℝ → Root.StressModel.Parameters := fun t => Function.update Root.StressModel.parameters k t
  let E : ℝ → ℝ := fun t => weightedEnergy Lower.Candidate.Input.edges Root.StressModel.weights
      (fun v => stressGraphPoint (path t) v)
  have hPath1 : ∀ v : Lower.Candidate.Node,
      HasDerivAt (fun t => (stressGraphPoint (path t) v).1)
        (stressPointVelocity k v).1 (Root.StressModel.parameters k) := by
    intro v
    simpa [path] using stressGraphPoint_update_fst_hasDerivAt h k v
  have hPath2 : ∀ v : Lower.Candidate.Node,
      HasDerivAt (fun t => (stressGraphPoint (path t) v).2)
        (stressPointVelocity k v).2 (Root.StressModel.parameters k) := by
    intro v
    simpa [path] using stressGraphPoint_update_snd_hasDerivAt h k v
  have hbase : ∀ v : Lower.Candidate.Node,
      (fun v => stressGraphPoint (path (Root.StressModel.parameters k)) v) v = Lower.Candidate.star v := by
    intro v
    have hu : path (Root.StressModel.parameters k) = Root.StressModel.parameters := by
      funext j
      simp [path]
    rw [hu]
    exact stressGraphPoint_root v
  have hE := weightedEnergy_hasDerivAt_work Lower.Candidate.Input.edges Root.StressModel.weights
    Lower.Candidate.star (stressPointVelocity k) (fun t v => stressGraphPoint (path t) v)
    (Root.StressModel.parameters k) hPath1 hPath2 hbase
  have hvalid := root_stress_geometry_eventually k
  have hEqEvent : E =ᶠ[𝓝 (Root.StressModel.parameters k)]
      (fun t => 2*radius^3*(lagrangian (path t) +
        ∑ i : Fin 22, Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits i))) := by
    filter_upwards [hvalid] with t hv
    have hEq := stressGraphEnergy_eq_lagrangian (path t) hv.1 hv.2
    simpa [E,path] using hEq
  let M : ℝ := ∑ i : Fin 22, Root.StressModel.multipliers (Lower.Candidate.Input.movingOrbits i)
  have hM : HasDerivAt (fun t : ℝ => M) 0 (Root.StressModel.parameters k) :=
    hasDerivAt_const _ _
  have hL' : HasDerivAt (fun t => lagrangian (path t)) 0
      (Root.StressModel.parameters k) := by
    simpa [path] using hL
  have hplus : HasDerivAt
      (fun t => lagrangian (path t)+M) 0 (Root.StressModel.parameters k) := by
    simpa [path] using hL'.add_const M
  have hRight : HasDerivAt (fun t => 2*radius^3*(lagrangian (path t)+M))
      0 (Root.StressModel.parameters k) := by
    simpa using hplus.const_mul (2*radius^3)
  have hEz : HasDerivAt E 0 (Root.StressModel.parameters k) := by
    simpa [E,M,path] using hRight.congr_of_eventuallyEq hEqEvent
  have hunique := hE.unique hEz
  exact hunique

theorem lagrangian_shape_fderiv_zero (h : RootFiniteFacts) (k : Fin 9)
    (hk : k.val < 8) :
    (fderiv ℝ lagrangian Root.StressModel.parameters) (Pi.single k (1:ℝ))=0 := by
  by_cases hzero : k.val=0
  · have hki : k=(0:Fin 9) := by apply Fin.ext; exact hzero
    subst k
    exact lagrangian_s_partial h
  · let i : Fin 8 := ⟨k.val-1, by omega⟩
    have hidx : i.succ=k := by
      apply Fin.ext
      dsimp [i]
      omega
    rw [← hidx]
    have hdiff := lagrangian_differentiable_at_root h
    have hf := hdiff.hasFDerivAt
    have hrow := lagrangian_coordinate_partial h i
    have hrow' : deriv (fun x => lagrangian
        (Function.update Root.StressModel.parameters i.succ x))
        (Root.StressModel.parameters i.succ) = Root.StressModel.radiusCoordinate i := by
      simpa [Fin.succ] using hrow
    rw [fderiv_update_eq_deriv hf i.succ]
    rw [hrow']
    have hi : i.val < 7 := by dsimp [i]; omega
    have hi7 : i.val ≠ 7 := by omega
    simp [Root.StressModel.radiusCoordinate, hi7]

theorem lagrangian_shape_update_hasDerivAt (h : RootFiniteFacts) (k : Fin 9)
    (hk : k.val < 8) :
    HasDerivAt (fun t => lagrangian (Function.update Root.StressModel.parameters k t))
      0 (Root.StressModel.parameters k) := by
  have hdiff := lagrangian_differentiable_at_root h
  have hf := hdiff.hasFDerivAt
  have hu := update_hasDerivAt Root.StressModel.parameters k
  have hbase : Function.update Root.StressModel.parameters k (Root.StressModel.parameters k)=
      Root.StressModel.parameters := Function.update_eq_self k Root.StressModel.parameters
  rw [← hbase] at hf
  have hc := hf.comp_hasDerivAt (Root.StressModel.parameters k) hu
  have hzer := lagrangian_shape_fderiv_zero h k hk
  rw [← hbase] at hzer
  exact hc.congr_deriv hzer

/-- A moving boundary witness stays on its prescribed outer circle. -/
theorem boundary_sqNorm (a b : Point) (R : ℝ)
    (hn : sqNorm (vsub b a) ≠ 0)
    (hrad : 0 ≤ (R^2 - sqNorm (vsmul
      (((sqNorm b-sqNorm a)/2)/sqNorm (vsub b a)) (vsub b a))) /
      sqNorm (vsub b a)) :
    sqNorm (Root.StressModel.boundary a b R) = R^2 := by
  let n := vsub b a
  let k := (sqNorm b-sqNorm a)/2
  let foot := vsmul (k/sqNorm n) n
  let perp : Point := (n.2,-n.1)
  let height := Real.sqrt ((R^2-sqNorm foot)/sqNorm n)
  have hperp : dot foot perp = 0 := by
    dsimp [dot,foot,perp,k,n,vsmul,vsub]
    ring
  have hperpnorm : sqNorm perp = sqNorm n := by
    dsimp [sqNorm,perp]
    ring
  have hsqrt : height^2=(R^2-sqNorm foot)/sqNorm n := by
    dsimp [height,foot,k,n]
    exact Real.sq_sqrt hrad
  have hform : Root.StressModel.boundary a b R = vadd foot (vsmul height perp) := by
    change (foot.1+height*n.2,foot.2-height*n.1) =
      (foot.1+height*perp.1,foot.2+height*perp.2)
    apply Prod.ext <;> simp [perp]; ring
  have hperpDot : foot.1*perp.1+foot.2*perp.2=0 := by
    simpa [dot] using hperp
  have hnorm : sqNorm (vadd foot (vsmul height perp)) =
      sqNorm foot + height^2*sqNorm perp := by
    calc
      sqNorm (vadd foot (vsmul height perp)) =
          (foot.1^2+foot.2^2) +
            2*height*(foot.1*perp.1+foot.2*perp.2) +
            height^2*(perp.1^2+perp.2^2) := by
        dsimp [sqNorm,vadd,vsmul]
        ring
      _ = sqNorm foot + height^2*sqNorm perp := by
        rw [hperpDot,hperpnorm]
        dsimp [sqNorm]
        ring
  rw [hform,hnorm,hperpnorm,hsqrt]
  have hn' : sqNorm n ≠ 0 := by simpa [n] using hn
  rw [div_mul_cancel₀ _ hn']
  ring

noncomputable def pairHeightRadicand (z : Root.StressModel.Parameters) (i : Fin 12) : ℝ :=
  let a := Root.StressModel.centers z (pairFirst i)
  let b := Root.StressModel.centers z (pairSecond i)
  (z 8^2-sqNorm (vsmul (((sqNorm b-sqNorm a)/2)/sqNorm (vsub b a)) (vsub b a))) /
    sqNorm (vsub b a)
private theorem sqNormPoint_continuousAt (p : Point) :
    ContinuousAt (fun q : Point => sqNorm q) p := by
  unfold sqNorm
  fun_prop
private theorem vsubPair_continuousAt (p : Point × Point) :
    ContinuousAt (fun q : Point × Point => vsub q.1 q.2) p := by
  unfold vsub
  fun_prop
private theorem vsmulPair_continuousAt (p : ℝ × Point) :
    ContinuousAt (fun q : ℝ × Point => vsmul q.1 q.2) p := by
  unfold vsmul
  apply ContinuousAt.prodMk <;> fun_prop
lemma pairNormRootNe (i : Fin 12) :
    sqNorm (vsub (Root.StressModel.centers Root.StressModel.parameters (pairSecond i))
      (Root.StressModel.centers Root.StressModel.parameters (pairFirst i))) ≠ 0 := by
  have hor := chart_pair_orientation (exactRoot.t,exactRoot.R) exactRoot.inBox i
  have hseg : vsub (chartCenter (exactRoot.t,exactRoot.R) (pairSecond i))
      (chartCenter (exactRoot.t,exactRoot.R) (pairFirst i)) ≠ (0,0) := by
    intro hz
    rw [hz] at hor
    simp [cross] at hor
  have hn := sqNorm_pos _ hseg
  simpa [chartParameters_exactRoot,chartCenter] using ne_of_gt hn
lemma pairHeightRadicand_continuousAt (i : Fin 12) :
    ContinuousAt (fun z => pairHeightRadicand z i) Root.StressModel.parameters := by
  let A : Root.StressModel.Parameters → Point := fun z=>Root.StressModel.centers z (pairFirst i)
  let B : Root.StressModel.Parameters → Point := fun z=>Root.StressModel.centers z (pairSecond i)
  let N : Root.StressModel.Parameters → Point := fun z=>vsub (B z) (A z)
  let normN : Root.StressModel.Parameters → ℝ := fun z=>sqNorm (N z)
  let kfun : Root.StressModel.Parameters → ℝ := fun z=>(sqNorm (B z)-sqNorm (A z))/2
  let scale : Root.StressModel.Parameters → ℝ := fun z=>kfun z/normN z
  let foot : Root.StressModel.Parameters → Point := fun z=>vsmul (scale z) (N z)
  let num : Root.StressModel.Parameters → ℝ := fun z=>(z 8)^2-sqNorm (foot z)
  have hA : ContinuousAt A Root.StressModel.parameters := by
    simpa [A,chartParameters_exactRoot] using
      (stressCenter_differentiableAt (pairFirst i)).continuousAt
  have hB : ContinuousAt B Root.StressModel.parameters := by
    simpa [B,chartParameters_exactRoot] using
      (stressCenter_differentiableAt (pairSecond i)).continuousAt
  have hNmap : ContinuousAt (fun q : Point×Point=>vsub q.1 q.2)
      (B Root.StressModel.parameters,A Root.StressModel.parameters) :=
    vsubPair_continuousAt _
  have hpairAB : ContinuousAt (fun z => (B z,A z)) Root.StressModel.parameters :=
    hB.prodMk hA
  have hN : ContinuousAt N Root.StressModel.parameters := by
    change ContinuousAt (fun z=>vsub (B z) (A z)) Root.StressModel.parameters
    exact ContinuousAt.comp (f:=fun z : Root.StressModel.Parameters => (B z,A z))
      (x:=Root.StressModel.parameters) (g:=fun q : Point×Point => vsub q.1 q.2) hNmap hpairAB
  have hnormN : ContinuousAt normN Root.StressModel.parameters := by
    change ContinuousAt (fun z=>sqNorm (N z)) Root.StressModel.parameters
    exact ContinuousAt.comp (f:=N) (x:=Root.StressModel.parameters)
      (g:=sqNorm) (sqNormPoint_continuousAt (N Root.StressModel.parameters)) hN
  have hnormA : ContinuousAt (fun z=>sqNorm (A z)) Root.StressModel.parameters := by
    exact ContinuousAt.comp (f:=A) (x:=Root.StressModel.parameters)
      (g:=sqNorm) (sqNormPoint_continuousAt (A Root.StressModel.parameters)) hA
  have hnormB : ContinuousAt (fun z=>sqNorm (B z)) Root.StressModel.parameters := by
    exact ContinuousAt.comp (f:=B) (x:=Root.StressModel.parameters)
      (g:=sqNorm) (sqNormPoint_continuousAt (B Root.StressModel.parameters)) hB
  have hkfun : ContinuousAt kfun Root.StressModel.parameters := by
    dsimp [kfun]
    have hsub := hnormB.sub hnormA
    simpa using hsub.div_const 2
  have hn0 : normN Root.StressModel.parameters ≠0 := by
    have hpair := pairNormRootNe i
    simpa [normN,N,A,B] using hpair
  have hscale : ContinuousAt scale Root.StressModel.parameters := by
    dsimp [scale]
    exact hkfun.div₀ hnormN hn0
  have hfootPair : ContinuousAt (fun q : ℝ×Point=>vsmul q.1 q.2)
      (scale Root.StressModel.parameters,N Root.StressModel.parameters) := vsmulPair_continuousAt _
  have hscaleN : ContinuousAt (fun z => (scale z,N z)) Root.StressModel.parameters :=
    hscale.prodMk hN
  have hfoot : ContinuousAt foot Root.StressModel.parameters := by
    change ContinuousAt (fun z=>vsmul (scale z) (N z)) Root.StressModel.parameters
    exact ContinuousAt.comp (f:=fun z : Root.StressModel.Parameters => (scale z,N z))
      (x:=Root.StressModel.parameters) (g:=fun q : ℝ×Point => vsmul q.1 q.2) hfootPair hscaleN
  have hnormFoot : ContinuousAt (fun z=>sqNorm (foot z)) Root.StressModel.parameters :=
    ContinuousAt.comp (f:=foot) (x:=Root.StressModel.parameters) (g:=sqNorm)
      (sqNormPoint_continuousAt (foot Root.StressModel.parameters)) hfoot
  have hcoord8 : ContinuousAt (fun z : Root.StressModel.Parameters=>z 8) Root.StressModel.parameters :=
    continuousAt_apply 8 _
  have hnum : ContinuousAt num Root.StressModel.parameters := by
    dsimp [num]
    exact (hcoord8.pow 2).sub hnormFoot
  have hrad : ContinuousAt (fun z=>num z/normN z) Root.StressModel.parameters :=
    hnum.div₀ hnormN hn0
  simpa [pairHeightRadicand,A,B,N,normN,kfun,scale,foot,num] using hrad
lemma pairHeightRadicand_pos_eventually (i : Fin 12) (k : Fin 9) :
    ∀ᶠ t in 𝓝 (Root.StressModel.parameters k),
      0 < pairHeightRadicand (Function.update Root.StressModel.parameters k t) i := by
  let path : ℝ → Root.StressModel.Parameters := fun t => Function.update Root.StressModel.parameters k t
  have hu := update_hasDerivAt Root.StressModel.parameters k
  have hcont : ContinuousAt path (Root.StressModel.parameters k) := by
    simpa [path] using hu.continuousAt
  have hroot : 0 < pairHeightRadicand Root.StressModel.parameters i := by
    have hh := chart_boundary_height_pos (exactRoot.t,exactRoot.R) exactRoot.inBox
      exactRoot.stationary.1 i
    have hsqrt := Real.sqrt_pos.mp hh
    rw [← chartParameters_exactRoot]
    simpa [pairHeightRadicand,chartCenter,chartParameters] using hsqrt
  have hbase : path (Root.StressModel.parameters k) = Root.StressModel.parameters := by
    funext j
    simp [path]
  have hradcontRoot : ContinuousAt (fun z : Root.StressModel.Parameters => pairHeightRadicand z i)
      (path (Root.StressModel.parameters k)) := by
    rw [hbase]
    exact pairHeightRadicand_continuousAt i
  have hradcont := ContinuousAt.comp (f:=path) (x:=Root.StressModel.parameters k)
    (g:=fun z : Root.StressModel.Parameters => pairHeightRadicand z i) hradcontRoot hcont
  have hroot' : 0 < pairHeightRadicand (path (Root.StressModel.parameters k)) i := by
    simpa [path] using hroot
  exact hradcont.eventually (isOpen_Ioi.mem_nhds hroot')

lemma stress_anchor_circle_eventually (_h : Root.RootFiniteFacts) (k : Fin 9) (hk : k.val < 8)
    (i : Lower.Candidate.Anchor) :
    ∀ᶠ t in 𝓝 (Root.StressModel.parameters k),
      sqNorm (stressGraphPoint (Function.update Root.StressModel.parameters k t)
        (Lower.Candidate.anchorNode i)) = 1 := by
  let path : ℝ → Root.StressModel.Parameters := fun t => Function.update Root.StressModel.parameters k t
  have hgeom := root_stress_geometry_eventually k
  have hrad := pairHeightRadicand_pos_eventually (stressAnchorPair i) k
  filter_upwards [hgeom, hrad] with t hgeom_t hrad_t
  have hpair : sqNorm (vsub
      (Root.StressModel.centers (path t) (pairSecond (stressAnchorPair i)))
      (Root.StressModel.centers (path t) (pairFirst (stressAnchorPair i)))) ≠ 0 := by
    exact hgeom_t.2 (stressAnchorPair i)
  have hrad' : 0 ≤ pairHeightRadicand (path t) (stressAnchorPair i) :=
    le_of_lt hrad_t
  have hbnd := boundary_sqNorm
      (Root.StressModel.centers (path t) (pairFirst (stressAnchorPair i)))
      (Root.StressModel.centers (path t) (pairSecond (stressAnchorPair i)))
      (path t 8) hpair (by simpa [pairHeightRadicand] using hrad')
  have hk8 : k ≠ (8:Fin 9) := by
    intro he
    have := congrArg Fin.val he
    omega
  have h8k : (8:Fin 9) ≠ k := Ne.symm hk8
  have hR : path t 8 = Root.StressModel.parameters 8 := by
    simp [path, h8k]
  have hRval : Root.StressModel.parameters 8 = exactRoot.R := by simp [Root.StressModel.parameters]
  have hanchor := stressGraphPoint_anchor (path t) i
  rw [hanchor]
  have hscale : ∀ q : Point, sqNorm (vsmul radius (Lower.Candidate.rotateRight q)) =
      radius^2*sqNorm q := by
    intro q
    simp [sqNorm,vsmul,Lower.Candidate.rotateRight]
    ring
  rw [hscale, hbnd]
  rw [hR,hRval]
  have hmul := exactRoot.radius_mul_R
  dsimp [radius, DiskCovering.N16.Root.radius] at hmul ⊢
  nlinarith [hmul]

lemma sqNorm_hasDerivAt {X : ℝ → Point} {dX : Point} {t : ℝ}
    (hX1 : HasDerivAt (fun u => (X u).1) dX.1 t)
    (hX2 : HasDerivAt (fun u => (X u).2) dX.2 t) :
    HasDerivAt (fun u => sqNorm (X u)) (2*dot (X t) dX) t := by
  have hx := hX1.pow 2
  have hy := hX2.pow 2
  have hsum := hx.add hy
  have hfun : (fun u => sqNorm (X u)) =
      ((fun u => (X u).1)^2 + (fun u => (X u).2)^2) := by
    funext u
    rfl
  have hder : (2:ℝ)*(X t).1^(2-1)*dX.1+(2:ℝ)*(X t).2^(2-1)*dX.2 =
      2*dot (X t) dX := by
    norm_num
    dsimp [dot]
    ring
  rw [hfun]
  exact hsum.congr_deriv hder

theorem stress_anchor_tangent (h : Root.RootFiniteFacts) (k : Fin 9) (hk : k.val < 8)
    (i : Lower.Candidate.Anchor) :
    dot (Lower.Candidate.starAnchor i) (stressPointVelocity k (Lower.Candidate.anchorNode i)) = 0 := by
  let path : ℝ → Root.StressModel.Parameters := fun t => Function.update Root.StressModel.parameters k t
  let X : ℝ → Point := fun t => stressGraphPoint (path t) (Lower.Candidate.anchorNode i)
  have hX1 : HasDerivAt (fun t => (X t).1)
      (stressPointVelocity k (Lower.Candidate.anchorNode i)).1 (Root.StressModel.parameters k) := by
    simpa [X,path] using stressGraphPoint_update_fst_hasDerivAt h k (Lower.Candidate.anchorNode i)
  have hX2 : HasDerivAt (fun t => (X t).2)
      (stressPointVelocity k (Lower.Candidate.anchorNode i)).2 (Root.StressModel.parameters k) := by
    simpa [X,path] using stressGraphPoint_update_snd_hasDerivAt h k (Lower.Candidate.anchorNode i)
  have hSq := sqNorm_hasDerivAt hX1 hX2
  have hcircleEvent : ∀ᶠ t in 𝓝 (Root.StressModel.parameters k), sqNorm (X t)=1 := by
    simpa [X,path] using stress_anchor_circle_eventually h k hk i
  have hcircle : (fun t => sqNorm (X t)) =ᶠ[𝓝 (Root.StressModel.parameters k)] (fun _ => 1) := by
    filter_upwards [hcircleEvent] with t ht
    exact ht
  have hconst : HasDerivAt (fun _ : ℝ => (1:ℝ)) 0 (Root.StressModel.parameters k) :=
    hasDerivAt_const _ _
  have hSqConst := hSq.congr_of_eventuallyEq hcircle.symm
  have heq := hSqConst.unique hconst
  have hbase : X (Root.StressModel.parameters k) = Lower.Candidate.starAnchor i := by
    simpa [X,path] using (stressGraphPoint_root (Lower.Candidate.anchorNode i)).trans
      (Lower.Candidate.star_anchor_index i)
  rw [hbase] at heq
  nlinarith [heq]


private theorem dot_zero_of_cross_dot_zero {a b v : Point}
    (ha : sqNorm a ≠ 0) (hc : cross a b = 0) (hd : dot a v = 0) :
    dot b v = 0 := by
  have hane : a ≠ (0,0) := by
    intro hz
    subst a
    apply ha
    simp [sqNorm]
  have hap := sqNorm_pos a hane
  have hid : dot a b * dot a v + cross a b * cross a v = sqNorm a * dot b v := by
    dsimp [dot,cross,sqNorm]
    ring
  rw [hc,hd] at hid
  nlinarith

theorem root_anchor_force_work_zero_of_shape (h : Root.RootFiniteFacts)
    (k : Fin 9) (hk : k.val < 8) (i : Lower.Candidate.Anchor) :
    dot (divergence (fun e => (Lower.Candidate.Input.edges e).1)
      (fun e => (Lower.Candidate.Input.edges e).2)
      (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star)
      (Lower.Candidate.anchorNode i))
      (stressPointVelocity k (Lower.Candidate.anchorNode i)) = 0 := by
  have ht := stress_anchor_tangent h k hk i
  have hr := Root.boundary_anchor_radial h i
  have hn : sqNorm (Lower.Candidate.starAnchor i) ≠ 0 := by
    rw [Lower.Candidate.starAnchor_sqNorm h.regular i]
    norm_num
  exact dot_zero_of_cross_dot_zero hn hr ht

def mirrorXNode : Lower.Candidate.Node → Lower.Candidate.Node :=
  fun i => (#v[6,5,4,3,2,1,0,11,10,9,8,7,19,18,17,16,15,14,13,12,23,22,21,20,26,25,24,27,32,31,30,29,28,35,34,33,37,36] : Vector Lower.Candidate.Node 38)[i]
def mirrorXEdge : Fin 54 → Fin 54 :=
  fun i => (#v[18,17,16,15,14,13,12,23,22,21,20,19,6,5,4,3,2,1,0,11,10,9,8,7,37,36,38,33,35,34,31,30,32,27,29,28,25,24,26,45,46,47,43,42,44,39,40,41,52,51,53,49,48,50] : Vector (Fin 54) 54)[i]
def mirrorYNode : Lower.Candidate.Node → Lower.Candidate.Node :=
  fun i => (#v[0,11,10,9,8,7,6,5,4,3,2,1,13,12,23,22,21,20,19,18,17,16,15,14,24,27,26,25,28,35,34,33,32,31,30,29,36,37] : Vector Lower.Candidate.Node 38)[i]
def mirrorYEdge : Fin 54 → Fin 54 :=
  fun i => (#v[12,23,22,21,20,19,18,17,16,15,14,13,0,11,10,9,8,7,6,5,4,3,2,1,25,24,26,45,46,47,43,42,44,39,41,40,37,36,38,33,35,34,31,30,32,27,28,29,48,50,49,53,52,51] : Vector (Fin 54) 54)[i]
def mirrorXAnchor : Fin 12 → Fin 12 := ![6,5,4,3,2,1,0,11,10,9,8,7]
def mirrorXCenter : Fin 16 → Fin 16 :=
  fun i => (#v[7,6,5,4,3,2,1,0,11,10,9,8,14,13,12,15] : Vector (Fin 16) 16)[i]

theorem mirrorXNode_involutive (v : Lower.Candidate.Node) : mirrorXNode (mirrorXNode v) = v := by
  fin_cases v <;> decide
theorem mirrorXEdge_involutive (e : Fin 54) : mirrorXEdge (mirrorXEdge e) = e := by
  fin_cases e <;> decide
theorem mirrorXEdge_source (e : Fin 54) :
    (Lower.Candidate.Input.edges (mirrorXEdge e)).1 = mirrorXNode (Lower.Candidate.Input.edges e).1 := by
  fin_cases e <;> decide
theorem mirrorXEdge_target (e : Fin 54) :
    (Lower.Candidate.Input.edges (mirrorXEdge e)).2 = mirrorXNode (Lower.Candidate.Input.edges e).2 := by
  fin_cases e <;> decide

theorem candidate_star_mirrorX (v : Lower.Candidate.Node) :
    Lower.Candidate.star (mirrorXNode v) = mirrorX (Lower.Candidate.star v) := by
  fin_cases v <;>
    simp [Lower.Candidate.star, Lower.Candidate.starAnchor, Lower.Candidate.starCenter, Lower.Candidate.starWitness,
      Lower.Candidate.Input.centerOrder, normalizedCenters, rawCenters, 
      pointV, pointW, 
      mirrorX, Lower.Candidate.rotateRight, vsmul, radius, DiskCovering.N16.Root.radius, mirrorXNode]
  all_goals ring_nf

theorem mirrorXAnchor_next (i : Fin 12) :
    (⟨((mirrorXAnchor i).val+1)%12, by omega⟩ : Fin 16) =
      mirrorXCenter ⟨i.val, by omega⟩ := by
  fin_cases i <;> decide
theorem mirrorXAnchor_current (i : Fin 12) :
    (⟨mirrorXAnchor i, by omega⟩ : Fin 16) =
      mirrorXCenter ⟨(i.val+1)%12, by omega⟩ := by
  fin_cases i <;> decide

theorem candidate_starCenter_mirrorX (i : Fin 16) :
    Lower.Candidate.starCenter (mirrorXCenter i) = mirrorX (Lower.Candidate.starCenter i) := by
  have hnode : mirrorXNode (⟨12+i.val, by omega⟩ : Lower.Candidate.Node) =
      ⟨12+(mirrorXCenter i).val, by omega⟩ := by
    fin_cases i <;> decide
  have hs := candidate_star_mirrorX (⟨12+i.val,by omega⟩ : Lower.Candidate.Node)
  rw [hnode] at hs
  have h0 : ¬ 12+i.val < 12 := by omega
  have h1 : 12+i.val < 28 := by omega
  have h0' : ¬ 12+(mirrorXCenter i).val < 12 := by omega
  have h1' : 12+(mirrorXCenter i).val < 28 := by omega
  simpa [Lower.Candidate.star, Lower.Candidate.starCenter, h0, h1, h0', h1'] using hs

theorem candidate_starAnchor_mirrorX (i : Fin 12) :
    Lower.Candidate.starAnchor (mirrorXAnchor i) = mirrorX (Lower.Candidate.starAnchor i) := by
  have hnode : mirrorXNode (Lower.Candidate.anchorNode i) = Lower.Candidate.anchorNode (mirrorXAnchor i) := by
    fin_cases i <;> decide
  have hs := candidate_star_mirrorX (Lower.Candidate.anchorNode i)
  rw [hnode] at hs
  simpa [Lower.Candidate.star, Lower.Candidate.anchorNode] using hs

theorem cross_mirrorX_formula (a b : Point) :
    cross (mirrorX a) (mirrorX b) = -cross a b := by
  dsimp [mirrorX,cross]
  ring

theorem vsub_mirrorX_formula (a b : Point) :
    vsub (mirrorX a) (mirrorX b) = mirrorX (vsub a b) := by
  ext <;> simp [mirrorX,vsub]; ring

lemma boundaryAlpha_mirrorX (h : Root.RootFiniteFacts) (i : Fin 12) :
    Root.StressModel.boundaryAlpha (mirrorXAnchor i) = 1-Root.StressModel.boundaryAlpha i := by
  let cur : Fin 16 := ⟨i.val, by omega⟩
  let nxt : Fin 16 := ⟨(i.val+1)%12, by omega⟩
  let cur' : Fin 16 := ⟨(mirrorXAnchor i).val, by omega⟩
  let nxt' : Fin 16 := ⟨((mirrorXAnchor i).val+1)%12, by omega⟩
  have hA : Lower.Candidate.starAnchor (mirrorXAnchor i) = mirrorX (Lower.Candidate.starAnchor i) :=
    candidate_starAnchor_mirrorX i
  have hN : Lower.Candidate.starCenter nxt' = mirrorX (Lower.Candidate.starCenter cur) := by
    dsimp [nxt',cur]
    rw [mirrorXAnchor_next]
    exact candidate_starCenter_mirrorX cur
  have hC : Lower.Candidate.starCenter cur' = mirrorX (Lower.Candidate.starCenter nxt) := by
    dsimp [cur',nxt]
    rw [mirrorXAnchor_current]
    exact candidate_starCenter_mirrorX _
  have hden : cross (Lower.Candidate.starAnchor i)
      (vsub (Lower.Candidate.starCenter nxt) (Lower.Candidate.starCenter cur)) ≠ 0 := by
    intro hz
    have hzero : Root.StressModel.boundaryAlpha i = 0 := by
      dsimp [Root.StressModel.boundaryAlpha,cur,nxt]
      rw [hz]
      simp
    have hp := (h.boundary_positive i).1
    rw [hzero] at hp
    norm_num at hp
  have hnum : cross (mirrorX (Lower.Candidate.starAnchor i)) (mirrorX (Lower.Candidate.starCenter cur)) =
      -cross (Lower.Candidate.starAnchor i) (Lower.Candidate.starCenter cur) :=
    cross_mirrorX_formula _ _
  have hdenX : cross (mirrorX (Lower.Candidate.starAnchor i))
      (vsub (mirrorX (Lower.Candidate.starCenter cur)) (mirrorX (Lower.Candidate.starCenter nxt))) =
      cross (Lower.Candidate.starAnchor i)
        (vsub (Lower.Candidate.starCenter nxt) (Lower.Candidate.starCenter cur)) := by
    rw [vsub_mirrorX_formula]
    rw [cross_mirrorX_formula]
    simp [vsub,cross]; ring
  change cross (Lower.Candidate.starAnchor (mirrorXAnchor i)) (Lower.Candidate.starCenter nxt') /
      cross (Lower.Candidate.starAnchor (mirrorXAnchor i))
        (vsub (Lower.Candidate.starCenter nxt') (Lower.Candidate.starCenter cur')) =
    1 - (cross (Lower.Candidate.starAnchor i) (Lower.Candidate.starCenter nxt) /
      cross (Lower.Candidate.starAnchor i) (vsub (Lower.Candidate.starCenter nxt) (Lower.Candidate.starCenter cur)))
  rw [hA,hN,hC,hnum,hdenX]
  field_simp [hden]
  dsimp [cross,vsub]
  ring

def mirrorXFace : Fin 10 → Fin 10 := ![4,3,2,1,0,7,6,5,9,8]
def mirrorXFaceVertex : Fin 10 → Fin 3 → Fin 3 := ![
  ![1,0,2], ![0,2,1], ![1,0,2], ![0,2,1], ![1,0,2],
  ![0,1,2], ![1,0,2], ![0,1,2], ![1,0,2], ![1,0,2]]

def activeFaceVertex (i : Fin 10) (k : Fin 3) : Fin 16 :=
  if k.val=0 then ⟨(Lower.Candidate.Input.activeFaces i).1%16, by fin_cases i <;> decide⟩
  else if k.val=1 then ⟨(Lower.Candidate.Input.activeFaces i).2.1%16, by fin_cases i <;> decide⟩
  else ⟨(Lower.Candidate.Input.activeFaces i).2.2%16, by fin_cases i <;> decide⟩

theorem mirrorXFace_vertex_binding (i : Fin 10) (k : Fin 3) :
    activeFaceVertex (mirrorXFace i) (mirrorXFaceVertex i k) =
      mirrorXCenter (activeFaceVertex i k) := by
  fin_cases i <;> fin_cases k <;> decide

theorem mirrorXWitness_node (i : Fin 10) :
    mirrorXNode (⟨28+i.val, by omega⟩ : Lower.Candidate.Node) =
      ⟨28+(mirrorXFace i).val, by omega⟩ := by
  fin_cases i <;> decide

theorem candidate_starWitness_mirrorX (i : Fin 10) :
    Lower.Candidate.starWitness (mirrorXFace i) = mirrorX (Lower.Candidate.starWitness i) := by
  have hnode := mirrorXWitness_node i
  have hs := candidate_star_mirrorX (⟨28+i.val,by omega⟩ : Lower.Candidate.Node)
  rw [hnode] at hs
  have h0 : ¬(28+i.val < 12) := by omega
  have h1 : ¬(28+i.val < 28) := by omega
  have h0' : ¬(28+(mirrorXFace i).val < 12) := by omega
  have h1' : ¬(28+(mirrorXFace i).val < 28) := by omega
  simpa [Lower.Candidate.star,h0,h1,h0',h1'] using hs

lemma faceAlpha_den_ne (h : Root.RootFiniteFacts) (i : Fin 10) :
    cross (vsub (Lower.Candidate.starCenter ⟨(Lower.Candidate.Input.activeFaces i).2.1%16, by omega⟩)
      (Lower.Candidate.starCenter ⟨(Lower.Candidate.Input.activeFaces i).1%16, by omega⟩))
      (vsub (Lower.Candidate.starCenter ⟨(Lower.Candidate.Input.activeFaces i).2.2%16, by omega⟩)
        (Lower.Candidate.starCenter ⟨(Lower.Candidate.Input.activeFaces i).1%16, by omega⟩)) ≠ 0 := by
  let f := Lower.Candidate.Input.activeFaces i
  let a := Lower.Candidate.starCenter ⟨f.1%16, by omega⟩
  let b := Lower.Candidate.starCenter ⟨f.2.1%16, by omega⟩
  let c := Lower.Candidate.starCenter ⟨f.2.2%16, by omega⟩
  intro hd
  have hp := h.face_positive i ⟨0,by decide⟩
  have ha : Root.StressModel.faceAlpha i ⟨0,by decide⟩ = 0 := by
    simp [Root.StressModel.faceAlpha, hd]
  rw [ha] at hp
  norm_num at hp

def bary3 (a b c : Point) (α β γ : ℝ) : Point :=
  vadd (vadd (vsmul α a) (vsmul β b)) (vsmul γ c)
noncomputable def faceVertexPoint (i : Fin 10) (k : Fin 3) : Point :=
  Lower.Candidate.starCenter (activeFaceVertex i k)
noncomputable def faceAlphaBary (i : Fin 10) : Point :=
  bary3 (faceVertexPoint i 0) (faceVertexPoint i 1) (faceVertexPoint i 2)
    (Root.StressModel.faceAlpha i 0) (Root.StressModel.faceAlpha i 1) (Root.StressModel.faceAlpha i 2)
noncomputable def faceAlphaReindexedBary (i : Fin 10) : Point :=
  bary3 (faceVertexPoint (mirrorXFace i) (mirrorXFaceVertex i 0))
    (faceVertexPoint (mirrorXFace i) (mirrorXFaceVertex i 1))
    (faceVertexPoint (mirrorXFace i) (mirrorXFaceVertex i 2))
    (Root.StressModel.faceAlpha (mirrorXFace i) (mirrorXFaceVertex i 0))
    (Root.StressModel.faceAlpha (mirrorXFace i) (mirrorXFaceVertex i 1))
    (Root.StressModel.faceAlpha (mirrorXFace i) (mirrorXFaceVertex i 2))

theorem faceAlpha_reindex_bary (i : Fin 10) :
    faceAlphaReindexedBary i = faceAlphaBary (mirrorXFace i) := by
  fin_cases i <;>
    simp [faceAlphaReindexedBary, faceAlphaBary, faceVertexPoint, bary3,
      mirrorXFaceVertex, mirrorXFace, activeFaceVertex, Lower.Candidate.Input.activeFaces,
      vadd, vsmul, Root.StressModel.faceAlpha] <;> ring <;> trivial

private theorem mirrorX_vadd_formula (a b : Point) :
    mirrorX (vadd a b) = vadd (mirrorX a) (mirrorX b) := by
  ext <;> simp [mirrorX,vadd]; ring
private theorem mirrorX_vsmul_formula (r : ℝ) (a : Point) :
    mirrorX (vsmul r a) = vsmul r (mirrorX a) := by
  ext <;> simp [mirrorX,vsmul]
private theorem mirrorX_bary3 (a b c : Point) (α β γ : ℝ) :
    mirrorX (bary3 a b c α β γ) =
      bary3 (mirrorX a) (mirrorX b) (mirrorX c) α β γ := by
  simp [bary3, mirrorX_vadd_formula, mirrorX_vsmul_formula]

private theorem bary3_unique {a b c p : Point} {α β γ α' β' γ' : ℝ}
    (hs : α+β+γ=1) (hs' : α'+β'+γ'=1)
    (hp : bary3 a b c α β γ = p) (hp' : bary3 a b c α' β' γ' = p)
    (hden : cross (vsub b a) (vsub c a) ≠ 0) :
    α=α' ∧ β=β' ∧ γ=γ' := by
  let da := α-α'
  let db := β-β'
  let dc := γ-γ'
  have hsum : da+db+dc=0 := by dsimp [da,db,dc]; linarith
  have hpoint := hp.trans hp'.symm
  have hx := congrArg Prod.fst hpoint
  have hy := congrArg Prod.snd hpoint
  dsimp [bary3,vadd,vsmul] at hx hy
  have hlinx : da*(a.1-c.1)+db*(b.1-c.1)=0 := by
    dsimp [da,db,dc]
    linear_combination hx - c.1*hsum
  have hliny : da*(a.2-c.2)+db*(b.2-c.2)=0 := by
    dsimp [da,db,dc]
    linear_combination hy - c.2*hsum
  have hdet : cross (vsub a c) (vsub b c) = cross (vsub b a) (vsub c a) := by
    dsimp [cross,vsub]
    ring
  have hda : da*cross (vsub b a) (vsub c a)=0 := by
    rw [← hdet]
    dsimp [cross,vsub] at hlinx hliny ⊢
    linear_combination (b.2-c.2)*hlinx-(b.1-c.1)*hliny
  have hdb : db*cross (vsub b a) (vsub c a)=0 := by
    rw [← hdet]
    dsimp [cross,vsub] at hlinx hliny ⊢
    linear_combination -(a.2-c.2)*hlinx+(a.1-c.1)*hliny
  have hda0 : da=0 := (mul_eq_zero.mp hda).resolve_right hden
  have hdb0 : db=0 := (mul_eq_zero.mp hdb).resolve_right hden
  have hdc0 : dc=0 := by linarith [hsum,hda0,hdb0]
  constructor
  · dsimp [da] at hda0; linarith
  constructor
  · dsimp [db] at hdb0; linarith
  · dsimp [dc] at hdc0; linarith

theorem faceAlpha_mirrorX (h : Root.RootFiniteFacts) (i : Fin 10) (k : Fin 3) :
    Root.StressModel.faceAlpha (mirrorXFace i) (mirrorXFaceVertex i k) =
      Root.StressModel.faceAlpha i k := by
  let a := faceVertexPoint i 0
  let b := faceVertexPoint i 1
  let c := faceVertexPoint i 2
  let α := Root.StressModel.faceAlpha i 0
  let β := Root.StressModel.faceAlpha i 1
  let γ := Root.StressModel.faceAlpha i 2
  let α' := Root.StressModel.faceAlpha (mirrorXFace i) (mirrorXFaceVertex i 0)
  let β' := Root.StressModel.faceAlpha (mirrorXFace i) (mirrorXFaceVertex i 1)
  let γ' := Root.StressModel.faceAlpha (mirrorXFace i) (mirrorXFaceVertex i 2)
  have hsrc : faceAlphaBary i = Lower.Candidate.starWitness i := by
    simpa [faceAlphaBary, faceVertexPoint, activeFaceVertex, bary3] using
      Root.face_alpha_barycentric h i
  have hsum : α+β+γ=1 := by
    simpa [α,β,γ,Fin.sum_univ_succ,add_assoc] using Root.face_alpha_sum i
  have htarget : faceAlphaBary (mirrorXFace i)=Lower.Candidate.starWitness (mirrorXFace i) := by
    simpa [faceAlphaBary, faceVertexPoint, activeFaceVertex, bary3] using
      Root.face_alpha_barycentric h (mirrorXFace i)
  have htargetReorder : faceAlphaReindexedBary i=Lower.Candidate.starWitness (mirrorXFace i) := by
    rw [faceAlpha_reindex_bary]
    exact htarget
  rw [candidate_starWitness_mirrorX i] at htargetReorder
  have hvertices : ∀ j : Fin 3,
      faceVertexPoint (mirrorXFace i) (mirrorXFaceVertex i j)=mirrorX (faceVertexPoint i j) := by
    intro j
    simp only [faceVertexPoint]
    rw [mirrorXFace_vertex_binding]
    exact candidate_starCenter_mirrorX _
  have hpointB : bary3 (mirrorX a) (mirrorX b) (mirrorX c) α' β' γ' = mirrorX (Lower.Candidate.starWitness i) := by
    simpa [faceAlphaReindexedBary, a,b,c,α',β',γ',hvertices] using htargetReorder
  have hpointA : bary3 (mirrorX a) (mirrorX b) (mirrorX c) α β γ = mirrorX (Lower.Candidate.starWitness i) := by
    have hm := congrArg mirrorX hsrc
    simpa [faceAlphaBary,a,b,c,α,β,γ,mirrorX_bary3] using hm
  have hsum' : α'+β'+γ'=1 := by
    have hs := Root.face_alpha_sum (mirrorXFace i)
    fin_cases i <;>
      simp [α',β',γ',mirrorXFaceVertex,Fin.sum_univ_succ,add_assoc] at hs ⊢ <;>
      linarith
  have hden0 : cross (vsub b a) (vsub c a) ≠ 0 := by
    simpa [a,b,c,faceVertexPoint,activeFaceVertex] using faceAlpha_den_ne h i
  have hden : cross (vsub (mirrorX b) (mirrorX a))
      (vsub (mirrorX c) (mirrorX a)) ≠ 0 := by
    have hx : cross (vsub (mirrorX b) (mirrorX a)) (vsub (mirrorX c) (mirrorX a)) =
        -cross (vsub b a) (vsub c a) := by
      rw [vsub_mirrorX_formula,vsub_mirrorX_formula,cross_mirrorX_formula]
    rw [hx]
    exact neg_ne_zero.mpr hden0
  have hu := bary3_unique hsum hsum' hpointA hpointB hden
  fin_cases k <;> simp [α,β,γ,α',β',γ',mirrorXFaceVertex] at hu ⊢ <;> linarith


def mirrorYAnchor : Fin 12 → Fin 12 := ![0,11,10,9,8,7,6,5,4,3,2,1]
def mirrorYCenter : Fin 16 → Fin 16 :=
  fun i => (#v[1,0,11,10,9,8,7,6,5,4,3,2,12,15,14,13] : Vector (Fin 16) 16)[i]
def mirrorYFace : Fin 10 → Fin 10 := ![0,7,6,5,4,3,2,1,8,9]
def mirrorYFaceVertex : Fin 10 → Fin 3 → Fin 3 := ![
  ![1,0,2], ![0,1,2], ![1,0,2], ![0,2,1], ![1,0,2],
  ![0,2,1], ![1,0,2], ![0,1,2], ![0,2,1], ![2,1,0]]

theorem mirrorYNode_involutive (v : Lower.Candidate.Node) : mirrorYNode (mirrorYNode v) = v := by
  fin_cases v <;> decide
theorem mirrorYEdge_involutive (e : Fin 54) : mirrorYEdge (mirrorYEdge e) = e := by
  fin_cases e <;> decide
theorem mirrorYEdge_source (e : Fin 54) :
    (Lower.Candidate.Input.edges (mirrorYEdge e)).1 = mirrorYNode (Lower.Candidate.Input.edges e).1 := by
  fin_cases e <;> decide
theorem mirrorYEdge_target (e : Fin 54) :
    (Lower.Candidate.Input.edges (mirrorYEdge e)).2 = mirrorYNode (Lower.Candidate.Input.edges e).2 := by
  fin_cases e <;> decide

theorem candidate_star_mirrorY (v : Lower.Candidate.Node) :
    Lower.Candidate.star (mirrorYNode v) = mirrorY (Lower.Candidate.star v) := by
  fin_cases v <;>
    simp [Lower.Candidate.star, Lower.Candidate.starAnchor, Lower.Candidate.starCenter, Lower.Candidate.starWitness,
      Lower.Candidate.Input.centerOrder, normalizedCenters, rawCenters, 
      pointV, pointW, 
      mirrorY, Lower.Candidate.rotateRight, vsmul, radius, DiskCovering.N16.Root.radius, mirrorYNode]

theorem candidate_starCenter_mirrorY (i : Fin 16) :
    Lower.Candidate.starCenter (mirrorYCenter i) = mirrorY (Lower.Candidate.starCenter i) := by
  have hnode : mirrorYNode (⟨12+i.val, by omega⟩ : Lower.Candidate.Node) =
      ⟨12+(mirrorYCenter i).val, by omega⟩ := by
    fin_cases i <;> decide
  have hs := candidate_star_mirrorY (⟨12+i.val,by omega⟩ : Lower.Candidate.Node)
  rw [hnode] at hs
  have h0 : ¬ 12+i.val < 12 := by omega
  have h1 : 12+i.val < 28 := by omega
  have h0' : ¬ 12+(mirrorYCenter i).val < 12 := by omega
  have h1' : 12+(mirrorYCenter i).val < 28 := by omega
  simpa [Lower.Candidate.star, Lower.Candidate.starCenter, h0, h1, h0', h1'] using hs

theorem candidate_starAnchor_mirrorY (i : Fin 12) :
    Lower.Candidate.starAnchor (mirrorYAnchor i) = mirrorY (Lower.Candidate.starAnchor i) := by
  have hnode : mirrorYNode (Lower.Candidate.anchorNode i) = Lower.Candidate.anchorNode (mirrorYAnchor i) := by
    fin_cases i <;> decide
  have hs := candidate_star_mirrorY (Lower.Candidate.anchorNode i)
  rw [hnode] at hs
  simpa [Lower.Candidate.star, Lower.Candidate.anchorNode] using hs

theorem cross_mirrorY_formula (a b : Point) :
    cross (mirrorY a) (mirrorY b) = -cross a b := by
  dsimp [mirrorY,cross]
  ring
theorem vsub_mirrorY_formula (a b : Point) :
    vsub (mirrorY a) (mirrorY b) = mirrorY (vsub a b) := by
  ext <;> simp [mirrorY,vsub]; ring

theorem mirrorYAnchor_next (i : Fin 12) :
    (⟨((mirrorYAnchor i).val+1)%12, by omega⟩ : Fin 16) =
      mirrorYCenter ⟨i.val, by omega⟩ := by
  fin_cases i <;> decide
theorem mirrorYAnchor_current (i : Fin 12) :
    (⟨mirrorYAnchor i, by omega⟩ : Fin 16) =
      mirrorYCenter ⟨(i.val+1)%12, by omega⟩ := by
  fin_cases i <;> decide

lemma boundaryAlpha_mirrorY (h : Root.RootFiniteFacts) (i : Fin 12) :
    Root.StressModel.boundaryAlpha (mirrorYAnchor i) = 1-Root.StressModel.boundaryAlpha i := by
  let cur : Fin 16 := ⟨i.val, by omega⟩
  let nxt : Fin 16 := ⟨(i.val+1)%12, by omega⟩
  let cur' : Fin 16 := ⟨(mirrorYAnchor i).val, by omega⟩
  let nxt' : Fin 16 := ⟨((mirrorYAnchor i).val+1)%12, by omega⟩
  have hA : Lower.Candidate.starAnchor (mirrorYAnchor i) = mirrorY (Lower.Candidate.starAnchor i) :=
    candidate_starAnchor_mirrorY i
  have hN : Lower.Candidate.starCenter nxt' = mirrorY (Lower.Candidate.starCenter cur) := by
    dsimp [nxt',cur]
    rw [mirrorYAnchor_next]
    exact candidate_starCenter_mirrorY cur
  have hC : Lower.Candidate.starCenter cur' = mirrorY (Lower.Candidate.starCenter nxt) := by
    dsimp [cur',nxt]
    rw [mirrorYAnchor_current]
    exact candidate_starCenter_mirrorY _
  have hden : cross (Lower.Candidate.starAnchor i)
      (vsub (Lower.Candidate.starCenter nxt) (Lower.Candidate.starCenter cur)) ≠ 0 := by
    intro hz
    have hzero : Root.StressModel.boundaryAlpha i = 0 := by
      dsimp [Root.StressModel.boundaryAlpha,cur,nxt]
      rw [hz]
      simp
    have hp := (h.boundary_positive i).1
    rw [hzero] at hp
    norm_num at hp
  have hnum : cross (mirrorY (Lower.Candidate.starAnchor i)) (mirrorY (Lower.Candidate.starCenter cur)) =
      -cross (Lower.Candidate.starAnchor i) (Lower.Candidate.starCenter cur) :=
    cross_mirrorY_formula _ _
  have hdenY : cross (mirrorY (Lower.Candidate.starAnchor i))
      (vsub (mirrorY (Lower.Candidate.starCenter cur)) (mirrorY (Lower.Candidate.starCenter nxt))) =
      cross (Lower.Candidate.starAnchor i)
        (vsub (Lower.Candidate.starCenter nxt) (Lower.Candidate.starCenter cur)) := by
    rw [vsub_mirrorY_formula]
    rw [cross_mirrorY_formula]
    simp [vsub,cross]; ring
  change cross (Lower.Candidate.starAnchor (mirrorYAnchor i)) (Lower.Candidate.starCenter nxt') /
      cross (Lower.Candidate.starAnchor (mirrorYAnchor i))
        (vsub (Lower.Candidate.starCenter nxt') (Lower.Candidate.starCenter cur')) =
    1 - (cross (Lower.Candidate.starAnchor i) (Lower.Candidate.starCenter nxt) /
      cross (Lower.Candidate.starAnchor i) (vsub (Lower.Candidate.starCenter nxt) (Lower.Candidate.starCenter cur)))
  rw [hA,hN,hC,hnum,hdenY]
  field_simp [hden]
  dsimp [cross,vsub]
  ring

theorem mirrorYFace_vertex_binding (i : Fin 10) (k : Fin 3) :
    activeFaceVertex (mirrorYFace i) (mirrorYFaceVertex i k) =
      mirrorYCenter (activeFaceVertex i k) := by
  fin_cases i <;> fin_cases k <;> decide
theorem mirrorYWitness_node (i : Fin 10) :
    mirrorYNode (⟨28+i.val, by omega⟩ : Lower.Candidate.Node) =
      ⟨28+(mirrorYFace i).val, by omega⟩ := by
  fin_cases i <;> decide
theorem candidate_starWitness_mirrorY (i : Fin 10) :
    Lower.Candidate.starWitness (mirrorYFace i) = mirrorY (Lower.Candidate.starWitness i) := by
  have hnode := mirrorYWitness_node i
  have hs := candidate_star_mirrorY (⟨28+i.val,by omega⟩ : Lower.Candidate.Node)
  rw [hnode] at hs
  have h0 : ¬(28+i.val < 12) := by omega
  have h1 : ¬(28+i.val < 28) := by omega
  have h0' : ¬(28+(mirrorYFace i).val < 12) := by omega
  have h1' : ¬(28+(mirrorYFace i).val < 28) := by omega
  simpa [Lower.Candidate.star,h0,h1,h0',h1'] using hs

noncomputable def faceAlphaYReindexedBary (i : Fin 10) : Point :=
  bary3 (faceVertexPoint (mirrorYFace i) (mirrorYFaceVertex i 0))
    (faceVertexPoint (mirrorYFace i) (mirrorYFaceVertex i 1))
    (faceVertexPoint (mirrorYFace i) (mirrorYFaceVertex i 2))
    (Root.StressModel.faceAlpha (mirrorYFace i) (mirrorYFaceVertex i 0))
    (Root.StressModel.faceAlpha (mirrorYFace i) (mirrorYFaceVertex i 1))
    (Root.StressModel.faceAlpha (mirrorYFace i) (mirrorYFaceVertex i 2))
theorem faceAlphaY_reindex_bary (i : Fin 10) :
    faceAlphaYReindexedBary i=faceAlphaBary (mirrorYFace i) := by
  fin_cases i <;>
    simp [faceAlphaYReindexedBary,faceAlphaBary,faceVertexPoint,bary3,
      mirrorYFaceVertex,mirrorYFace,activeFaceVertex,Lower.Candidate.Input.activeFaces,
      vadd,vsmul,Root.StressModel.faceAlpha] <;> ring <;> trivial

private theorem mirrorY_vadd_formula (a b : Point) :
    mirrorY (vadd a b) = vadd (mirrorY a) (mirrorY b) := by
  ext <;> simp [mirrorY,vadd]; ring
private theorem mirrorY_vsmul_formula (r : ℝ) (a : Point) :
    mirrorY (vsmul r a) = vsmul r (mirrorY a) := by
  ext <;> simp [mirrorY,vsmul]
private theorem mirrorY_bary3 (a b c : Point) (α β γ : ℝ) :
    mirrorY (bary3 a b c α β γ) =
      bary3 (mirrorY a) (mirrorY b) (mirrorY c) α β γ := by
  simp [bary3,mirrorY_vadd_formula,mirrorY_vsmul_formula]

theorem faceAlpha_mirrorY (h : Root.RootFiniteFacts) (i : Fin 10) (k : Fin 3) :
    Root.StressModel.faceAlpha (mirrorYFace i) (mirrorYFaceVertex i k) = Root.StressModel.faceAlpha i k := by
  let a := faceVertexPoint i 0
  let b := faceVertexPoint i 1
  let c := faceVertexPoint i 2
  let α := Root.StressModel.faceAlpha i 0
  let β := Root.StressModel.faceAlpha i 1
  let γ := Root.StressModel.faceAlpha i 2
  let α' := Root.StressModel.faceAlpha (mirrorYFace i) (mirrorYFaceVertex i 0)
  let β' := Root.StressModel.faceAlpha (mirrorYFace i) (mirrorYFaceVertex i 1)
  let γ' := Root.StressModel.faceAlpha (mirrorYFace i) (mirrorYFaceVertex i 2)
  have hsrc : faceAlphaBary i=Lower.Candidate.starWitness i := by
    simpa [faceAlphaBary,faceVertexPoint,activeFaceVertex,bary3] using
      Root.face_alpha_barycentric h i
  have hsum : α+β+γ=1 := by
    simpa [α,β,γ,Fin.sum_univ_succ,add_assoc] using Root.face_alpha_sum i
  have htarget : faceAlphaBary (mirrorYFace i)=Lower.Candidate.starWitness (mirrorYFace i) := by
    simpa [faceAlphaBary,faceVertexPoint,activeFaceVertex,bary3] using
      Root.face_alpha_barycentric h (mirrorYFace i)
  have htargetReorder : faceAlphaYReindexedBary i=Lower.Candidate.starWitness (mirrorYFace i) := by
    rw [faceAlphaY_reindex_bary]
    exact htarget
  rw [candidate_starWitness_mirrorY i] at htargetReorder
  have hvertices : ∀ j : Fin 3,
      faceVertexPoint (mirrorYFace i) (mirrorYFaceVertex i j)=mirrorY (faceVertexPoint i j) := by
    intro j
    simp only [faceVertexPoint]
    rw [mirrorYFace_vertex_binding]
    exact candidate_starCenter_mirrorY _
  have hpointB : bary3 (mirrorY a) (mirrorY b) (mirrorY c) α' β' γ' = mirrorY (Lower.Candidate.starWitness i) := by
    simpa [faceAlphaYReindexedBary,a,b,c,α',β',γ',hvertices] using htargetReorder
  have hpointA : bary3 (mirrorY a) (mirrorY b) (mirrorY c) α β γ = mirrorY (Lower.Candidate.starWitness i) := by
    have hm := congrArg mirrorY hsrc
    simpa [faceAlphaBary,a,b,c,α,β,γ,mirrorY_bary3] using hm
  have hsum' : α'+β'+γ'=1 := by
    have hs := Root.face_alpha_sum (mirrorYFace i)
    fin_cases i <;>
      simp [α',β',γ',mirrorYFaceVertex,Fin.sum_univ_succ,add_assoc] at hs ⊢ <;>
      linarith
  have hden0 : cross (vsub b a) (vsub c a) ≠ 0 := by
    simpa [a,b,c,faceVertexPoint,activeFaceVertex] using faceAlpha_den_ne h i
  have hden : cross (vsub (mirrorY b) (mirrorY a))
      (vsub (mirrorY c) (mirrorY a)) ≠ 0 := by
    have hx : cross (vsub (mirrorY b) (mirrorY a)) (vsub (mirrorY c) (mirrorY a)) =
        -cross (vsub b a) (vsub c a) := by
      rw [vsub_mirrorY_formula,vsub_mirrorY_formula,cross_mirrorY_formula]
    rw [hx]
    exact neg_ne_zero.mpr hden0
  have hu := bary3_unique hsum hsum' hpointA hpointB hden
  fin_cases k <;> simp [α,β,γ,α',β',γ',mirrorYFaceVertex] at hu ⊢ <;> linarith



theorem mirrorYAnchor_involutive (i : Fin 12) : mirrorYAnchor (mirrorYAnchor i)=i := by
  fin_cases i <;> decide
theorem boundary_orbit_mirrorY (i : Fin 12) :
    Lower.Candidate.Input.boundaryOrbits (mirrorYAnchor i)=Lower.Candidate.Input.boundaryOrbits i := by
  fin_cases i <;> decide
theorem face_orbit_mirrorY (i : Fin 10) :
    Lower.Candidate.Input.faceOrbits (mirrorYFace i)=Lower.Candidate.Input.faceOrbits i := by
  fin_cases i <;> decide
theorem mirrorYEdge_boundary0 (i : Fin 12) :
    mirrorYEdge (Root.boundaryEdge0 i) =
      Root.boundaryEdge1 (mirrorYAnchor i) := by
  fin_cases i <;> decide
theorem mirrorYEdge_boundary1 (i : Fin 12) :
    mirrorYEdge (Root.boundaryEdge1 i) =
      Root.boundaryEdge0 (mirrorYAnchor i) := by
  fin_cases i <;> decide
theorem mirrorYEdge_faceEdge (i : Fin 10) (j : Fin 3) :
    mirrorYEdge (Root.faceEdge i j) =
      Root.faceEdge (mirrorYFace i) (mirrorYFaceVertex i j) := by
  fin_cases i <;> fin_cases j <;> decide

theorem boundary_weights_mirrorY (h : Root.RootFiniteFacts) (i : Fin 12) :
    Root.StressModel.weights (Root.boundaryEdge1 (mirrorYAnchor i)) =
      Root.StressModel.weights (Root.boundaryEdge0 i) := by
  rw [Root.boundary_edge1_weight,Root.boundary_edge0_weight]
  rw [boundary_orbit_mirrorY,boundaryAlpha_mirrorY h i]
  ring
theorem boundary_weights_mirrorY_reverse (h : Root.RootFiniteFacts) (i : Fin 12) :
    Root.StressModel.weights (Root.boundaryEdge0 (mirrorYAnchor i)) =
      Root.StressModel.weights (Root.boundaryEdge1 i) := by
  simpa [mirrorYAnchor_involutive] using (boundary_weights_mirrorY h (mirrorYAnchor i)).symm
theorem face_weights_mirrorY (h : Root.RootFiniteFacts) (i : Fin 10) (j : Fin 3) :
    Root.StressModel.weights (Root.faceEdge (mirrorYFace i) (mirrorYFaceVertex i j)) =
      Root.StressModel.weights (Root.faceEdge i j) := by
  rw [Root.face_edge_weight,Root.face_edge_weight]
  rw [face_orbit_mirrorY,faceAlpha_mirrorY h i j]
theorem weights_mirrorY (h : Root.RootFiniteFacts) (e : Fin 54) :
    Root.StressModel.weights (mirrorYEdge e) = Root.StressModel.weights e := by
  by_cases h0 : e.val<12
  · let i : Fin 12 := ⟨e.val,h0⟩
    have he : e=Root.boundaryEdge0 i := by
      apply Fin.ext
      simp [i,Root.boundaryEdge0]
    rw [he,mirrorYEdge_boundary0]
    exact boundary_weights_mirrorY h i
  · by_cases h1 : e.val<24
    · let i : Fin 12 := ⟨e.val-12,by omega⟩
      have he : e=Root.boundaryEdge1 i := by
        apply Fin.ext
        simp [i,Root.boundaryEdge1]
        omega
      rw [he,mirrorYEdge_boundary1]
      exact boundary_weights_mirrorY_reverse h i
    · let i : Fin 10 := ⟨(e.val-24)/3,by omega⟩
      let j : Fin 3 := ⟨(e.val-24)%3,Nat.mod_lt _ (by decide)⟩
      have he : e=Root.faceEdge i j := by
        apply Fin.ext
        simp [i,j,Root.faceEdge]
        omega
      rw [he,mirrorYEdge_faceEdge]
      exact face_weights_mirrorY h i j

theorem mirrorXAnchor_involutive (i : Fin 12) : mirrorXAnchor (mirrorXAnchor i)=i := by
  fin_cases i <;> decide
theorem boundary_orbit_mirrorX (i : Fin 12) :
    Lower.Candidate.Input.boundaryOrbits (mirrorXAnchor i)=Lower.Candidate.Input.boundaryOrbits i := by
  fin_cases i <;> decide
theorem face_orbit_mirrorX (i : Fin 10) :
    Lower.Candidate.Input.faceOrbits (mirrorXFace i)=Lower.Candidate.Input.faceOrbits i := by
  fin_cases i <;> decide
theorem mirrorXEdge_boundary0 (i : Fin 12) :
    mirrorXEdge (Root.boundaryEdge0 i) =
      Root.boundaryEdge1 (mirrorXAnchor i) := by
  fin_cases i <;> decide
theorem mirrorXEdge_boundary1 (i : Fin 12) :
    mirrorXEdge (Root.boundaryEdge1 i) =
      Root.boundaryEdge0 (mirrorXAnchor i) := by
  fin_cases i <;> decide
theorem mirrorXEdge_faceEdge (i : Fin 10) (j : Fin 3) :
    mirrorXEdge (Root.faceEdge i j) =
      Root.faceEdge (mirrorXFace i) (mirrorXFaceVertex i j) := by
  fin_cases i <;> fin_cases j <;> decide

theorem boundary_weights_mirrorX (h : Root.RootFiniteFacts) (i : Fin 12) :
    Root.StressModel.weights (Root.boundaryEdge1 (mirrorXAnchor i)) =
      Root.StressModel.weights (Root.boundaryEdge0 i) := by
  rw [Root.boundary_edge1_weight, Root.boundary_edge0_weight]
  rw [boundary_orbit_mirrorX, boundaryAlpha_mirrorX h i]
  ring
theorem boundary_weights_mirrorX_reverse (h : Root.RootFiniteFacts) (i : Fin 12) :
    Root.StressModel.weights (Root.boundaryEdge0 (mirrorXAnchor i)) =
      Root.StressModel.weights (Root.boundaryEdge1 i) := by
  simpa [mirrorXAnchor_involutive] using (boundary_weights_mirrorX h (mirrorXAnchor i)).symm
theorem face_weights_mirrorX (h : Root.RootFiniteFacts) (i : Fin 10) (j : Fin 3) :
    Root.StressModel.weights (Root.faceEdge (mirrorXFace i) (mirrorXFaceVertex i j)) =
      Root.StressModel.weights (Root.faceEdge i j) := by
  rw [Root.face_edge_weight, Root.face_edge_weight]
  rw [face_orbit_mirrorX, faceAlpha_mirrorX h i j]

theorem weights_mirrorX (h : Root.RootFiniteFacts) (e : Fin 54) :
    Root.StressModel.weights (mirrorXEdge e) = Root.StressModel.weights e := by
  by_cases h0 : e.val < 12
  · let i : Fin 12 := ⟨e.val,h0⟩
    have he : e=Root.boundaryEdge0 i := by
      apply Fin.ext
      simp [i,Root.boundaryEdge0]
    rw [he, mirrorXEdge_boundary0]
    exact boundary_weights_mirrorX h i
  · by_cases h1 : e.val < 24
    · let i : Fin 12 := ⟨e.val-12,by omega⟩
      have he : e=Root.boundaryEdge1 i := by
        apply Fin.ext
        simp [i,Root.boundaryEdge1]
        omega
      rw [he,mirrorXEdge_boundary1]
      exact boundary_weights_mirrorX_reverse h i
    · let i : Fin 10 := ⟨(e.val-24)/3,by omega⟩
      let j : Fin 3 := ⟨(e.val-24)%3,Nat.mod_lt _ (by decide)⟩
      have he : e=Root.faceEdge i j := by
        apply Fin.ext
        simp [i,j,Root.faceEdge]
        omega
      rw [he,mirrorXEdge_faceEdge]
      exact face_weights_mirrorX h i j


theorem weightedForce_mirrorX_root (h : Root.RootFiniteFacts) (e : Lower.Candidate.Edge) :
    weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star (mirrorXEdge e) =
      mirrorX (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e) := by
  simp [weightedForce,mirrorXEdge_source,mirrorXEdge_target,weights_mirrorX h,
    candidate_star_mirrorX,vsmul,vsub,mirrorX]
  ring

private noncomputable def sourceX (v : Lower.Candidate.Node) : ℝ :=
  ∑ e : Lower.Candidate.Edge, if (Lower.Candidate.Input.edges e).1=v then
    (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e).1 else 0
private noncomputable def targetX (v : Lower.Candidate.Node) : ℝ :=
  ∑ e : Lower.Candidate.Edge, if (Lower.Candidate.Input.edges e).2=v then
    (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e).1 else 0
private noncomputable def sourceY (v : Lower.Candidate.Node) : ℝ :=
  ∑ e : Lower.Candidate.Edge, if (Lower.Candidate.Input.edges e).1=v then
    (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e).2 else 0
private noncomputable def targetY (v : Lower.Candidate.Node) : ℝ :=
  ∑ e : Lower.Candidate.Edge, if (Lower.Candidate.Input.edges e).2=v then
    (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e).2 else 0

private theorem mirrorXEdge_bijective : Function.Bijective mirrorXEdge := by
  constructor
  · intro a b hab
    calc a = mirrorXEdge (mirrorXEdge a) := (mirrorXEdge_involutive a).symm
      _ = mirrorXEdge (mirrorXEdge b) := congrArg mirrorXEdge hab
      _ = b := mirrorXEdge_involutive b
  · intro b
    exact ⟨mirrorXEdge b,mirrorXEdge_involutive b⟩

private theorem mirrorX_source_condition (v : Lower.Candidate.Node) (e : Lower.Candidate.Edge) :
    (Lower.Candidate.Input.edges (mirrorXEdge e)).1 = mirrorXNode v ↔
    (Lower.Candidate.Input.edges e).1 = v := by
  constructor
  · intro hh
    have hs := mirrorXEdge_source (mirrorXEdge e)
    rw [mirrorXEdge_involutive] at hs
    rw [hh,mirrorXNode_involutive] at hs
    exact hs
  · intro hh
    rw [mirrorXEdge_source,hh]

private theorem mirrorX_target_condition (v : Lower.Candidate.Node) (e : Lower.Candidate.Edge) :
    (Lower.Candidate.Input.edges (mirrorXEdge e)).2 = mirrorXNode v ↔
    (Lower.Candidate.Input.edges e).2 = v := by
  constructor
  · intro hh
    have ht := mirrorXEdge_target (mirrorXEdge e)
    rw [mirrorXEdge_involutive] at ht
    rw [hh,mirrorXNode_involutive] at ht
    exact ht
  · intro hh
    rw [mirrorXEdge_target,hh]

private theorem sourceX_mirrorX (h : Root.RootFiniteFacts) (v : Lower.Candidate.Node) :
    sourceX (mirrorXNode v) = -sourceX v := by
  unfold sourceX
  calc
    _ = ∑ e : Lower.Candidate.Edge,
        if (Lower.Candidate.Input.edges (mirrorXEdge e)).1 = mirrorXNode v then
          (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star
            (mirrorXEdge e)).1 else 0 := by
      symm
      apply Finset.sum_bijective mirrorXEdge mirrorXEdge_bijective (by simp)
      intro e he
      simp
    _ = ∑ e : Lower.Candidate.Edge,
        if (Lower.Candidate.Input.edges e).1 = v then
          -(weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e).1 else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      have hc := mirrorX_source_condition v e
      have hf := congrArg Prod.fst (weightedForce_mirrorX_root h e)
      by_cases hh : (Lower.Candidate.Input.edges e).1=v
      · simp [hc,hh,hf,mirrorX]
      · simp [hc,hh]
    _ = -sourceX v := by
      rw [show (∑ e : Lower.Candidate.Edge, if (Lower.Candidate.Input.edges e).1=v then
          -(weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e).1 else 0) =
        ∑ e : Lower.Candidate.Edge, (-1)*(if (Lower.Candidate.Input.edges e).1=v then
          (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e).1 else 0) by
        apply Finset.sum_congr rfl
        intro e he
        by_cases hh : (Lower.Candidate.Input.edges e).1=v <;> simp [hh]]
      rw [← Finset.mul_sum]
      simp [sourceX]

private theorem targetX_mirrorX (h : Root.RootFiniteFacts) (v : Lower.Candidate.Node) :
    targetX (mirrorXNode v) = -targetX v := by
  unfold targetX
  calc
    _ = ∑ e : Lower.Candidate.Edge,
        if (Lower.Candidate.Input.edges (mirrorXEdge e)).2 = mirrorXNode v then
          (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star
            (mirrorXEdge e)).1 else 0 := by
      symm
      apply Finset.sum_bijective mirrorXEdge mirrorXEdge_bijective (by simp)
      intro e he
      simp
    _ = ∑ e : Lower.Candidate.Edge,
        if (Lower.Candidate.Input.edges e).2 = v then
          -(weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e).1 else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      have hc := mirrorX_target_condition v e
      have hf := congrArg Prod.fst (weightedForce_mirrorX_root h e)
      by_cases hh : (Lower.Candidate.Input.edges e).2=v
      · simp [hc,hh,hf,mirrorX]
      · simp [hc,hh]
    _ = -targetX v := by
      rw [show (∑ e : Lower.Candidate.Edge, if (Lower.Candidate.Input.edges e).2=v then
          -(weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e).1 else 0) =
        ∑ e : Lower.Candidate.Edge, (-1)*(if (Lower.Candidate.Input.edges e).2=v then
          (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e).1 else 0) by
        apply Finset.sum_congr rfl
        intro e he
        by_cases hh : (Lower.Candidate.Input.edges e).2=v <;> simp [hh]]
      rw [← Finset.mul_sum]
      simp [targetX]

private theorem sourceY_mirrorX (h : Root.RootFiniteFacts) (v : Lower.Candidate.Node) :
    sourceY (mirrorXNode v) = sourceY v := by
  unfold sourceY
  calc
    _ = ∑ e : Lower.Candidate.Edge,
        if (Lower.Candidate.Input.edges (mirrorXEdge e)).1 = mirrorXNode v then
          (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star
            (mirrorXEdge e)).2 else 0 := by
      symm
      apply Finset.sum_bijective mirrorXEdge mirrorXEdge_bijective (by simp)
      intro e he
      simp
    _ = ∑ e : Lower.Candidate.Edge,
        if (Lower.Candidate.Input.edges e).1 = v then
          (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e).2 else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      have hc := mirrorX_source_condition v e
      have hf := congrArg Prod.snd (weightedForce_mirrorX_root h e)
      by_cases hh : (Lower.Candidate.Input.edges e).1=v
      · simp [hc,hh,hf,mirrorX]
      · simp [hc,hh]

private theorem targetY_mirrorX (h : Root.RootFiniteFacts) (v : Lower.Candidate.Node) :
    targetY (mirrorXNode v) = targetY v := by
  unfold targetY
  calc
    _ = ∑ e : Lower.Candidate.Edge,
        if (Lower.Candidate.Input.edges (mirrorXEdge e)).2 = mirrorXNode v then
          (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star
            (mirrorXEdge e)).2 else 0 := by
      symm
      apply Finset.sum_bijective mirrorXEdge mirrorXEdge_bijective (by simp)
      intro e he
      simp
    _ = ∑ e : Lower.Candidate.Edge,
        if (Lower.Candidate.Input.edges e).2 = v then
          (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e).2 else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      simp only [mirrorX_target_condition v e]
      by_cases hh : (Lower.Candidate.Input.edges e).2=v
      · have hf := congrArg Prod.snd (weightedForce_mirrorX_root h e)
        simpa [hh,mirrorX] using hf
      · simp [hh]

theorem divergence_mirrorX_root (h : Root.RootFiniteFacts) (v : Lower.Candidate.Node) :
    divergence (fun e => (Lower.Candidate.Input.edges e).1) (fun e => (Lower.Candidate.Input.edges e).2)
      (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star) (mirrorXNode v) =
    mirrorX (divergence (fun e => (Lower.Candidate.Input.edges e).1) (fun e => (Lower.Candidate.Input.edges e).2)
      (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star) v) := by
  change (sourceX (mirrorXNode v)-targetX (mirrorXNode v),
      sourceY (mirrorXNode v)-targetY (mirrorXNode v)) =
    mirrorX (sourceX v-targetX v,sourceY v-targetY v)
  rw [sourceX_mirrorX h,targetX_mirrorX h,sourceY_mirrorX h,targetY_mirrorX h]
  simp [mirrorX]
  ring


theorem weightedForce_mirrorY_root (h : Root.RootFiniteFacts) (e : Lower.Candidate.Edge) :
    weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star (mirrorYEdge e) =
      mirrorY (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e) := by
  simp [weightedForce,mirrorYEdge_source,mirrorYEdge_target,weights_mirrorY h,
    candidate_star_mirrorY,vsmul,vsub,mirrorY]; ring

private theorem mirrorYEdge_bijective : Function.Bijective mirrorYEdge := by
  constructor
  · intro a b hab
    calc a = mirrorYEdge (mirrorYEdge a) := (mirrorYEdge_involutive a).symm
      _ = mirrorYEdge (mirrorYEdge b) := congrArg mirrorYEdge hab
      _ = b := mirrorYEdge_involutive b
  · intro b
    exact ⟨mirrorYEdge b,mirrorYEdge_involutive b⟩

private theorem mirrorY_source_condition (v : Lower.Candidate.Node) (e : Lower.Candidate.Edge) :
    (Lower.Candidate.Input.edges (mirrorYEdge e)).1 = mirrorYNode v ↔
    (Lower.Candidate.Input.edges e).1 = v := by
  constructor
  · intro hh
    have hs := mirrorYEdge_source (mirrorYEdge e)
    rw [mirrorYEdge_involutive] at hs
    rw [hh,mirrorYNode_involutive] at hs
    exact hs
  · intro hh
    rw [mirrorYEdge_source,hh]
private theorem mirrorY_target_condition (v : Lower.Candidate.Node) (e : Lower.Candidate.Edge) :
    (Lower.Candidate.Input.edges (mirrorYEdge e)).2 = mirrorYNode v ↔
    (Lower.Candidate.Input.edges e).2 = v := by
  constructor
  · intro hh
    have ht := mirrorYEdge_target (mirrorYEdge e)
    rw [mirrorYEdge_involutive] at ht
    rw [hh,mirrorYNode_involutive] at ht
    exact ht
  · intro hh
    rw [mirrorYEdge_target,hh]

private theorem sourceX_mirrorY (h : Root.RootFiniteFacts) (v : Lower.Candidate.Node) :
    sourceX (mirrorYNode v) = sourceX v := by
  unfold sourceX
  calc
    _ = ∑ e : Lower.Candidate.Edge,
        if (Lower.Candidate.Input.edges (mirrorYEdge e)).1 = mirrorYNode v then
          (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star
            (mirrorYEdge e)).1 else 0 := by
      symm
      apply Finset.sum_bijective mirrorYEdge mirrorYEdge_bijective (by simp)
      intro e he
      simp
    _ = ∑ e : Lower.Candidate.Edge,
        if (Lower.Candidate.Input.edges e).1 = v then
          (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e).1 else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      have hc := mirrorY_source_condition v e
      have hf := congrArg Prod.fst (weightedForce_mirrorY_root h e)
      by_cases hh : (Lower.Candidate.Input.edges e).1=v
      · simp [hc,hh,hf,mirrorY]
      · simp [hc,hh]
private theorem targetX_mirrorY (h : Root.RootFiniteFacts) (v : Lower.Candidate.Node) :
    targetX (mirrorYNode v) = targetX v := by
  unfold targetX
  calc
    _ = ∑ e : Lower.Candidate.Edge,
        if (Lower.Candidate.Input.edges (mirrorYEdge e)).2 = mirrorYNode v then
          (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star
            (mirrorYEdge e)).1 else 0 := by
      symm
      apply Finset.sum_bijective mirrorYEdge mirrorYEdge_bijective (by simp)
      intro e he
      simp
    _ = ∑ e : Lower.Candidate.Edge,
        if (Lower.Candidate.Input.edges e).2 = v then
          (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e).1 else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      have hc := mirrorY_target_condition v e
      have hf := congrArg Prod.fst (weightedForce_mirrorY_root h e)
      by_cases hh : (Lower.Candidate.Input.edges e).2=v
      · simp [hc,hh,hf,mirrorY]
      · simp [hc,hh]
private theorem sourceY_mirrorY (h : Root.RootFiniteFacts) (v : Lower.Candidate.Node) :
    sourceY (mirrorYNode v) = -sourceY v := by
  unfold sourceY
  calc
    _ = ∑ e : Lower.Candidate.Edge,
        if (Lower.Candidate.Input.edges (mirrorYEdge e)).1 = mirrorYNode v then
          (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star
            (mirrorYEdge e)).2 else 0 := by
      symm
      apply Finset.sum_bijective mirrorYEdge mirrorYEdge_bijective (by simp)
      intro e he
      simp
    _ = ∑ e : Lower.Candidate.Edge,
        if (Lower.Candidate.Input.edges e).1 = v then
          -(weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e).2 else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      have hc := mirrorY_source_condition v e
      have hf := congrArg Prod.snd (weightedForce_mirrorY_root h e)
      by_cases hh : (Lower.Candidate.Input.edges e).1=v
      · simp [hc,hh,hf,mirrorY]
      · simp [hc,hh]
    _ = -sourceY v := by
      rw [show (∑ e : Lower.Candidate.Edge, if (Lower.Candidate.Input.edges e).1=v then
          -(weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e).2 else 0) =
        ∑ e : Lower.Candidate.Edge, (-1)*(if (Lower.Candidate.Input.edges e).1=v then
          (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e).2 else 0) by
        apply Finset.sum_congr rfl
        intro e he
        by_cases hh : (Lower.Candidate.Input.edges e).1=v <;> simp [hh]]
      rw [← Finset.mul_sum]
      simp [sourceY]
private theorem targetY_mirrorY (h : Root.RootFiniteFacts) (v : Lower.Candidate.Node) :
    targetY (mirrorYNode v) = -targetY v := by
  unfold targetY
  calc
    _ = ∑ e : Lower.Candidate.Edge,
        if (Lower.Candidate.Input.edges (mirrorYEdge e)).2 = mirrorYNode v then
          (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star
            (mirrorYEdge e)).2 else 0 := by
      symm
      apply Finset.sum_bijective mirrorYEdge mirrorYEdge_bijective (by simp)
      intro e he
      simp
    _ = ∑ e : Lower.Candidate.Edge,
        if (Lower.Candidate.Input.edges e).2 = v then
          -(weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e).2 else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      have hc := mirrorY_target_condition v e
      have hf := congrArg Prod.snd (weightedForce_mirrorY_root h e)
      by_cases hh : (Lower.Candidate.Input.edges e).2=v
      · simp [hc,hh,hf,mirrorY]
      · simp [hc,hh]
    _ = -targetY v := by
      rw [show (∑ e : Lower.Candidate.Edge, if (Lower.Candidate.Input.edges e).2=v then
          -(weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e).2 else 0) =
        ∑ e : Lower.Candidate.Edge, (-1)*(if (Lower.Candidate.Input.edges e).2=v then
          (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star e).2 else 0) by
        apply Finset.sum_congr rfl
        intro e he
        by_cases hh : (Lower.Candidate.Input.edges e).2=v <;> simp [hh]]
      rw [← Finset.mul_sum]
      simp [targetY]

theorem divergence_mirrorY_root (h : Root.RootFiniteFacts) (v : Lower.Candidate.Node) :
    divergence (fun e => (Lower.Candidate.Input.edges e).1) (fun e => (Lower.Candidate.Input.edges e).2)
      (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star) (mirrorYNode v) =
    mirrorY (divergence (fun e => (Lower.Candidate.Input.edges e).1) (fun e => (Lower.Candidate.Input.edges e).2)
      (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star) v) := by
  change (sourceX (mirrorYNode v)-targetX (mirrorYNode v),
      sourceY (mirrorYNode v)-targetY (mirrorYNode v)) =
    mirrorY (sourceX v-targetX v,sourceY v-targetY v)
  rw [sourceX_mirrorY h,targetX_mirrorY h,sourceY_mirrorY h,targetY_mirrorY h]
  simp [mirrorY]
  ring


noncomputable def centerRawVelocity (k : Fin 9) (i : Fin 16) : Point :=
  ((deriv (fun t => (Root.StressModel.centers (Function.update Root.StressModel.parameters k t) i).1)
      (Root.StressModel.parameters k)),
   (deriv (fun t => (Root.StressModel.centers (Function.update Root.StressModel.parameters k t) i).2)
      (Root.StressModel.parameters k)))
def centerRawVelocityTable : Fin 9 → Fin 16 → Point := fun k i => (#v[
  #v[(1,0),(-1,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)],
  #v[(0,0),(0,0),(0,1),(0,-1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)],
  #v[(0,0),(0,0),(0,0),(0,0),(1,0),(-1,0),(-1,0),(1,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)],
  #v[(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,-1),(0,-1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)],
  #v[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,0),(-1,0),(-1,0),(1,0),(0,0),(0,0),(0,0),(0,0)],
  #v[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,-1),(0,-1),(0,0),(0,0),(0,0),(0,0)],
  #v[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,0),(-1,0),(-1,0),(1,0)],
  #v[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,-1),(0,-1)],
  #v[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]] : Vector (Vector Point 16) 9)[k][i]
theorem centerRawVelocity_eq (k : Fin 9) (i : Fin 16) :
    centerRawVelocity k i = centerRawVelocityTable k i := by
  fin_cases k <;> fin_cases i <;>
    simp [centerRawVelocity,centerRawVelocityTable,Root.StressModel.centers,
      Root.StressModel.parameters]

theorem stressPointVelocity_center_eq (h : Root.RootFiniteFacts)
    (k : Fin 9) (i : Fin 16) :
    stressPointVelocity k (⟨12+i.val,by omega⟩ : Lower.Candidate.Node) =
      vsmul radius (Lower.Candidate.rotateRight
        (centerRawVelocityTable k (Lower.Candidate.Input.centerOrder i))) := by
  let v : Lower.Candidate.Node := ⟨12+i.val,by omega⟩
  have hfun1 : (fun t => (stressGraphPoint (Function.update Root.StressModel.parameters k t) v).1) =
      (fun t => radius*(Root.StressModel.centers (Function.update Root.StressModel.parameters k t)
        (Lower.Candidate.Input.centerOrder i)).2) := by
    funext t
    simp [v,stressGraphPoint_center,Lower.Candidate.rotateRight,vsmul]
  have hfun2 : (fun t => (stressGraphPoint (Function.update Root.StressModel.parameters k t) v).2) =
      (fun t => -radius*(Root.StressModel.centers (Function.update Root.StressModel.parameters k t)
        (Lower.Candidate.Input.centerOrder i)).1) := by
    funext t
    simp [v,stressGraphPoint_center,Lower.Candidate.rotateRight,vsmul]
  apply Prod.ext
  · have hx := stressGraphPoint_update_fst_hasDerivAt h k v
    rw [hfun1] at hx
    have hx' := hx.deriv
    rw [deriv_const_mul_field] at hx'
    have hr := centerRawVelocity_eq k (Lower.Candidate.Input.centerOrder i)
    dsimp [centerRawVelocity] at hr
    simp [stressPointVelocity,vsmul,Lower.Candidate.rotateRight] at hx' ⊢
    rw [← congrArg Prod.snd hr]
    exact hx'.symm
  · have hy := stressGraphPoint_update_snd_hasDerivAt h k v
    rw [hfun2] at hy
    have hy' := hy.deriv
    rw [deriv_const_mul_field] at hy'
    have hr := centerRawVelocity_eq k (Lower.Candidate.Input.centerOrder i)
    dsimp [centerRawVelocity] at hr
    simp [stressPointVelocity,vsmul,Lower.Candidate.rotateRight] at hy' ⊢
    rw [← congrArg Prod.fst hr]
    exact hy'.symm

def rootBalanceCenterNode (i : Fin 16) : Lower.Candidate.Node := Lower.Candidate.freeNode ⟨i.val,by omega⟩
noncomputable def rootBalanceLoad (v : Lower.Candidate.Node) : Point :=
  divergence (fun e => (Lower.Candidate.Input.edges e).1) (fun e => (Lower.Candidate.Input.edges e).2)
    (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star) v

theorem mirrorXNode_center (i : Fin 16) :
    mirrorXNode (rootBalanceCenterNode i)=rootBalanceCenterNode (mirrorXCenter i) := by
  fin_cases i <;> decide
theorem mirrorYNode_center (i : Fin 16) :
    mirrorYNode (rootBalanceCenterNode i)=rootBalanceCenterNode (mirrorYCenter i) := by
  fin_cases i <;> decide
theorem centerLoad_mirrorX (h : Root.RootFiniteFacts) (i : Fin 16) :
    rootBalanceLoad (rootBalanceCenterNode (mirrorXCenter i)) = mirrorX (rootBalanceLoad (rootBalanceCenterNode i)) := by
  have hd := divergence_mirrorX_root h (rootBalanceCenterNode i)
  rw [mirrorXNode_center] at hd
  exact hd
theorem centerLoad_mirrorY (h : Root.RootFiniteFacts) (i : Fin 16) :
    rootBalanceLoad (rootBalanceCenterNode (mirrorYCenter i)) = mirrorY (rootBalanceLoad (rootBalanceCenterNode i)) := by
  have hd := divergence_mirrorY_root h (rootBalanceCenterNode i)
  rw [mirrorYNode_center] at hd
  exact hd

theorem stressPointVelocity_rootBalanceCenterNode_eq (h : Root.RootFiniteFacts)
    (k : Fin 9) (i : Fin 16) :
    stressPointVelocity k (rootBalanceCenterNode i) =
      vsmul radius (Lower.Candidate.rotateRight (centerRawVelocityTable k (Lower.Candidate.Input.centerOrder i))) := by
  simpa [rootBalanceCenterNode,Lower.Candidate.freeNode] using stressPointVelocity_center_eq h k i

noncomputable def rootBalanceCenterWorkTarget (_h : Root.RootFiniteFacts) (k : Fin 8) : ℝ :=
  if k.val=0 then -2*radius*(rootBalanceLoad (rootBalanceCenterNode 15)).2 else
  if k.val=1 then 2*radius*(rootBalanceLoad (rootBalanceCenterNode 12)).1 else
  if k.val=2 then -4*radius*(rootBalanceLoad (rootBalanceCenterNode 10)).2 else
  if k.val=3 then 4*radius*(rootBalanceLoad (rootBalanceCenterNode 10)).1 else
  if k.val=4 then -4*radius*(rootBalanceLoad (rootBalanceCenterNode 11)).2 else
  if k.val=5 then 4*radius*(rootBalanceLoad (rootBalanceCenterNode 11)).1 else
  if k.val=6 then -4*radius*(rootBalanceLoad (rootBalanceCenterNode 7)).2 else
  -4*radius*(rootBalanceLoad (rootBalanceCenterNode 7)).1

private theorem center_work_formula (h : Root.RootFiniteFacts) (k : Fin 8) :
    ∑ i : Fin 16, dot (rootBalanceLoad (rootBalanceCenterNode i))
      (stressPointVelocity ⟨k.val,by omega⟩ (rootBalanceCenterNode i)) = rootBalanceCenterWorkTarget h k := by
  have h0 : rootBalanceLoad (rootBalanceCenterNode 0) = mirrorX (rootBalanceLoad (rootBalanceCenterNode 7)) := by
    simpa [mirrorXCenter] using centerLoad_mirrorX h 7
  have h6 : rootBalanceLoad (rootBalanceCenterNode 6) = mirrorY (rootBalanceLoad (rootBalanceCenterNode 7)) := by
    simpa [mirrorYCenter] using centerLoad_mirrorY h 7
  have h1 : rootBalanceLoad (rootBalanceCenterNode 1) = mirrorY (mirrorX (rootBalanceLoad (rootBalanceCenterNode 7))) := by
    have ht := centerLoad_mirrorY h 0
    rw [h0] at ht
    simpa [mirrorYCenter] using ht
  have h8 : rootBalanceLoad (rootBalanceCenterNode 8) = mirrorX (rootBalanceLoad (rootBalanceCenterNode 11)) := by
    simpa [mirrorXCenter] using centerLoad_mirrorX h 11
  have h2 : rootBalanceLoad (rootBalanceCenterNode 2) = mirrorY (rootBalanceLoad (rootBalanceCenterNode 11)) := by
    simpa [mirrorYCenter] using centerLoad_mirrorY h 11
  have h5 : rootBalanceLoad (rootBalanceCenterNode 5) = mirrorY (mirrorX (rootBalanceLoad (rootBalanceCenterNode 11))) := by
    have ht := centerLoad_mirrorY h 8
    rw [h8] at ht
    simpa [mirrorYCenter] using ht
  have h9 : rootBalanceLoad (rootBalanceCenterNode 9) = mirrorX (rootBalanceLoad (rootBalanceCenterNode 10)) := by
    simpa [mirrorXCenter] using centerLoad_mirrorX h 10
  have h3 : rootBalanceLoad (rootBalanceCenterNode 3) = mirrorY (rootBalanceLoad (rootBalanceCenterNode 10)) := by
    simpa [mirrorYCenter] using centerLoad_mirrorY h 10
  have h4 : rootBalanceLoad (rootBalanceCenterNode 4) = mirrorY (mirrorX (rootBalanceLoad (rootBalanceCenterNode 10))) := by
    have ht := centerLoad_mirrorY h 9
    rw [h9] at ht
    simpa [mirrorYCenter] using ht
  have h14 : rootBalanceLoad (rootBalanceCenterNode 14) = mirrorX (rootBalanceLoad (rootBalanceCenterNode 12)) := by
    simpa [mirrorXCenter] using centerLoad_mirrorX h 12
  have h15 : rootBalanceLoad (rootBalanceCenterNode 15) = mirrorY (rootBalanceLoad (rootBalanceCenterNode 13)) := by
    simpa [mirrorYCenter] using centerLoad_mirrorY h 13
  have h12fix := centerLoad_mirrorY h 12
  have h12fix' : rootBalanceLoad (rootBalanceCenterNode 12) = mirrorY (rootBalanceLoad (rootBalanceCenterNode 12)) := by
    simpa [mirrorYCenter] using h12fix
  have h12y : (rootBalanceLoad (rootBalanceCenterNode 12)).2=0 := by
    have hy := congrArg Prod.snd h12fix'
    dsimp [mirrorY] at hy
    linarith
  have h13fix := centerLoad_mirrorX h 13
  have h13fix' : rootBalanceLoad (rootBalanceCenterNode 13) = mirrorX (rootBalanceLoad (rootBalanceCenterNode 13)) := by
    simpa [mirrorXCenter] using h13fix
  have h13x : (rootBalanceLoad (rootBalanceCenterNode 13)).1=0 := by
    have hx := congrArg Prod.fst h13fix'
    dsimp [mirrorX] at hx
    linarith
  fin_cases k <;>
    simp [rootBalanceCenterWorkTarget,centerRawVelocityTable,
      stressPointVelocity_rootBalanceCenterNode_eq h,Lower.Candidate.Input.centerOrder,
      Lower.Candidate.rotateRight,vsmul,dot,mirrorX,mirrorY,Fin.sum_univ_succ,
      h0,h1,h2,h3,h4,h5,h6,h8,h9,h12y,h13x,h14,h15] <;>
    ring


theorem sum_fin38_split (f : Lower.Candidate.Node → ℝ) :
    (∑ v : Lower.Candidate.Node, f v) =
      (∑ i : Fin 12, f (Lower.Candidate.anchorNode i)) +
      (∑ i : Fin 16, f (rootBalanceCenterNode i)) +
      (∑ i : Fin 10, f (Lower.Candidate.freeNode ⟨16+i.val,by omega⟩)) := by
  simp [Fin.sum_univ_succ,rootBalanceCenterNode,Lower.Candidate.anchorNode,Lower.Candidate.freeNode]; ring


private theorem center_shape_work_zero (h : Root.RootFiniteFacts) (k : Fin 8) :
    ∑ i : Fin 16, dot (rootBalanceLoad (rootBalanceCenterNode i))
      (stressPointVelocity ⟨k.val,by omega⟩ (rootBalanceCenterNode i)) = 0 := by
  let k9 : Fin 9 := ⟨k.val,by omega⟩
  have hk9 : k9.val<8 := by simp [k9]
  have htotal : ∑ v : Lower.Candidate.Node,
      dot (rootBalanceLoad v) (stressPointVelocity k9 v)=0 := by
    have hs := root_shape_work_zero_of_lagrangian_deriv h k9
      (lagrangian_shape_update_hasDerivAt h k9 hk9)
    have hs0 : ∑ v : Lower.Candidate.Node,
        dot (divergence (fun e => (Lower.Candidate.Input.edges e).1)
          (fun e => (Lower.Candidate.Input.edges e).2)
          (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star) v)
          (stressPointVelocity k9 v)=0 := by
      nlinarith [hs]
    simpa [rootBalanceLoad] using hs0
  rw [sum_fin38_split] at htotal
  have hanchors : ∑ i : Fin 12,
      dot (rootBalanceLoad (Lower.Candidate.anchorNode i))
        (stressPointVelocity k9 (Lower.Candidate.anchorNode i))=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact root_anchor_force_work_zero_of_shape h k9 hk9 i
  have hwitnesses : ∑ i : Fin 10,
      dot (rootBalanceLoad (Lower.Candidate.freeNode ⟨16+i.val,by omega⟩))
        (stressPointVelocity k9 (Lower.Candidate.freeNode ⟨16+i.val,by omega⟩))=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hf := Root.face_witness_balance h i
    change dot (divergence (fun e => (Lower.Candidate.Input.edges e).1)
      (fun e => (Lower.Candidate.Input.edges e).2)
      (weightedForce Lower.Candidate.Input.edges Root.StressModel.weights Lower.Candidate.star)
      (Lower.Candidate.freeNode ⟨16+i.val,by omega⟩)) _ = 0
    rw [hf]
    simp [dot]
  rw [hanchors,hwitnesses] at htotal
  simp at htotal
  exact htotal

private theorem center_work_component_zero (h : Root.RootFiniteFacts) (k : Fin 8) :
    rootBalanceCenterWorkTarget h k=0 := by
  rw [← center_work_formula h k]
  exact center_shape_work_zero h k


private theorem radius_mul_eq_zero {x : ℝ} (hx : radius*x=0) : x=0 :=
  (mul_eq_zero.mp hx).resolve_left (ne_of_gt radius_positive)

private theorem all_center_load_zero (h : Root.RootFiniteFacts) (i : Fin 16) :
    rootBalanceLoad (rootBalanceCenterNode i)=(0,0) := by
  have h15y : (rootBalanceLoad (rootBalanceCenterNode 15)).2=0 := by
    have hw := center_work_component_zero h 0
    simp [rootBalanceCenterWorkTarget] at hw
    rcases hw with hr|hvalue
    · exact False.elim ((ne_of_gt radius_positive) hr)
    · exact hvalue
  have h12x : (rootBalanceLoad (rootBalanceCenterNode 12)).1=0 := by
    have hw := center_work_component_zero h 1
    simp [rootBalanceCenterWorkTarget] at hw
    rcases hw with hr|hvalue
    · exact False.elim ((ne_of_gt radius_positive) hr)
    · exact hvalue
  have h10y : (rootBalanceLoad (rootBalanceCenterNode 10)).2=0 := by
    have hw := center_work_component_zero h 2
    simp [rootBalanceCenterWorkTarget] at hw
    rcases hw with hr|hvalue
    · exact False.elim ((ne_of_gt radius_positive) hr)
    · exact hvalue
  have h10x : (rootBalanceLoad (rootBalanceCenterNode 10)).1=0 := by
    have hw := center_work_component_zero h 3
    simp [rootBalanceCenterWorkTarget] at hw
    rcases hw with hr|hvalue
    · exact False.elim ((ne_of_gt radius_positive) hr)
    · exact hvalue
  have h11y : (rootBalanceLoad (rootBalanceCenterNode 11)).2=0 := by
    have hw := center_work_component_zero h 4
    simp [rootBalanceCenterWorkTarget] at hw
    rcases hw with hr|hvalue
    · exact False.elim ((ne_of_gt radius_positive) hr)
    · exact hvalue
  have h11x : (rootBalanceLoad (rootBalanceCenterNode 11)).1=0 := by
    have hw := center_work_component_zero h 5
    simp [rootBalanceCenterWorkTarget] at hw
    rcases hw with hr|hvalue
    · exact False.elim ((ne_of_gt radius_positive) hr)
    · exact hvalue
  have h7y : (rootBalanceLoad (rootBalanceCenterNode 7)).2=0 := by
    have hw := center_work_component_zero h 6
    simp [rootBalanceCenterWorkTarget] at hw
    rcases hw with hr|hvalue
    · exact False.elim ((ne_of_gt radius_positive) hr)
    · exact hvalue
  have h7x : (rootBalanceLoad (rootBalanceCenterNode 7)).1=0 := by
    have hw := center_work_component_zero h 7
    simp [rootBalanceCenterWorkTarget] at hw
    rcases hw with hr|hvalue
    · exact False.elim ((ne_of_gt radius_positive) hr)
    · exact hvalue
  have h12fix := centerLoad_mirrorY h 12
  have h12fix' : rootBalanceLoad (rootBalanceCenterNode 12)=mirrorY (rootBalanceLoad (rootBalanceCenterNode 12)) := by
    simpa [mirrorYCenter] using h12fix
  have h12y : (rootBalanceLoad (rootBalanceCenterNode 12)).2=0 := by
    have hy := congrArg Prod.snd h12fix'
    dsimp [mirrorY] at hy
    linarith
  have h13fix := centerLoad_mirrorX h 13
  have h13fix' : rootBalanceLoad (rootBalanceCenterNode 13)=mirrorX (rootBalanceLoad (rootBalanceCenterNode 13)) := by
    simpa [mirrorXCenter] using h13fix
  have h13x : (rootBalanceLoad (rootBalanceCenterNode 13)).1=0 := by
    have hx := congrArg Prod.fst h13fix'
    dsimp [mirrorX] at hx
    linarith
  have h0 : rootBalanceLoad (rootBalanceCenterNode 0) = mirrorX (rootBalanceLoad (rootBalanceCenterNode 7)) := by
    simpa [mirrorXCenter] using centerLoad_mirrorX h 7
  have h6 : rootBalanceLoad (rootBalanceCenterNode 6) = mirrorY (rootBalanceLoad (rootBalanceCenterNode 7)) := by
    simpa [mirrorYCenter] using centerLoad_mirrorY h 7
  have h1 : rootBalanceLoad (rootBalanceCenterNode 1) = mirrorY (mirrorX (rootBalanceLoad (rootBalanceCenterNode 7))) := by
    have ht := centerLoad_mirrorY h 0
    rw [h0] at ht
    simpa [mirrorYCenter] using ht
  have h8 : rootBalanceLoad (rootBalanceCenterNode 8) = mirrorX (rootBalanceLoad (rootBalanceCenterNode 11)) := by
    simpa [mirrorXCenter] using centerLoad_mirrorX h 11
  have h2 : rootBalanceLoad (rootBalanceCenterNode 2) = mirrorY (rootBalanceLoad (rootBalanceCenterNode 11)) := by
    simpa [mirrorYCenter] using centerLoad_mirrorY h 11
  have h5 : rootBalanceLoad (rootBalanceCenterNode 5) = mirrorY (mirrorX (rootBalanceLoad (rootBalanceCenterNode 11))) := by
    have ht := centerLoad_mirrorY h 8
    rw [h8] at ht
    simpa [mirrorYCenter] using ht
  have h9 : rootBalanceLoad (rootBalanceCenterNode 9) = mirrorX (rootBalanceLoad (rootBalanceCenterNode 10)) := by
    simpa [mirrorXCenter] using centerLoad_mirrorX h 10
  have h3 : rootBalanceLoad (rootBalanceCenterNode 3) = mirrorY (rootBalanceLoad (rootBalanceCenterNode 10)) := by
    simpa [mirrorYCenter] using centerLoad_mirrorY h 10
  have h4 : rootBalanceLoad (rootBalanceCenterNode 4) = mirrorY (mirrorX (rootBalanceLoad (rootBalanceCenterNode 10))) := by
    have ht := centerLoad_mirrorY h 9
    rw [h9] at ht
    simpa [mirrorYCenter] using ht
  have h14 : rootBalanceLoad (rootBalanceCenterNode 14) = mirrorX (rootBalanceLoad (rootBalanceCenterNode 12)) := by
    simpa [mirrorXCenter] using centerLoad_mirrorX h 12
  have h15 : rootBalanceLoad (rootBalanceCenterNode 15) = mirrorY (rootBalanceLoad (rootBalanceCenterNode 13)) := by
    simpa [mirrorYCenter] using centerLoad_mirrorY h 13
  have h13y : (rootBalanceLoad (rootBalanceCenterNode 13)).2=0 := by
    have hy := congrArg Prod.snd h15
    dsimp [mirrorY] at hy
    linarith [h15y]
  fin_cases i <;> apply Prod.ext <;>
    simp [mirrorX,mirrorY,h0,h1,h2,h3,h4,h5,h6,h7x,h7y,h8,h9,
      h10x,h10y,h11x,h11y,h12x,h12y,h13x,h13y,h14,h15]


theorem root_balance_facts (h : Root.RootFiniteFacts) :
    Root.RootBalanceFacts := by
  refine ⟨root_balance_multiplier_sum h, ?_⟩
  intro v hlow hhigh
  let i : Fin 16 := ⟨v.val-12, by omega⟩
  have hv : v = rootBalanceCenterNode i := by
    apply Fin.ext
    simp [i,rootBalanceCenterNode,Lower.Candidate.freeNode]
    omega
  rw [hv]
  simpa [rootBalanceLoad,rootBalanceCenterNode,Lower.Candidate.freeNode] using
    all_center_load_zero h i

end
end Balance
end DiskCovering.N16.Root

/- The third-route deliverable is a kernel-checked theorem, not an
   external certificate or a success flag.  Keep its axiom audit next to the
   module so a clean targeted check records the trust boundary explicitly. -/
