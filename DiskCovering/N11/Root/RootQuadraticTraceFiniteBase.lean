module

public import DiskCovering.N11.Root.RootJetBinding
public import DiskCovering.N11.Root.RootSubstitutionData
public import DiskCovering.N11.Root.RootSubstitutionJets
public import DiskCovering.N11.Root.RootQuadraticTraceData
public import DiskCovering.N11.Lower.Exact.QuadraticNorm

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Shared semantic and input-binding definitions for the N11 A1 quadratic-norm
trace.  The finite actual checks are discharged in separate gate modules;
this file provides their shared definitions and the semantic bridges used by
the closure proof.  No external verifier is used as a theorem premise.
-/

namespace DiskCovering.N11.RootDualClosureActual11

open DiskCovering.N11
open DiskCovering.N11.RootQuadraticTrace11
open DiskCovering.QuadraticNorm
open DiskCovering.QuadraticTraceCore
open DiskCovering.DualNormClosure
open DiskCovering.RootQuadraticScale11
open DiskCovering.Interval
open DiskCovering.BoundedPolynomialCircuit
open DiskCovering.DualNormClosure

abbrev Group := DiskCovering.N11.RootSubstitution11.Group

def coeffTerms (i j : ℕ) : List ℤ → ℕ → Poly
  | [], _ => []
  | c :: cs, k => ⟨i,j,k,c⟩ :: coeffTerms i j cs (k+1)

def groupTerms (g : Group) : Poly := coeffTerms g.xPower g.bPower g.coefficients 0

def groupsTerms : List Group → Poly
  | [] => []
  | g :: gs => groupTerms g ++ groupsTerms gs

def termValueK {K : Type*} [CommRing K] (t : Term) (x b r : K) : K :=
  (t.coeff : K) * x^t.xExp * b^t.bExp * r^t.rExp

def evalPolyK {K : Type*} [CommRing K] (p : Poly) (x b r : K) : K :=
  p.foldr (fun t acc => termValueK t x b r + acc) 0

theorem coeffTerms_evalK {K : Type*} [CommRing K]
    (cs : List ℤ) (k i j : ℕ) (x b r : K) :
    evalPolyK (coeffTerms i j cs k) x b r =
      (x^i*b^j) * r^k * Coefficients.evaluate cs r := by
  induction cs generalizing k with
  | nil => simp [coeffTerms,evalPolyK,Coefficients.evaluate]
  | cons c cs ih =>
      change (c : K) * x^i * b^j * r^k +
          evalPolyK (coeffTerms i j cs (k+1)) x b r =
        (x^i*b^j) * r^k * ((c : K) + r * Coefficients.evaluate cs r)
      rw [ih (k+1), pow_succ]
      ring

theorem groupTerms_evalK {K : Type*} [CommRing K]
    (g : Group) (x b r : K) :
    evalPolyK (groupTerms g) x b r =
      DiskCovering.N11.RootSubstitution11.groupValue g 0 x b r := by
  change evalPolyK (coeffTerms g.xPower g.bPower g.coefficients 0) x b r = _
  rw [coeffTerms_evalK g.coefficients 0 g.xPower g.bPower x b r]
  simp [DiskCovering.N11.RootSubstitution11.groupValue,
    DiskCovering.N11.RootSubstitution11.multiplier]
  ring

theorem evalPolyK_append {K : Type*} [CommRing K]
    (p q : Poly) (x b r : K) :
    evalPolyK (p ++ q) x b r = evalPolyK p x b r + evalPolyK q x b r := by
  induction p with
  | nil => simp [evalPolyK]
  | cons t ps ih =>
      change termValueK t x b r + evalPolyK (ps ++ q) x b r =
        (termValueK t x b r + evalPolyK ps x b r) + evalPolyK q x b r
      rw [ih]
      ring

theorem groupsTerms_evalK {K : Type*} [CommRing K]
    (gs : List Group) (x b r : K) :
    evalPolyK (groupsTerms gs) x b r =
      DiskCovering.N11.RootSubstitution11.familyValue 0 x b r gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      simp only [groupsTerms,evalPolyK_append,groupTerms_evalK,
        DiskCovering.N11.RootSubstitution11.familyValue,ih]

theorem scalarFamilyZero :
    ∀ k : Fin 3,
      DiskCovering.N11.RootSubstitution11.familyValue k
        candidateParameters.x candidateParameters.b inverseRadius
        DiskCovering.N11.RootSubstitution11.actualGroups = 0 := by
  have hprimary := RootCertificate11.primaryEnclosures_of_check
    RootCertificate11.actual RootCertificate11.actual_check
  have hxpos : 0 < candidateParameters.x :=
    (by norm_num : (0 : ℝ) < (815 : ℝ)/1000).trans hprimary.x_bounds.1
  have hder : IntervalHorner.eval (IntervalHorner.derivativeCoeffs inverseRadiusCoeffs)
      inverseRadius ≠ 0 := by
    intro hzero
    have hxzero : candidateParameters.x = 0 := by
      simp [candidateParameters,hzero]
    exact (ne_of_gt hxpos) hxzero
  have hP := inverse_radius_equation
  have hD : Coefficients.evaluate RootSubstitution11.commonD inverseRadius ≠ 0 := by
    rw [RootSubstitution11.commonD,Coefficients.evaluate_scale]
    exact mul_ne_zero (by norm_num) hder
  have hx : candidateParameters.x *
      Coefficients.evaluate RootSubstitution11.commonD inverseRadius =
      Coefficients.evaluate RootSubstitution11.commonA inverseRadius := by
    have hcommonA : Coefficients.evaluate RootSubstitution11.commonA inverseRadius =
        5 * IntervalHorner.eval shapeXCoeffs inverseRadius := by
      rw [RootSubstitution11.commonA,Coefficients.evaluate_scale]
      rfl
    have hcommonD : Coefficients.evaluate RootSubstitution11.commonD inverseRadius =
        8505 * IntervalHorner.eval (IntervalHorner.derivativeCoeffs inverseRadiusCoeffs)
          inverseRadius := by
      rw [RootSubstitution11.commonD,Coefficients.evaluate_scale]
      rfl
    rw [hcommonA,hcommonD]
    change candidateParameters.x * (8505 *
      IntervalHorner.eval (IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius) =
      5 * IntervalHorner.eval shapeXCoeffs inverseRadius
    rw [candidateParameters]
    field_simp [hder]
    ring
  have hb : candidateParameters.b *
      Coefficients.evaluate RootSubstitution11.commonD inverseRadius =
      Coefficients.evaluate RootSubstitution11.commonC inverseRadius := by
    have hcommonC : Coefficients.evaluate RootSubstitution11.commonC inverseRadius =
        81 * IntervalHorner.eval shapeBCoeffs inverseRadius := by
      rw [RootSubstitution11.commonC,Coefficients.evaluate_scale]
      rfl
    have hcommonD : Coefficients.evaluate RootSubstitution11.commonD inverseRadius =
        8505 * IntervalHorner.eval (IntervalHorner.derivativeCoeffs inverseRadiusCoeffs)
          inverseRadius := by
      rw [RootSubstitution11.commonD,Coefficients.evaluate_scale]
      rfl
    rw [hcommonC,hcommonD]
    change candidateParameters.b * (8505 *
      IntervalHorner.eval (IntervalHorner.derivativeCoeffs inverseRadiusCoeffs) inverseRadius) =
      81 * IntervalHorner.eval shapeBCoeffs inverseRadius
    rw [candidateParameters]
    field_simp [hder]
    ring
  intro kind
  have h := RootSubstitution11.checkPow2_sound
    inverseRadiusCoeffs RootSubstitution11.commonA RootSubstitution11.commonC
    RootSubstitution11.commonD RootSubstitution11.actualGroups
    RootSubstitution11.actualQuotient 6839 RootSubstitution11.actualCheck_eq_true
    inverseRadius kind
  rw [RootSubstitution11.residue_at_root
    inverseRadiusCoeffs RootSubstitution11.commonA RootSubstitution11.commonC
    RootSubstitution11.commonD RootSubstitution11.actualGroups
    (RootSubstitution11.actualQuotient kind) kind candidateParameters.x
    candidateParameters.b inverseRadius hP hx hb] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 26 hD)


theorem actualFamilyJetZero (direction : Fin 2) :
    DiskCovering.N11.RootSubstitution11.familyValue 0
      (RootJet11.actual direction).x (RootJet11.actual direction).b
      (RootJet11.actual direction).R DiskCovering.N11.RootSubstitution11.actualGroups = 0 := by
  have hR : inverseRadius = candidateParameters.R := rfl
  have hscalar : ∀ k : Fin 3,
      RootSubstitution11.familyValue k candidateParameters.x candidateParameters.b
        candidateParameters.R RootSubstitution11.actualGroups = 0 := by
    intro k
    simpa [← hR] using scalarFamilyZero k
  have hjets := RootSubstitution11.family_jets_zero
    RootSubstitution11.actualGroups candidateParameters.x candidateParameters.b
    candidateParameters.R hscalar
  fin_cases direction
  · simpa [RootJet11.actual,DualNormClosure.seed] using hjets.1
  · simpa [RootJet11.actual,DualNormClosure.seed] using hjets.2

noncomputable def evalMPolyHom {K : Type*} [CommRing K] (x b r : K) : MPoly →+* K :=
  MvPolynomial.eval₂Hom (Int.castRingHom K)
    (fun i : Fin 3 => if i = 0 then x else if i = 1 then b else r)

noncomputable def evalMPoly {K : Type*} [CommRing K] (p : MPoly) (x b r : K) : K :=
  evalMPolyHom x b r p

noncomputable def evalMPolyOfTerms {K : Type*} [CommRing K] (p : Poly) (x b r : K) : K :=
  evalMPoly (polyMvPoly p) x b r

noncomputable def evalTripleJet (z : RootJet11.Chart) (t : Triple) :
    DiskCovering.QuadraticTraceCore.Triple Jet :=
  ⟨evalMPolyOfTerms t.A z.x z.b z.R,
    evalMPolyOfTerms t.C z.x z.b z.R,
    evalMPolyOfTerms t.D z.x z.b z.R⟩

noncomputable def evalCoreTriple (z : RootJet11.Chart)
    (t : DiskCovering.QuadraticTraceCore.Triple MPoly) :
    DiskCovering.QuadraticTraceCore.Triple Jet :=
  ⟨evalMPoly t.A z.x z.b z.R, evalMPoly t.C z.x z.b z.R,
    evalMPoly t.D z.x z.b z.R⟩

theorem evalMPolyOfTerms_eq_evalPolyK {K : Type*} [CommRing K]
    (p : Poly) (x b r : K) :
    evalMPolyOfTerms p x b r = evalPolyK p x b r := by
  exact evalReal_eq_mvPoly p x b r

theorem evalPolyK_fst (p : Poly) (x b r : Jet) :
    (evalPolyK p x b r).fst = evalReal p x.fst b.fst r.fst := by
  induction p with
  | nil => simp [evalPolyK,evalReal]
  | cons t ps ih =>
      change (termValueK t x b r + evalPolyK ps x b r).fst =
        termValue t x.fst b.fst r.fst + evalReal ps x.fst b.fst r.fst
      rw [TrivSqZeroExt.fst_add, ih]
      have ht : (termValueK t x b r).fst = termValue t x.fst b.fst r.fst := by
        simp [termValueK,termValue,TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_pow]
      rw [ht]

theorem evalMPolyOfTerms_fst (p : Poly) (x b r : Jet) :
    (evalMPolyOfTerms p x b r).fst = evalReal p x.fst b.fst r.fst := by
  rw [evalMPolyOfTerms_eq_evalPolyK]
  exact evalPolyK_fst p x b r

theorem evalMPoly_groups_eq_family {K : Type*} [CommRing K]
    (gs : List Group) (x b r : K) :
    evalMPolyOfTerms (groupsTerms gs) x b r =
      DiskCovering.N11.RootSubstitution11.familyValue 0 x b r gs := by
  rw [evalMPolyOfTerms_eq_evalPolyK,groupsTerms_evalK]

theorem evalReal_append (p q : Poly) (x b r : ℝ) :
    evalReal (p ++ q) x b r = evalReal p x b r + evalReal q x b r := by
  induction p with
  | nil => simp [evalReal]
  | cons t ps ih =>
      change termValue t x b r + evalReal (ps ++ q) x b r =
        (termValue t x b r + evalReal ps x b r) + evalReal q x b r
      rw [ih]
      ring

theorem coeffTerms_eval (cs : List ℤ) (k i j : ℕ) (x b r : ℝ) :
    evalReal (coeffTerms i j cs k) x b r =
      (x^i*b^j) * r^k * Coefficients.evaluate cs r := by
  induction cs generalizing k with
  | nil => simp [coeffTerms,evalReal,Coefficients.evaluate]
  | cons c cs ih =>
      change (c : ℝ) * x^i * b^j * r^k +
          evalReal (coeffTerms i j cs (k+1)) x b r =
        (x^i*b^j) * r^k * ((c : ℝ) + r * Coefficients.evaluate cs r)
      rw [ih (k+1), pow_succ]
      ring

theorem groupTerms_eval (g : Group) (x b r : ℝ) :
    evalReal (groupTerms g) x b r =
      DiskCovering.N11.RootSubstitution11.groupValue g 0 x b r := by
  change evalReal (coeffTerms g.xPower g.bPower g.coefficients 0) x b r = _
  rw [coeffTerms_eval g.coefficients 0 g.xPower g.bPower x b r]
  simp [DiskCovering.N11.RootSubstitution11.groupValue,
    DiskCovering.N11.RootSubstitution11.multiplier]
  ring

theorem groupsTerms_eval (gs : List Group) (x b r : ℝ) :
    evalReal (groupsTerms gs) x b r =
      DiskCovering.N11.RootSubstitution11.familyValue 0 x b r gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      simp only [groupsTerms,evalReal_append,groupTerms_eval,
        DiskCovering.N11.RootSubstitution11.familyValue,ih]

def normFamilyFromGroups : Poly := groupsTerms DiskCovering.N11.RootSubstitution11.actualGroups

def finalTriple : Triple :=
  ((actualRows[103]?).map Row.value).getD ⟨[],[],[]⟩

noncomputable def mvX : MPoly := MvPolynomial.X (0 : Fin 3)
noncomputable def mvB : MPoly := MvPolynomial.X (1 : Fin 3)
noncomputable def mvR : MPoly := MvPolynomial.X (2 : Fin 3)

noncomputable def expectedY : MPoly := 1 - mvX^2
noncomputable def expectedW : MPoly := (1-mvX^2)*(4*mvB^2-(mvR^2-mvB^2-1)^2)

def cMvX : CPoly := termCPoly ⟨1,0,0,1⟩
def cMvB : CPoly := termCPoly ⟨0,1,0,1⟩
def cMvR : CPoly := termCPoly ⟨0,0,1,1⟩
def expectedYC : CPoly := cPolySub cOne (cPolyMul cMvX cMvX)
def expectedWC : CPoly :=
  cPolyMul expectedYC
    (cPolySub (cPolyMul cFour (cPolyMul cMvB cMvB))
      (cPolyMul
        (cPolySub (cPolySub (cPolyMul cMvR cMvR) (cPolyMul cMvB cMvB)) cOne)
        (cPolySub (cPolySub (cPolyMul cMvR cMvR) (cPolyMul cMvB cMvB)) cOne)))

theorem expectedYC_toMv : cPolyToMv expectedYC = expectedY := by
  have hx : cPolyToMv cMvX = mvX := by
    simp [cMvX,termCPoly_toMv,termMvPoly,mvX]
  simp only [expectedYC,cPolyToMv_sub,cPolyToMv_mul,cPolyToMv_one]
  rw [hx]
  simp [expectedY,pow_two]

theorem expectedWC_toMv : cPolyToMv expectedWC = expectedW := by
  have hx : cPolyToMv cMvX = mvX := by
    simp [cMvX,termCPoly_toMv,termMvPoly,mvX]
  have hb : cPolyToMv cMvB = mvB := by
    simp [cMvB,termCPoly_toMv,termMvPoly,mvB]
  have hr : cPolyToMv cMvR = mvR := by
    simp [cMvR,termCPoly_toMv,termMvPoly,mvR]
  simp only [expectedWC,expectedYC,cPolyToMv_mul,cPolyToMv_sub,
    cPolyToMv_one,cPolyToMv_four]
  rw [hx,hb,hr]
  simp [expectedW,pow_two]

def actualManifestCheck : Bool :=
  decide (canonicalTraceSHA256 =
      "a49e346d25148ba9e20dc65f3c37f9b5445e42c8fb354f511b7a67ca844db7ee") &&
  decide (sourceFamilySHA256 =
      "5c3b6b9204f5c3ca36cd5707d885feb2a2540af92687271ac5e639d6344c469e") &&
  decide (sourceExtra6SHA256 =
      "a58d48058af01215892d6bccf34c048ecf768686d8f4f44edd0db43782128c6e") &&
  decide (sourceExtra22SHA256 =
      "b12327887791a0563db79d0d01b282b7fd844adbecae6f8f3eab84f2c3ea0645")

def sourcePolynomialBindingCheck : Bool :=
  polyEq normFamilySource normFamilyFromGroups

def normPolynomialCheck : Bool :=
  cPolyEq
    (cPolySub (cPolyMul (polyCPoly finalTriple.A) (polyCPoly finalTriple.A))
      (cPolyMul (polyCPoly traceW)
        (cPolyMul (polyCPoly finalTriple.C) (polyCPoly finalTriple.C))))
    (cPolyMul (cPolyMul (polyCPoly normExtra6) (polyCPoly normExtra22))
      (polyCPoly normFamilyFromGroups))

def traceFormulaCheck : Bool :=
  cPolyEq (polyCPoly traceY) expectedYC && cPolyEq (polyCPoly traceW) expectedWC

end DiskCovering.N11.RootDualClosureActual11
