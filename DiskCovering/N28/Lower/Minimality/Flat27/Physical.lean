module

public import DiskCovering.N28.Lower.Minimality.Flat27.Checker
public import DiskCovering.Energy.Schur.HermitianSchur
public import DiskCovering.Energy.Simplex.SignedCircleSimplex
public import DiskCovering.Energy.Graph.BoundaryResponse

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.Flat27.Physical
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (sqNorm)

open scoped BigOperators
open Energy.Schur.Exact.HermitianSchur
open Energy.Simplex.SignedCircleCertificate

def code : Vertex → Fin 79
  | .anchor i => Fin.ofNat 79 i.val
  | .center i => Fin.ofNat 79 (16+i.val)
  | .witness f => Fin.ofNat 79 (43+f.val)

def vertex (k : Fin 79) : Vertex :=
  if k.val<16 then .anchor (Fin.ofNat 16 k.val)
  else if k.val<43 then .center (Fin.ofNat 27 (k.val-16))
  else .witness (Fin.ofNat 36 (k.val-43))

@[simp] theorem vertex_code (v : Vertex) : vertex (code v)=v := by
  cases v with
  | anchor i => exact (by decide +kernel : ∀ i : Fin 16, vertex (code (.anchor i)) = .anchor i) i
  | center i => exact (by decide +kernel : ∀ i : Fin 27, vertex (code (.center i)) = .center i) i
  | witness i => exact (by decide +kernel : ∀ i : Fin 36, vertex (code (.witness i)) = .witness i) i

def pairs : List (Fin 16 × Fin 16) :=
  (List.finRange 16).flatMap fun i => ((List.finRange 16).filter fun j => i.val<j.val).map fun j => (i,j)

def pairTable := pairs.toArray
def pair (e : Fin 120) := pairTable.getD e.val (0,0)
def datum (w : Row) (e : Fin 120) (i : Nat) : ℤ := w.pair.getD (6*e.val+i) 0

def rodTerm (r : Row) (e : Fin 140) : ℚ × Atom 79 :=
  ((r.weights.getD e.val 0 : ℚ),.rod (code (rod r e).1) (code (rod r e).2))

def responseTerm (r : Row) (e : Fin 120) : ℚ × Atom 79 :=
  (-(datum r e 0 : ℚ),.rod (code (.anchor (pair e).1)) (code (.anchor (pair e).2)))

/-- Fix one translation mode. The grounded point vanishes for the placement
used in the proof, so the extra norm contributes exactly zero. -/
def terms (r : Row) : Terms 79 :=
  (10^12, .norm 0) :: (List.ofFn (rodTerm r) ++ List.ofFn (responseTerm r))

private theorem eval_sum (z : Fin 79 → Point) (ts : Terms 79) :
    eval z ts = (ts.map (fun t => (t.1 : ℝ) * t.2.eval z)).sum := by
  induction ts with
  | nil => rfl
  | cons a ts ih => simp only [eval,List.map_cons,List.sum_cons,ih]

def den : ℚ := 10^12
def turnsScale : ℚ := 10^15
def trigScale : ℚ := 10^13
def gapCap : ℚ := 72475077327373/10^15

def cw (w : Row) (e : Fin 120) : ℚ := (datum w e 0 : ℚ) / den

theorem boundary_le {r : Row} (hg : check (terms r) = true) (z : Vertex → Point) :
    (∑ e, (cw r e : ℝ)*sqDist (z (.anchor (pair e).1)) (z (.anchor (pair e).2))) ≤ DiskCovering.N28.Lower.Minimality.Flat27.energy r z := by
  let t (k : Fin 79) : Point := ((z (vertex k)).1-(z (vertex 0)).1,
    (z (vertex k)).2-(z (vertex 0)).2)
  have hz : sqNorm (t 0) = 0 := by simp [t,sqNorm]
  have ht (a b : Vertex) : sqDist (t (code a)) (t (code b)) = sqDist (z a) (z b) := by
    simp only [t,vertex_code,sqDist]
    ring
  have h := check_sound (terms r) hg t
  rw [terms,eval_sum] at h
  simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    rodTerm,responseTerm,Energy.Schur.Exact.HermitianSchur.Atom.eval,ht,hz,mul_zero,zero_add,
    Rat.cast_natCast,Rat.cast_neg,Rat.cast_intCast,neg_mul,Finset.sum_neg_distrib] at h
  have hraw : (∑ e, (datum r e 0 : ℝ)*sqDist (z (.anchor (pair e).1)) (z (.anchor (pair e).2))) ≤
      ∑ e : Fin 140, (r.weights.getD e.val 0 : ℝ)*sqDist (z (rod r e).1) (z (rod r e).2) := by
    linarith only [h]
  have hdiv := div_le_div_of_nonneg_right hraw (show (0:ℝ) ≤ 10^12 by norm_num)
  unfold DiskCovering.N28.Lower.Minimality.Flat27.energy weight cw den
  push_cast
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  exact hdiv

def circle (w : Row) : Certificate 16 120 where
  gapCap := gapCap
  anchor i := (w.anchor.getD i.val 0 : ℚ)/turnsScale
  pairs e := ⟨(pair e).1,(pair e).2,cw w e,(datum w e 1 : ℚ)/trigScale,2,
    (datum w e 2 : ℚ)/trigScale,(datum w e 3 : ℚ)/trigScale,
    (datum w e 4 : ℚ)/trigScale,(datum w e 5 : ℚ)/trigScale⟩
  gram := ⟨#[],#[],0⟩
  negativeUpperThreshold := fun _ => 0
  negativeLowerThreshold := fun _ => 0
  negativeRadius := fun _ => 0
  linearThreshold := 0

def cost (r : Row) : ℚ :=
  (∑ e : Fin 140, (r.weights.getD e.val 0 : ℚ)/10^12)*upperRadiusQ^2

def energyLower (r : Row) : ℚ := cost r + 1/10^10

def acceptsRow (r : Row) : Bool :=
  decide (r.faces.size = 108 ∧ r.weights.size = 140 ∧ r.anchor.size = 16 ∧ r.pair.size = 720 ∧
    (∀ i : Fin 108, r.faces.getD i.val 27 < 27) ∧ (∀ i : Fin 140, 0 < r.weights.getD i.val 0)) &&
    check (terms r) && Energy.Simplex.SignedCircleCertificate.baseCheck (circle r) &&
    Energy.Simplex.SignedCircleSimplex.checkCore (circle r) (fun _ => 1) (energyLower r)

theorem row_sound {r : Row} (h : acceptsRow r=true) (g u : Fin 16 → ℝ)
    (hc : CappedTurns (circle r) g u) (z : Vertex → Point) (hrod : RodsWithin r z upperRadius)
    (phase : ℝ) (hcircle : ∀ i, z (.anchor i) = Energy.Graph.BoundaryResponse.circlePoint (phase+u i)) : False := by
  obtain ⟨ha,hcore⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hb,hbase⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨hd,hgram⟩ := Bool.and_eq_true_iff.mp hb
  have hcheck : Energy.Simplex.SignedCircleSimplex.check (circle r) (fun _ => 1) (energyLower r)=true :=
    Bool.and_eq_true_iff.mpr ⟨hbase,hcore⟩
  have hl := Energy.Simplex.SignedCircleSimplex.check_sound _ _ _ hcheck g u hc
  have he := boundary_le hgram z
  have hdist (i j) : sqDist (z (.anchor i)) (z (.anchor j)) =
      2*(1-Real.cos (2*Real.pi*(u j-u i))) := by
    rw [hcircle,hcircle,Energy.Graph.BoundaryResponse.circle_chord]
    rw [show phase+u j-(phase+u i)=u j-u i by ring]
  have hbnd : Energy.Simplex.SignedCircleCertificate.energy (circle r) u ≤ DiskCovering.N28.Lower.Minimality.Flat27.energy r z := by
    simp_rw [hdist] at he
    simpa only [Energy.Simplex.SignedCircleCertificate.energy,circle,mul_left_comm,mul_assoc,mul_comm]
      using he
  have hcost : (cost r : ℝ) = budget r upperRadius := by
    simp [cost,budget,weight,upperRadius]
  have hs := (hl.trans hbnd).trans (energy_le hrod)
  change ((cost r+1/10^10 : ℚ) : ℝ) ≤ _ at hs
  rw [Rat.cast_add,hcost] at hs
  linarith

structure Ordered (z : Vertex → Point) (g u : Fin 16 → ℝ) (phase : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ g i
  cap : ∀ i, g i ≤ (gapCap : ℝ)
  total : ∑ i, g i=1
  angles : ∀ i, u i=∑ j ∈ prefixSet i, g j
  point : ∀ i, z (.anchor i)=Energy.Graph.BoundaryResponse.circlePoint (phase+u i)

end DiskCovering.N28.Lower.Minimality.Flat27.Physical
