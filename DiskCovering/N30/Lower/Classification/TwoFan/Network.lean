module

public import DiskCovering.N30.Lower.Classification.TwoFan.Envelope
public import DiskCovering.Energy.Graph.RoundedSchur
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFan.Prices
open Energy.Graph (edgeNetwork weightedEnergy)
open DiskCovering.Energy Energy.Graph DiskCovering.Exact Exact.Certificate Exact.Interval Energy.Graph.Exact.CyclicAngleTransport
open scoped BigOperators

def anchorNode (i : Fin 9) : Fin 31 := ⟨i.val, by omega⟩
def budget : ℚ := (3867/10000)^2
def precision : ℕ := 1000000

/-- The edge labels are determined by the face list, in physical paper order. -/
def rod (faces : Fin 11 → Fin 3 → Fin 11) (e : Fin 51) : Fin 31 × Fin 31 :=
  if h : e.val < 18 then
    (⟨e.val/2, by omega⟩,
      ⟨9 + ((e.val/2 + e.val%2)%9), by omega⟩)
  else
    let f : Fin 11 := ⟨(e.val-18)/3, by omega⟩
    let k : Fin 3 := ⟨(e.val-18)%3, by omega⟩
    (⟨9+(faces f k).val, by have := (faces f k).isLt; omega⟩,
      ⟨20+f.val, by omega⟩)

def sourceFace (a : Fin 8) (p : Fin 5) (f : Fin 11) (k : Fin 3) : Fin 11 :=
  let shell (j : ℕ) : Fin 11 := ⟨(a.val+j)%8, by omega⟩
  if f.val < 8 then
    ![if f.val < p.val+2 then 9 else 10, shell f.val, shell (f.val+1)] k
  else if f.val < 10 then
    ![9,10,shell (if f.val=8 then 0 else p.val+2)] k
  else ![7,8,0] k

def zeroFace (a : Fin 9) (n : ℕ) (f : Fin 11) (k : Fin 3) : Fin 11 :=
  let shell (j : ℕ) : Fin 11 := ⟨(a.val+j)%9, by omega⟩
  if f.val < 9 then
    ![if f.val < n then 9 else 10, shell f.val, shell (f.val+1)] k
  else ![9,10,shell (if f.val=9 then 0 else n)] k

def pairEdge (pairs : Fin 36 → Fin 9 × Fin 9) (e : Fin 36) : Fin 31 × Fin 31 :=
  (anchorNode (pairs e).1, anchorNode (pairs e).2)

def net {m : ℕ} (ed : Fin m → Fin 31 × Fin 31) (w : Fin m → ℕ) :
    Energy.Graph.RoundedSchur.Matrix 31 := fun i j =>
  ∑ e, if (ed e).1 ≠ (ed e).2 then
    (if (ed e).1 = i ∧ (ed e).2 = j then w e else 0) +
    (if (ed e).1 = j ∧ (ed e).2 = i then w e else 0) else 0

theorem net_eq {m : ℕ} (ed : Fin m → Fin 31 × Fin 31) (w : Fin m → ℕ) :
    Energy.Graph.RoundedSchur.realMatrix (net ed w) = edgeNetwork ed (fun e => (w e : ℝ)) := by
  funext i j
  unfold Energy.Graph.RoundedSchur.realMatrix net edgeNetwork
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_add, Nat.cast_zero]

structure Row where
  faces : Fin 11 → Fin 3 → Fin 11
  weight : Fin 51 → ℕ
  response : Fin 36 → ℕ

def pivots := (List.range 22).map (fun i => 9+i)
def SchurValid (pairs : Fin 36 → Fin 9 × Fin 9) (r : Row) : Prop :=
  Energy.Graph.RoundedSchur.WellFormed (net (rod r.faces) r.weight) ∧
  Energy.Graph.RoundedSchur.runIndicesTable (n := 31) pivots
    (Energy.Graph.RoundedSchur.tableOfMatrix (net (rod r.faces) r.weight)) =
    some (Energy.Graph.RoundedSchur.tableOfMatrix (net (pairEdge pairs) r.response))
instance (pairs : Fin 36 → Fin 9 × Fin 9) (r : Row) : Decidable (SchurValid pairs r) := by
  unfold SchurValid
  infer_instance

theorem response_bound (pairs : Fin 36 → Fin 9 × Fin 9) (r : Row)
    (hc : SchurValid pairs r) (z : Fin 31 → Point) (T : ℝ)
    (hrod : ∀ e, sqDist (z (rod r.faces e).1) (z (rod r.faces e).2) ≤ T) :
    weightedEnergy (pairEdge pairs) (fun e => (r.response e : ℝ)) z ≤
      (∑ e, (r.weight e : ℝ)) * T := by
  have hs := (Energy.Graph.RoundedSchur.runIndicesTable_sound (n:=31) pivots _ _
    (by simpa only [Energy.Graph.RoundedSchur.tableView_ofMatrix] using hc.1) hc.2).2 z
  simp only [Energy.Graph.RoundedSchur.tableView_ofMatrix, net_eq, networkEnergy_edgeNetwork] at hs
  refine hs.trans ?_
  unfold weightedEnergy
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hrod e) (Nat.cast_nonneg _))

theorem response_le (pairs : Fin 36 → Fin 9 × Fin 9) (r : Row)
    (hc : SchurValid pairs r) (z : Fin 31 → Point)
    (hrod : ∀ e, sqDist (z (rod r.faces e).1) (z (rod r.faces e).2) ≤ (budget : ℝ)) :
    weightedEnergy (pairEdge pairs) (fun e => (r.response e : ℝ)) z ≤
      (∑ e, (r.weight e : ℝ)) * (budget : ℝ) :=
  response_bound pairs r hc z _ hrod

def cost (pairs : Fin 36 → Fin 9 × Fin 9) (c : ℕ → Bool → Bool → ℤ)
    (r : Row) (k l : Fin 9) : ℤ :=
  ∑ e, 2 * (r.response e : ℤ) *
    c ((pairs e).2.val - (pairs e).1.val) (member (pairs e).1 (pairs e).2 k)
      (member (pairs e).1 (pairs e).2 l)

private theorem circle_dist (a b : ℝ) : sqDist (circle a) (circle b) =
    2*(1-Real.cos (b-a)) := by
  unfold sqDist circle
  dsimp
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

private theorem average_sum (x : Fin 9 → ℝ) (f : Fin 36 → Fin 9 → Fin 9 → ℝ)
    (s : Finset (Fin 36)) :
    Energy.Analytic.QuadraticSimplex.average x (fun i j => ∑ e ∈ s, f e i j) =
      ∑ e ∈ s, Energy.Analytic.QuadraticSimplex.average x (f e) := by
  induction s using Finset.induction_on with
  | empty => simp [Energy.Analytic.QuadraticSimplex.average]
  | insert a s h ih => simp only [Finset.sum_insert h, Energy.Analytic.QuadraticSimplex.average_add, ih]

theorem excluded (pairs : Fin 36 → Fin 9 × Fin 9) (c : ℕ → Bool → Bool → ℤ)
    (s : ℕ → Sample) (r : Row)
    (hc : SchurValid pairs r)
    (hp : ∀ e, (pairs e).1 ≤ (pairs e).2)
    (hsample : ∀ e, trigValid ((pairs e).2.val-(pairs e).1.val)
      (s ((pairs e).2.val-(pairs e).1.val)))
    (hlower : ∀ e a b, ((c ((pairs e).2.val-(pairs e).1.val) a b : ℤ) : ℚ) / precision ≤
      polarLower (s ((pairs e).2.val-(pairs e).1.val)) a b)
    (hpay : ∀ k l, (∑ e, (r.weight e : ℚ))*budget + 1 ≤
      (cost pairs c r k l : ℚ)/precision)
    (z : Fin 31 → Point) (φ : ℝ) (g : Fin 9 → ℝ)
    (hu : ∀ k, g k ≤ (cap : ℝ)) (hsum : ∑ k, g k = 2*Real.pi)
    (ha : ∀ i, z (anchorNode i) = circle (φ+anglePrefix g i))
    (hrod : ∀ e, sqDist (z (rod r.faces e).1) (z (rod r.faces e).2) ≤ (budget : ℝ)) :
    False := by
  obtain ⟨x,hx,hxsum,hphase⟩ := signed_domain g hu hsum
  let f (e : Fin 36) (k l : Fin 9) : ℝ :=
    (c ((pairs e).2.val-(pairs e).1.val) (member (pairs e).1 (pairs e).2 k)
      (member (pairs e).1 (pairs e).2 l) : ℝ) / (precision : ℝ)
  have he (e : Fin 36) : 2 * Energy.Analytic.QuadraticSimplex.average x (f e) ≤
      sqDist (z (pairEdge pairs e).1) (z (pairEdge pairs e).2) := by
    obtain ⟨i,j,hij⟩ : ∃ i j, pairs e = (i,j) := ⟨_,_,rfl⟩
    have h := chord_lower (s (j.val-i.val)) i j (by simpa [hij] using hsample e) x hx hxsum
      (f e) (by
        intro k l
        have hh := hlower e (member i j k) (member i j l)
        simp only [hij] at hh
        dsimp only [f]
        rw [hij]
        exact_mod_cast hh)
    have hij' : i ≤ j := by simpa [hij] using hp e
    rw [← hphase i j hij'] at h
    simp only [pairEdge,hij,ha,circle_dist]
    rw [show (φ+anglePrefix g j)-(φ+anglePrefix g i) = anglePrefix g j-anglePrefix g i by ring]
    linarith
  let T : ℝ := (∑ e, (r.weight e : ℝ))*(budget:ℝ)
  have pay (k l : Fin 9) : T + 1 ≤ ∑ e, 2*(r.response e:ℝ)*f e k l := by
    have h := hpay k l
    unfold cost at h
    have h' : T + 1 ≤ (∑ e, 2*(r.response e:ℝ)*
        (c ((pairs e).2.val-(pairs e).1.val) (member (pairs e).1 (pairs e).2 k)
          (member (pairs e).1 (pairs e).2 l) : ℝ))/(precision:ℝ) := by
      dsimp [T]
      exact_mod_cast h
    simpa only [f,Finset.sum_div,mul_div_assoc] using h'
  let J := fun k l => ∑ e, 2*(r.response e:ℝ)*f e k l
  have havg := Energy.Analytic.QuadraticSimplex.average_mono x hx (fun _ _ => T+1) J pay
  rw [Energy.Analytic.QuadraticSimplex.average_const x hxsum] at havg
  have hid : Energy.Analytic.QuadraticSimplex.average x J =
      ∑ e, (r.response e : ℝ)*(2*Energy.Analytic.QuadraticSimplex.average x (f e)) := by
    unfold J
    rw [average_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [Energy.Analytic.QuadraticSimplex.average_smul]
    ring
  have hupper := response_le pairs r hc z hrod
  unfold weightedEnergy at hupper
  have hsumle := Finset.sum_le_sum (s:=Finset.univ)
    (fun (e : Fin 36) _ => mul_le_mul_of_nonneg_left (he e) (Nat.cast_nonneg (r.response e)))
  rw [hid] at havg
  have hbad : T + 1 ≤ T := havg.trans (hsumle.trans hupper)
  linarith

end DiskCovering.N30.Lower.Classification.TwoFan.Prices
