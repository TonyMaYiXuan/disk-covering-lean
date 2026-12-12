module

public import DiskCovering.N27.Lower.B17.RingArea.Original
meta import DiskCovering.N27.Lower.B17.RingArea.Original
public import DiskCovering.N27.Lower.Classification.OuterFanGrammar
meta import DiskCovering.N27.Lower.Classification.OuterFanGrammar

@[expose] public section

namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.FanArea
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.N27.Lower.Classification.OuterFanGrammar DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped BigOperators

def edges {n : Nat} (t : Triangle n) : Finset (Fin n × Fin n) :=
  {(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}

def boundary (n : Nat) := Finset.univ.image (fun i : Fin n => (i,finRotate n i))

def checker {n : Nat} (g : Faces n) : Bool :=
  decide (g.card=n-2 ∧ boundaryEdges g edges=boundary n) &&
  g.checkAll fun t =>
    decide (t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) &&
    g.checkAll (fun u => (edges t).checkAll fun e => decide (e ∈ edges u → t=u))

private theorem checked_small :
    (catalog 3).checkAll checker = true ∧ (catalog 4).checkAll checker=true ∧
    (catalog 5).checkAll checker=true ∧ (catalog 6).checkAll checker=true ∧
    (catalog 7).checkAll checker=true := by native_decide

theorem checked {n : Nat} (hn : 3≤n ∧ n≤7) (g : Faces n) (hg : g∈catalog n) :
    checker g = true := by
  have hx : (catalog n).checkAll checker=true := by
    rcases checked_small with ⟨a,b,c,d,e⟩
    obtain ⟨hlo,hhi⟩ := hn
    interval_cases n
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e
  exact (Finset.checkAll_eq_true _ _).mp hx g hg

noncomputable section

theorem polygon_bound {n : Nat} (hn : 3≤n ∧ n≤7) (g : Faces n) (hg : g∈catalog n)
    (v : Fin n → Point) (r : ℝ)
    (transport : ∀ t∈g, ∃ p : Point,
      sqDist p (v t.1)≤r^2 ∧ sqDist p (v t.2.1)≤r^2 ∧ sqDist p (v t.2.2)≤r^2) :
    (∑ i : Fin n, cross (v i) (v (finRotate n i))) ≤ 2*((n-2 : Nat) : ℝ)*DiskCovering.N27.Lower.Classification.Area14.faceCap*r^2 := by
  classical
  obtain ⟨h₀,hfaces⟩ := Bool.and_eq_true_iff.mp (checked hn g hg)
  obtain ⟨hcount,hboundary⟩ := (of_decide_eq_true h₀ : g.card=n-2 ∧ _)
  let val : Fin n × Fin n → ℝ := fun e => cross (v e.1) (v e.2)/2
  have incidence := (Finset.checkAll_eq_true _ _).mp hfaces
  have hs := sum_faces_eq_boundary g edges val
    (fun t ht u hu e he he' =>
      (of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp
        ((Finset.checkAll_eq_true _ _).mp (Bool.and_eq_true_iff.mp (incidence t ht)).2 u hu) e he)) he')
    (fun e _ => by dsimp [val,cross]; ring)
  rw [hboundary,boundary,Finset.sum_image] at hs
  · have prices (t : Triangle n) (ht : t∈g) :
        (∑ e∈edges t, val e) ≤ DiskCovering.N27.Lower.Classification.Area14.faceCap*r^2 := by
      obtain ⟨p,hp,hq,hr⟩ := transport t ht
      have triangle := DiskCovering.N27.Lower.Classification.Area14.triangle_le hp hq hr
      obtain ⟨h1,h2,h3⟩ := (of_decide_eq_true (Bool.and_eq_true_iff.mp (incidence t ht)).1 :
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1)
      have p1 : (t.1,t.2.1) ≠ (t.2.1,t.2.2) := fun eq => h1 (congrArg Prod.fst eq)
      have p2 : (t.1,t.2.1) ≠ (t.2.2,t.1) := fun eq => h3 (congrArg Prod.fst eq).symm
      have p3 : (t.2.1,t.2.2) ≠ (t.2.2,t.1) := fun eq => h2 (congrArg Prod.fst eq)
      simp [edges,p1,p2,p3,val] 
      dsimp [orient,cross,vsub] at triangle ⊢
      linarith only [triangle]
    have hsum := Finset.sum_le_sum prices
    simp only [Finset.sum_const,nsmul_eq_mul,hcount] at hsum
    rw [hs] at hsum
    dsimp only [val] at hsum
    rw [←Finset.sum_div] at hsum
    linarith only [hsum]
  · intro i _ j _ h
    exact congrArg Prod.fst h

end
end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.FanArea
