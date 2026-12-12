module

public import DiskCovering.N29.Lower.B15.Bridge.RingAngles
public import DiskCovering.N29.Lower.B15.Bridge.SourceCharge
public import DiskCovering.Energy.Graph.ClosedTurnGaps
public import DiskCovering.Energy.Analytic.QuadraticCosine
meta import DiskCovering.N29.Lower.B15.Bridge.RingAngles
meta import DiskCovering.N29.Lower.B15.Bridge.SourceCharge
meta import DiskCovering.Energy.Graph.ClosedTurnGaps
meta import DiskCovering.Energy.Analytic.QuadraticCosine

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Plain.Net
open DiskCovering.N29.Lower.Classification (arcTurnCap)
open DiskCovering.Energy.Graph (edgeNetwork)
open DiskCovering.N29.Lower.Classification Exact.Interval DiskCovering.Energy DiskCovering.Energy.Graph DiskCovering.Energy.Analytic.QuadraticSimplex DiskCovering.Energy.Graph.Exact.ClosedTurnGaps
open scoped BigOperators Classical
noncomputable section

abbrev I := Fin 15
abbrev Node := Fin 68
abbrev E := Fin 111
abbrev Pair := I×I
def anchor (i : I) : Node := ⟨i.val,by omega⟩
def site (s : Fin 26) : Node := ⟨15+s.val,by omega⟩
def witness (f : Fin 27) : Node := ⟨41+f.val,by omega⟩
def boundary (p : Pair) := (anchor p.1,anchor p.2)
def graph {A : Type*} [Fintype A] (ed : A→Node×Node) (w : A→Int) (i j : Node) : Int :=
  ∑ a,if (ed a).1≠(ed a).2 then (if (ed a).1=i ∧ (ed a).2=j then w a else 0)+
    (if (ed a).1=j ∧ (ed a).2=i then w a else 0) else 0
theorem graph_cast {A : Type*} [Fintype A] (e : A→Node×Node) (w : A→Int) :
    DiskCovering.N29.Lower.Energy.SignedRoundedSchur.realMatrix (graph e w)=edgeNetwork e (fun a => (w a:ℝ)) := by
  funext i j
  unfold DiskCovering.N29.Lower.Energy.SignedRoundedSchur.realMatrix graph edgeNetwork
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp only [Int.cast_add,Int.cast_zero]
def mask (p : Pair) (i : I) := decide (p.1≤ i ∧ i<p.2)
def mode (p : Pair) : Fin 14 := ⟨(p.2.val-p.1.val-1)%14,by omega⟩
private theorem indices : ∀ p : Pair,p.1<p.2 →
    (Finset.univ.filter (fun i => mask p i=true)).card=(mode p).val+1 := by native_decide
/-- The signed phase itself, before taking cosine, in the same single deficit simplex. -/
theorem circle_phases {g : I→ℝ} (sum : (∑ i,g i)=2*Real.pi)
    (dom : ∀ i,0≤g i ∧ g i≤2*Real.pi*(arcTurnCap:ℝ)) :
    ∃ y : I→ℝ,(∀ k,0≤y k) ∧ (∑ k,y k)=1 ∧ ∀ p : Pair,p.1<p.2 →
      center (mode p)+∑ k,y k*(H*signR (mask p k))=prefixSum g p.2.val-prefixSum g p.1.val := by
  let U := 2*Real.pi*(arcTurnCap:ℝ)
  let R := 2*Real.pi*(slack:ℝ)
  let y := DiskCovering.Energy.Analytic.GapSimplex.coordinate U R g
  have pos : 0<R := by
    have hs : 0<(slack:ℝ) := by norm_num [slack,arcTurnCap]
    exact mul_pos (by positivity) hs
  have id : R=(15:ℝ)*U-2*Real.pi := by dsimp [R,U,slack]; push_cast; ring
  have hy : ∀ k,0≤y k := DiskCovering.Energy.Analytic.GapSimplex.coordinate_nonneg U R g pos (fun k => (dom k).2)
  have ys : ∑ k,y k=1 := DiskCovering.Energy.Analytic.GapSimplex.coordinate_sum U (2*Real.pi) R g pos id sum
  have phase (p : Pair) (lt : p.1<p.2) : center (mode p)+∑ k,y k*(H*signR (mask p k))=
      prefixSum g p.2.val-prefixSum g p.1.val := by
    let sub := Finset.univ.filter (fun k => mask p k=true)
    have calcMask (k : I) :
        (if k.val<p.2.val then g k else 0)-(if k.val<p.1.val then g k else 0)=
          (if mask p k then g k else 0) := by
      have order : p.1.val<p.2.val := lt
      simp only [mask,decide_eq_true_eq,Fin.lt_def,Fin.le_def]
      split_ifs <;> first | omega | ring
    have rhs : prefixSum g p.2.val-prefixSum g p.1.val=∑ k∈sub,g k := by
      simp only [prefixSum,←Finset.sum_sub_distrib,calcMask,sub,Finset.sum_filter]
    have signed (k : I) : y k*(H*signR (mask p k))=
        H*y k-2*H*(if mask p k then y k else 0) := by cases mask p k <;> simp [signR] <;> ring
    have sumGap : (∑ k∈sub,g k)=(sub.card:ℝ)*U-R*(∑ k∈sub,y k) := by
      have each := fun k => DiskCovering.Energy.Analytic.GapSimplex.gap_reconstruct U R g pos k
      simp_rw [each]; simp [y,Finset.sum_sub_distrib,←Finset.mul_sum,nsmul_eq_mul]
    have subc : sub.card=(mode p).val+1 := indices p lt
    rw [rhs,sumGap,subc]
    simp only [signed,Finset.sum_sub_distrib,←Finset.mul_sum,ys,mul_one,←Finset.sum_filter]
    dsimp only [center,centerTurn,U,R,H,sub]
    push_cast; ring
  exact ⟨y,hy,ys,phase⟩

/-- One shared simplex coordinate describes the physical 15-anchor circle
for all scalar angular families and either handedness. -/
theorem circle_coordinates {g : I→ℝ} {base : ℝ} (sum : (∑ i,g i)=2*Real.pi)
    (dom : ∀ i,0≤g i ∧ g i≤2*Real.pi*(arcTurnCap:ℝ)) (q : I→Point)
    (angles : ∀ i,q i=(Real.cos (base+prefixSum g i.val),Real.sin (base+prefixSum g i.val))) :
    ∃ y : I→ℝ,(∀ k,0≤y k) ∧ (∑ k,y k)=1 ∧ ∀ p : Pair,p.1<p.2 →
      sqDist (q p.1) (q p.2)=2*(1-Real.cos (center (mode p)+∑ k,y k*(H*signR (mask p k)))) := by
  obtain ⟨y,hy,ys,phase⟩ := circle_phases sum dom
  have dist (p : Pair) (lt : p.1<p.2) : sqDist (q p.1) (q p.2)=
      2*(1-Real.cos (center (mode p)+∑ k,y k*(H*signR (mask p k)))) := by
    rw [phase p lt,angles,angles]
    let i := base+prefixSum g p.1.val
    let j := base+prefixSum g p.2.val
    rw [show prefixSum g p.2.val-prefixSum g p.1.val=j-i by dsimp [i,j]; ring,Real.cos_sub]
    dsimp only [sqDist]
    change (Real.cos i-Real.cos j)^2+(Real.sin i-Real.sin j)^2=_
    nlinarith only [Real.sin_sq_add_cos_sq i,Real.sin_sq_add_cos_sq j]
  exact ⟨y,hy,ys,dist⟩

theorem whole_circle (w : Pair→ℤ) (bound : ℚ) (hw : ∀ p,0≤w p)
    (upper : ∀ p : Pair,¬p.1<p.2 → w p=0)
    (floor : ∀ a b : I,bound+1≤∑ p : Pair,2*(w p:ℚ)*low (mode p) (mask p a) (mask p b))
    {g : I→ℝ} {base : ℝ} (sum : (∑ i,g i)=2*Real.pi)
    (dom : ∀ i,0≤g i ∧ g i≤2*Real.pi*(arcTurnCap:ℝ)) (q : I→Point)
    (angles : ∀ i,q i=(Real.cos (base+prefixSum g i.val),Real.sin (base+prefixSum g i.val))) :
    (bound:ℝ)<∑ p : Pair,(w p:ℝ)*sqDist (q p.1) (q p.2) := by
  obtain ⟨y,hy,ys,dist⟩ := circle_coordinates sum dom q angles
  let term := fun (p : Pair) (a b : I) => 2*(w p:ℝ)*(low (mode p) (mask p a) (mask p b):ℝ)
  have avg (p : Pair) : average y (term p) ≤ (w p:ℝ)*sqDist (q p.1) (q p.2) := by
    dsimp only [term]
    rw [average_smul]
    by_cases lt : p.1<p.2
    · rw [dist p lt]
      have z := mul_le_mul_of_nonneg_left (angle_price (mode p) (mask p) y hy ys)
        (show (0:ℝ)≤2*(w p:ℝ) by
          have a : (0:ℝ)≤w p := by exact_mod_cast hw p
          linarith)
      linarith only [z]
    · simp [upper p lt]
  have c (a b : I) : (bound:ℝ)+1≤∑ p,term p a b := by dsimp [term]; exact_mod_cast floor a b
  have total := average_mono y hy _ _ c
  rw [average_const y ys,DiskCovering.Energy.Analytic.QuadraticCosine.average_sum] at total
  linarith only [total,Finset.sum_le_sum (s:=Finset.univ) (fun p _ => avg p)]

theorem ordered_phases {q : Slot→Point} {g : Slot→ℝ} (h : Ordered q g) :
    ∃ base : ℝ,∀ i,q i=(Real.cos (base+prefixSum g i.val),Real.sin (base+prefixSum g i.val)) := by
  obtain ⟨u,_,hu⟩ := Geometry.UnitDiskVoronoi.exists_boundary_turn_param (h.unit_length 0)
  let base := 2*Real.pi*u
  refine ⟨base,?_⟩
  intro i
  induction i using Fin.induction with
  | zero => simpa [base,Geometry.UnitDiskVoronoi.boundaryPoint] using hu.symm
  | succ i ih =>
    have next := (by decide : ∀ j : Fin 14,j.castSucc+1=j.succ) i
    have hp := h.transport i.castSucc
    rw [next,ih] at hp
    have update : base+prefixSum g i.succ.val=base+prefixSum g i.castSucc.val+g i.castSucc := by
      have step : prefixSum g (i.val+1)-prefixSum g i.val=g i.castSucc := prefix_step g i.castSucc
      change base+prefixSum g (i.val+1)=base+prefixSum g i.val+g i.castSucc
      linarith only [step]
    rw [hp,update]
    ext <;> dsimp [Residual.Receiver00.rotate] <;> simp only [Real.cos_add,Real.sin_add] <;> ring

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Plain.Net
