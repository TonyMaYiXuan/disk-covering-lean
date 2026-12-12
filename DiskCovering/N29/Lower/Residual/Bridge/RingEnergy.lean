module

public import DiskCovering.N29.Lower.Residual.Bridge.RingAngles
public import DiskCovering.N29.Lower.Residual.Bridge.Trace
public import DiskCovering.Energy.Graph.ClosedTurnGaps
public import DiskCovering.Energy.Analytic.QuadraticCosine
meta import DiskCovering.N29.Lower.Residual.Bridge.RingAngles
meta import DiskCovering.N29.Lower.Residual.Bridge.Trace
meta import DiskCovering.Energy.Graph.ClosedTurnGaps
meta import DiskCovering.Energy.Analytic.QuadraticCosine

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring
open DiskCovering.Energy.Graph (edgeNetwork weightedEnergy)
open DiskCovering.N29.Lower.Classification Exact.Interval DiskCovering.Energy DiskCovering.Energy.Graph DiskCovering.Energy.Analytic.QuadraticSimplex DiskCovering.Energy.Graph.Exact.ClosedTurnGaps
open scoped BigOperators Classical
noncomputable section

abbrev I := Fin 17
abbrev Node := Fin 72
abbrev E := Fin 118
abbrev Pair := I×I
def anchor (i : I) : Node := ⟨i.val,by omega⟩
def site (s : Fin 27) : Node := ⟨17+s.val,by omega⟩
def witness (f : Fin 28) : Node := ⟨44+f.val,by omega⟩
def tri (j : Fin 28) : Finset (Fin 27) := let f := faceRows.get j; {f.1,f.2.1,f.2.2}
def sourceRows := Finset.univ.image tri
def edge (e : E) : Node×Node :=
  if h : e.val<84 then
    let f : Fin 28 := ⟨e.val/3,by omega⟩
    let t := faceRows.get f
    (site (if e.val%3=0 then t.1 else if e.val%3=1 then t.2.1 else t.2.2),witness f)
  else
    let i : I := ⟨(e.val-84)/2,by omega⟩
    (site (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (if (e.val-84)%2=0 then i else i+1)),anchor i)
def boundary (p : Pair) := (anchor p.1,anchor p.2)
def money (e : E) : Int := (weights.get e*scale:ℕ)
def kept (p : Pair) : Int :=
  if p.1<p.2 then (conductance.getD p.1.val #[]).getD p.2.val 0 else 0
def graph {A : Type*} [Fintype A] (ed : A→Node×Node) (w : A→Int) (i j : Node) : Int :=
  ∑ a,if (ed a).1≠(ed a).2 then (if (ed a).1=i ∧ (ed a).2=j then w a else 0)+
    (if (ed a).1=j ∧ (ed a).2=i then w a else 0) else 0
def cert : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Certificate 72 where
  boundary := 17
  pivots := (List.range 55).reverse.map (·+17)
  input := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (graph edge money)
  output := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (graph boundary kept)

theorem schur : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 55 cert=true := by native_decide
theorem graph_cast {A : Type*} [Fintype A] (e : A→Node×Node) (w : A→Int) :
    DiskCovering.N29.Lower.Energy.SignedRoundedSchur.realMatrix (graph e w)=edgeNetwork e (fun a => (w a:ℝ)) := by
  funext i j
  unfold DiskCovering.N29.Lower.Energy.SignedRoundedSchur.realMatrix graph edgeNetwork
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : (e a).1 ≠ (e a).2
  · rw [ite_eq_left h, ite_eq_left h, Int.cast_add]
    split_ifs <;> simp only [Int.cast_zero]
  · simp only [ite_eq_right h, Int.cast_zero]
theorem response (z : Node→Point) : weightedEnergy boundary (fun p => (kept p:ℝ)) z≤
    weightedEnergy edge (fun e => (money e:ℝ)) z := by
  have h := schur
  rw [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal_eq] at h
  have J := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.check_sound cert h z z (fun _ _ => rfl)
  simpa only [cert,DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView_ofMatrix,graph_cast,networkEnergy_edgeNetwork] using J

def mask (p : Pair) (i : I) := decide (p.1 ≤ i ∧ i < p.2)
def mode (p : Pair) : Fin 16 := ⟨(p.2.val-p.1.val-1)%16,by omega⟩
def limit := (∑ e : E,(money e:ℚ))*Root.cap^2

private theorem indices : ∀ p : Pair,p.1<p.2 →
    (Finset.univ.filter (fun i => mask p i=true)).card=(mode p).val+1 := by native_decide
private theorem coeff : ∀ a b : I,limit+1≤
    ∑ p : Pair,2*(kept p:ℚ)*low (mode p) (mask p a) (mask p b) := by native_decide
private theorem positive : ∀ p,0≤kept p := by native_decide

private theorem lift {n b : ℕ} {d : Fin n→Point} {o : Fin b→Fin n} {t : TurnBox b}
    (eq : b=17) (H : StrictArcFamily o d t) :
    ∃ g : I→ℝ,∃ base : ℝ,(∑ i,g i)=2*Real.pi ∧
      (∀ i,0≤g i ∧ g i≤2*Real.pi*(arcTurnCap:ℝ)) ∧
      ∀ i : I,2*Real.pi*(t (finCongr eq.symm i).succ).val=base+prefixSum g i.val := by
  subst b
  let g := fun i : I => 2*Real.pi*arcGap t (i+1)
  have all : (∑ i : I,arcGap t (i+1))=∑ i,arcGap t i := Equiv.sum_comp (Equiv.addRight (1:I)) _
  refine ⟨g,2*Real.pi*(t (0:I).succ).val,?_,?_,?_⟩
  · simp only [g,←Finset.mul_sum,all,H.degree_one,mul_one]
  · intro i; exact ⟨mul_nonneg (by positivity) (H.gap_positive _).le,
      mul_le_mul_of_nonneg_left (H.gap_capped _).le (by positivity)⟩
  · intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have step : prefixSum g (i.val + 1) - prefixSum g i.val = g i.castSucc :=
        prefix_step g i.castSucc
      have same := (by decide : ∀ i : Fin 16,i.castSucc+1=i.succ) i
      have gap : g i.castSucc =
          2*Real.pi*(t i.succ.succ).val - 2*Real.pi*(t i.castSucc.succ).val := by
        dsimp only [g]
        rw [same]
        dsimp only [arcGap]
        rw [show i.succ.castSucc = i.castSucc.succ from Fin.ext rfl]
        ring
      rw [gap] at step
      change 2*Real.pi*(t i.succ.succ).val=_+prefixSum g (i.val+1)
      change 2*Real.pi*(t i.castSucc.succ).val=_+prefixSum g i.val at ih
      linarith only [step,ih]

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
  have id : R=(17:ℝ)*U-2*Real.pi := by dsimp [R,U,slack]; push_cast; ring
  have hy : ∀ k,0≤y k := DiskCovering.Energy.Analytic.GapSimplex.coordinate_nonneg U R g pos (fun k => (dom k).2)
  have ys : ∑ k,y k=1 := DiskCovering.Energy.Analytic.GapSimplex.coordinate_sum U (2*Real.pi) R g pos id sum
  have phase (p : Pair) (lt : p.1<p.2) : center (mode p)+∑ k,y k*(H*signR (mask p k))=
      prefixSum g p.2.val-prefixSum g p.1.val := by
    let sub := Finset.univ.filter (fun k => mask p k=true)
    have calcMask (k : I) :
        (if k.val<p.2.val then g k else 0)-(if k.val<p.1.val then g k else 0)=
          (if mask p k then g k else 0) := by
      change (if k < p.2 then g k else 0) - (if k < p.1 then g k else 0) = _
      by_cases l : k < p.1
      · have r : k < p.2 := l.trans lt
        simp [mask, l, r]
      · by_cases r : k < p.2
        · have on : p.1 ≤ k ∧ k < p.2 := ⟨le_of_not_gt l, r⟩
          simp [mask, l, r, on]
        · simp [mask, l, r]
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

/-- One shared simplex coordinate describes the physical 17-anchor circle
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

private def place (q : I→Point) (s : Fin 27→Point) (w : Fin 28→Point) (k : Node) :=
  if h : k.val<17 then q ⟨k.val,h⟩ else if h' : k.val<44 then s ⟨k.val-17,by omega⟩ else w ⟨k.val-44,by omega⟩

/-- Terminal row zero accepts any consistent source labeling and cyclic owner origin. -/
theorem physical_impossible {r : ℝ} (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) (q : I→Point) (v : Fin 27→Point)
    (g : I→ℝ) (base : ℝ) (gs : (∑ i,g i)=2*Real.pi)
    (domain : ∀ i,0≤g i ∧ g i≤2*Real.pi*(arcTurnCap:ℝ))
    (phaseRep : ∀ i,q i=(Real.cos (base+prefixSum g i.val),Real.sin (base+prefixSum g i.val)))
    (select : ∀ a : Fin 28,∃ w : Point,∀ i∈tri a,sqDist (v i) w≤r^2)
    (both : ∀ k : I,sqDist (v (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer k)) (q k)≤r^2 ∧ sqDist (v (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (k+1))) (q k)≤r^2) :
    False := by
  choose w paid using select
  let z := place q v w
  have anc (i) : z (anchor i)=q i := by simp [z,place,anchor,i.isLt]
  have cen (i : Fin 27) : z (site i)=v i := by
    have lo : ¬17 + i.val < 17 := by omega
    have hi : 17 + i.val < 44 := by omega
    simp only [z, place, site, lo, hi, ↓reduceDIte]
    congr 1
    exact Fin.ext (by simp)
  have wit (i : Fin 28) : z (witness i)=w i := by
    have lo : ¬44 + i.val < 17 := by omega
    have hi : ¬44 + i.val < 44 := by omega
    simp only [z, place, witness, lo, hi, ↓reduceDIte]
    congr 1
    exact Fin.ext (by simp)
  have rods (e : E) : sqDist (z (edge e).1) (z (edge e).2)≤r^2 := by
    unfold edge
    by_cases h : e.val < 84
    · simp only [h, ↓reduceDIte]
      rw [cen, wit]
      apply paid
      split_ifs <;> simp [tri]
    · simp only [h, ↓reduceDIte]
      rw [cen, anc]
      split_ifs
      · exact (both _).1
      · exact (both _).2
  have cap := pow_le_pow_left₀ hr hu 2
  have budget : weightedEnergy edge (fun e => (money e:ℝ)) z≤(limit:ℝ) := by
    unfold weightedEnergy limit
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_left ((rods e).trans cap)
    unfold money
    positivity
  have lhs := (response z).trans budget
  change (∑ p,(kept p:ℝ)*sqDist (z (anchor p.1)) (z (anchor p.2)))≤(limit:ℝ) at lhs
  simp only [anc] at lhs
  exact (whole_circle kept limit positive (fun p hp => by simp [kept,hp]) coeff gs domain q phaseRep).not_ge lhs

/-- The first positive-conductance survivor of the source window filter.
Both original angular phases and all 118 radius inequalities are supplied
by the original retained disk itself. -/
theorem impossible {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17}
    (Y : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Realization D hb sourceRows) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : False := by
  let q := fun k : I => switchPoint D.turns (finCongr hb.symm k)
  let v := fun k : Fin 27 => d (Y.l k)
  obtain ⟨g,base,gs,domain,phase⟩ := lift hb D.arcs
  have phaseRep (i : I) : q i=(Real.cos (base+prefixSum g i.val),Real.sin (base+prefixSum g i.val)) := by
    change (Real.cos _,Real.sin _) = _
    rw [phase i]
  have select (a : Fin 28) : ∃ w : Point,∀ i∈tri a,sqDist (v i) w≤r^2 := by
    have real' := Y.faces (tri a) (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    obtain ⟨w,_,inc⟩ := D.face_rods hc real'
    exact ⟨w,fun i hi => (inc (Y.l i) (Finset.mem_image_of_mem _ hi)).1⟩
  have both (k : I) : sqDist (v (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer k)) (q k)≤r^2 ∧ sqDist (v (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (k+1))) (q k)≤r^2 := by
    obtain ⟨_,eq,inc⟩ := D.arcs.closed_arcs.switch_incidence hc (finCongr hb.symm k)
    rw [DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.castNext hb.symm] at eq
    have swap (a b : Point) : sqDist a b=sqDist b a := by unfold sqDist; ring
    simp only [v,q,Y.rim,swap (d _) (switchPoint _ _)]
    exact ⟨inc,eq ▸ inc⟩
  exact physical_impossible hc.1 hu q v g base gs domain phaseRep select both

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring
