module

public import DiskCovering.N26.Lower.B15.RimLast.ActualChartTurns
public import DiskCovering.N26.Lower.Minimality.FanTransport

@[expose] public section

namespace DiskCovering.N26.Lower.B15.RimLast.Residual.B15RimLast
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (FanPacket planePoint)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length sqNorm vsub)

open DiskCovering.N26.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N26.Lower.Minimality DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical Energy.Schur.Exact.HermitianSchur
open DiskCovering.N26.Lower.Exact.Kernels.AreaPrice
open DiskCovering.N26.Lower.Residual.FanTopology (Face Faces)

abbrev Vertex (nf ns : Nat) := Fin (nf+15+ns)

def nodeAt (nf ns v : ℕ) : Vertex nf ns := ⟨v%(nf+15+ns),Nat.mod_lt _ (by omega)⟩

def pinAt (nf ns : Nat) (i : Fin 15) : Vertex nf ns := ⟨nf+i.val,by have := i.isLt; omega⟩

def cycleAt (nf ns first : ℕ) : List (Vertex nf ns × Vertex nf ns) :=
  (List.range 15).map fun i => (nodeAt nf ns (first+i),nodeAt nf ns (first+(i+1)%15))

def faceEdgesAt (nf ns : Nat) (f : Face) : List (Vertex nf ns × Vertex nf ns) :=
  let site := fun v => nodeAt nf ns (nf+15+v)
  [(site f.a,site f.b),(site f.b,site f.c),(site f.c,site f.a)]

structure TurnPrice where
  pin : Fin 15
  span : Fin 7
  weight : ℕ

def turnTerms (nf ns : Nat) (a : TurnPrice) : Terms (nf+15+ns) :=
  let i := pinAt nf ns a.pin
  let j := pinAt nf ns (destination a.pin a.span)
  let x := ArcBudget.C a.span
  let y := ArcBudget.S a.span
  [(x^2+y^2-x,.norm i),(1-x,.norm j),(x,.rod i j),(-2*y,.cross i j)]

def turnForm (nf ns : Nat) : List TurnPrice → Terms (nf+15+ns)
  | [] => []
  | a::as => DiskCovering.N26.Lower.Exact.Kernels.Schur.scale a.weight (turnTerms nf ns a) ++ turnForm nf ns as

def turnCost : List TurnPrice → ℚ
  | [] => 0
  | a::as => a.weight*ArcBudget.F a.span + turnCost as

structure ChartPrice (nf ns : Nat) where
  faces : Faces
  base : Prices (nf+15+ns)
  turns : List TurnPrice

abbrev RingPrice := ChartPrice 24 24

def ChartPrice.fan {nf ns : Nat} (p : ChartPrice nf ns) : FanPacket (nf+15+ns) :=
  ⟨⟨cycleAt nf ns nf,cycleAt nf ns (nf+15),p.faces.flatMap (faceEdgesAt nf ns),35-nf,35⟩,p.base⟩

def coefficient : ℚ := 13/25
def lower : ℚ := 33876975382548/10^13
def den : ℚ := 10^8

def ChartPrice.verified {nf ns : Nat} (p : ChartPrice nf ns) : Bool :=
  (decide (p.faces.length=nf) && agrees p.faces p.fan) &&
  (decide (p.fan.source.cost p.base + turnCost p.turns < den*lower) &&
    Energy.Schur.Exact.HermitianSchur.check
      ((p.fan.source.form p.base ++ turnForm nf ns p.turns) ++
        DiskCovering.N26.Lower.Exact.Kernels.Schur.scale (-den) (p.fan.source.target coefficient)))

def ChartPrice.verifiedFast {nf ns : Nat} (p : ChartPrice nf ns) : Bool :=
  (decide (p.faces.length=nf) && agrees p.faces p.fan) &&
  (decide (p.fan.source.cost p.base + turnCost p.turns < den*lower) &&
    DiskCovering.N26.Lower.Exact.Kernels.Schur.nativeCheck
      ((p.fan.source.form p.base ++ turnForm nf ns p.turns) ++
        DiskCovering.N26.Lower.Exact.Kernels.Schur.scale (-den) (p.fan.source.target coefficient)))

@[csimp] theorem ChartPrice.verified_eq_fast : @ChartPrice.verified = @ChartPrice.verifiedFast := by
  funext nf ns p
  simp only [ChartPrice.verified, ChartPrice.verifiedFast, DiskCovering.N26.Lower.Exact.Kernels.Schur.nativeCheck_eq]

noncomputable section

private theorem turn_value (nf ns : Nat) (z : Vertex nf ns → Point) (a : TurnPrice) :
    eval z (turnTerms nf ns a) =
      rotatedSq a.span (z (pinAt nf ns a.pin)) (z (pinAt nf ns (destination a.pin a.span))) := by
  simp only [turnTerms,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval]
  push_cast
  dsimp [rotatedSq,sqNorm,sqDist,vsub,cross]
  ring

private theorem turns_upper (nf ns : Nat) (z : Vertex nf ns → Point) (as : List TurnPrice)
    (ok : ∀ i t,rotatedSq t (z (pinAt nf ns i)) (z (pinAt nf ns (destination i t))) ≤ (ArcBudget.F t : ℝ)) :
    eval z (turnForm nf ns as) ≤ (turnCost as : ℝ) := by
  induction as with
  | nil => simp [turnForm,turnCost,eval]
  | cons a as ih =>
    simp only [turnForm,turnCost,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_scale,turn_value,
      Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
    exact add_le_add (mul_le_mul_of_nonneg_left (ok a.pin a.span) (Nat.cast_nonneg _)) ih

private theorem charges_upper {n : Nat} (s : Source n) (z : Fin n → Point) (ps : Prices n)
    (ok : ∀ e ∈ ps, eval z (s.row e.2).terms ≤ ((s.row e.2).upper:ℝ)) :
    eval z (s.form ps) ≤ (s.cost ps:ℝ) := by
  induction ps with
  | nil => simp [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.form,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.cost,eval]
  | cons x xs ih =>
    obtain ⟨w,c⟩ := x
    rw [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.form,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.cost,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_scale,
      Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
    exact add_le_add (mul_le_mul_of_nonneg_left (ok (w,c) (.head _)) (Nat.cast_nonneg _))
      (ih (fun e he => ok e (.tail _ he)))

private theorem pin_address (nf ns : Nat) (faces : Faces) (size : faces.length=nf) (i : Fin 15) :
    DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.address faces (pinAt nf ns i) = .pin i.val := by
  have h₁ : ¬nf+i.val<nf := by omega
  have h₂ : nf+i.val<nf+15 := by omega
  simp [DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.address,pinAt,size,h₁,h₂]

/-- A checked annular price concerns every placement of its physical oriented
    face chart, without any argument specifying the central triangulation. -/
theorem excludes_chart {nf ns : Nat} {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (p : ChartPrice nf ns)
    (pass : p.verified=true) (T : DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.Chart D p.faces)
    (hm : D.m=26) (hb : D.B=15) (cap : R≤workingUpper) : False := by
  obtain ⟨geo,arith⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨sz,matchFaces⟩ := Bool.and_eq_true_iff.mp geo
  have size : p.faces.length=nf := of_decide_eq_true sz
  obtain ⟨fee,schur⟩ := Bool.and_eq_true_iff.mp arith
  obtain ⟨E,rev,nodes⟩ := T.realization.embedding_with_nodes p.fan matchFaces hb
  let z := E.areaMap.z
  have pin (i : Fin 15) : z (pinAt nf ns i)=chartPin T i := by
    change planePoint E.reverse ((E.node (pinAt nf ns i)).point D)=_
    rw [rev,nodes,Function.comp_apply,pin_address nf ns p.faces size]
    change planePoint T.reverse (D.boundary.switch (T.pin ⟨i.val%15,by omega⟩))=_
    simp [chartPin,Nat.mod_eq_of_lt i.isLt]
  have turnBound := turns_upper nf ns z p.turns (by
    intro i t
    rw [pin,pin]
    exact chart_pin_budget T cap i t)
  have baseBound := charges_upper p.fan.source z p.base
    (fun e he => E.areaMap.row_valid hm cap e.2 (E.charged e he))
  have pinLower : (lower:ℝ) ≤ area z p.fan.source.pins +
      (coefficient:ℝ)*chordSum z p.fan.source.pins := by
    dsimp only [z]
    rw [E.pin_sum_pair.1,E.pin_sum_pair.2]
    have bound := DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.priced_lower (D:=D) cap hb (13/25) (by norm_num)
    convert bound using 1 <;> norm_num [coefficient,lower]
  have cost : p.fan.source.cost p.base+turnCost p.turns<den*lower :=
    of_decide_eq_true fee
  have costR := (Rat.cast_lt (K:=ℝ)).2 cost
  push_cast at costR
  have pos := Energy.Schur.Exact.HermitianSchur.check_sound _ schur z
  rw [DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_scale,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.Source.target,
    DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_scale,cycle_sound,chord_sound,Rat.cast_neg] at pos
  have scaled := mul_le_mul_of_nonneg_left pinLower (show (0:ℝ) ≤ (den:ℝ) by norm_num [den])
  nlinarith only [scaled,turnBound,baseBound,pos,costR]

/-- The chart is reconstructed from the fan of the supplied competitor. The
    same call handles a shift in the owner origin, a shell shift and reflection. -/
theorem excludes_actual {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : Classification.ActualCentral.Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=15) (hR : R≤workingUpper)
    (nine : A.rim.size=9)
    (full : DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock A.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center)
    (b : Fin A.rim.size) (p : RingPrice) (pass : p.verified=true)
    : ∀ place, Minimality.PhysicalChart.fits A.rim.size place
        (Minimality.FanAddress.outside (Minimality.FanDomain.fans D A hb full b)) p.faces = true → False := by
  intro place fit
  exact excludes_chart p pass (Minimality.FanTransport.chart D A hb b full hR (by omega) place p.faces fit) hm hb hR

end
end DiskCovering.N26.Lower.B15.RimLast.Residual.B15RimLast
