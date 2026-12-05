module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block077

open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

def data : List LinearCertificate.Row := [
  ⟨#[(31,(145959/200000)), (32,-1)], (30039/100000)⟩,
  ⟨#[(33,(222861/500000)), (34,-1)], (6519/100000)⟩,
  ⟨#[(33,(132629/250000)), (34,-1)], (64623/500000)⟩,
  ⟨#[(35,(222861/500000)), (36,-1)], (6519/100000)⟩,
  ⟨#[(35,(132629/250000)), (36,-1)], (64623/500000)⟩,
  ⟨#[(37,(222861/500000)), (38,-1)], (6519/100000)⟩,
  ⟨#[(37,(132629/250000)), (38,-1)], (64623/500000)⟩,
  ⟨#[(39,(222861/500000)), (40,-1)], (6519/100000)⟩,
  ⟨#[(39,(132629/250000)), (40,-1)], (64623/500000)⟩,
  ⟨#[(26,1), (28,1), (32,1), (34,1), (36,1), (38,1), (40,1)], 2⟩,
  ⟨#[(2,1), (3,1), (16,(1/2)), (29,(-9/50))], (10029/250000)⟩,
  ⟨#[(2,1), (3,1), (16,(3/4)), (29,(-7/50))], (72139/1000000)⟩,
  ⟨#[(2,1), (3,1), (16,(11/5)), (29,(-1/10))], (197879/1000000)⟩,
  ⟨#[(4,1), (5,1), (17,(1/4)), (31,(-3/50))], (105431/1000000)⟩,
  ⟨#[(4,1), (5,1), (17,(1/2)), (31,(-3/50))], (56863/500000)⟩,
  ⟨#[(4,1), (5,1), (17,(1/2)), (31,(-1/10))], (84169/1000000)⟩,
  ⟨#[(4,1), (5,1), (17,(3/4)), (31,(-7/50))], (72139/1000000)⟩,
  ⟨#[(6,1), (7,1), (18,(1/4)), (33,(-3/100))], (129893/1000000)⟩,
  ⟨#[(6,1), (7,1), (18,(1/4)), (33,(-3/50))], (105431/1000000)⟩,
  ⟨#[(6,1), (7,1), (18,(1/2)), (33,(-3/50))], (56863/500000)⟩,
  ⟨#[(6,1), (7,1), (18,(1/2)), (33,(-1/10))], (84169/1000000)⟩,
  ⟨#[(6,1), (7,1), (18,(3/4)), (33,(-3/50))], (63141/500000)⟩,
  ⟨#[(6,1), (7,1), (18,(3/4)), (33,(-1/10))], (3017/31250)⟩,
  ⟨#[(6,1), (7,1), (18,(3/4)), (33,(-7/50))], (72139/1000000)⟩,
  ⟨#[(6,1), (7,1), (18,1), (33,(-1/10))], (111709/1000000)⟩,
  ⟨#[(8,1), (9,1), (19,(1/4)), (35,(-3/100))], (129893/1000000)⟩,
  ⟨#[(8,1), (9,1), (19,(1/4)), (35,(-3/50))], (105431/1000000)⟩,
  ⟨#[(8,1), (9,1), (19,(1/2)), (35,(-3/50))], (56863/500000)⟩,
  ⟨#[(8,1), (9,1), (19,(1/2)), (35,(-1/10))], (84169/1000000)⟩,
  ⟨#[(8,1), (9,1), (19,(3/4)), (35,(-3/50))], (63141/500000)⟩,
  ⟨#[(8,1), (9,1), (19,(3/4)), (35,(-1/10))], (3017/31250)⟩,
  ⟨#[(8,1), (9,1), (19,(3/4)), (35,(-7/50))], (72139/1000000)⟩,
  ⟨#[(8,1), (9,1), (19,1), (35,(-1/10))], (111709/1000000)⟩,
  ⟨#[(10,1), (11,1), (20,(1/4)), (37,(-3/100))], (129893/1000000)⟩,
  ⟨#[(10,1), (11,1), (20,(1/4)), (37,(-3/50))], (105431/1000000)⟩,
  ⟨#[(10,1), (11,1), (20,(1/2)), (37,(-3/50))], (56863/500000)⟩,
  ⟨#[(10,1), (11,1), (20,(1/2)), (37,(-1/10))], (84169/1000000)⟩,
  ⟨#[(10,1), (11,1), (20,(3/4)), (37,(-3/50))], (63141/500000)⟩,
  ⟨#[(10,1), (11,1), (20,(3/4)), (37,(-1/10))], (3017/31250)⟩,
  ⟨#[(10,1), (11,1), (20,(3/4)), (37,(-7/50))], (72139/1000000)⟩,
  ⟨#[(10,1), (11,1), (20,1), (37,(-1/10))], (111709/1000000)⟩,
  ⟨#[(12,1), (13,1), (21,(1/4)), (39,(-3/50))], (105431/1000000)⟩,
  ⟨#[(12,1), (13,1), (21,(1/2)), (39,(-3/50))], (56863/500000)⟩,
  ⟨#[(12,1), (13,1), (21,(1/2)), (39,(-1/10))], (84169/1000000)⟩,
  ⟨#[(12,1), (13,1), (21,(3/4)), (39,(-3/50))], (63141/500000)⟩,
  ⟨#[(12,1), (13,1), (21,(3/4)), (39,(-1/10))], (3017/31250)⟩,
  ⟨#[(12,1), (13,1), (21,(3/4)), (39,(-7/50))], (72139/1000000)⟩,
  ⟨#[(12,1), (13,1), (21,1), (39,(-1/10))], (111709/1000000)⟩]

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 264))) (data) = true := by
  decide +kernel

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (_prior : Ready H Frame.Block007.before) :
    Replay.pays (coordinates H Frame.Block007.cols) data := by
  classical
  have key : P.row=20 := H.core
  have mark : P.repeats={0} := H.marked
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  have domain : P.Profile [0] (some 0) := by
    refine ⟨?_,mark⟩
    intro i hi
    change Roles.ear P.row i
    rw [key]
    fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [Roles.ear, Roles.faces]; decide +kernel)
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have tr01 := Faces.triangle P (a:=0) (b:=1) (c:=2) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr02 := Faces.triangle P (a:=0) (b:=2) (c:=1) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr07 := Faces.triangle P (a:=0) (b:=7) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr12 := Faces.triangle P (a:=1) (b:=2) (c:=0) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr23 := Faces.triangle P (a:=2) (b:=3) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr34 := Faces.triangle P (a:=3) (b:=4) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr45 := Faces.triangle P (a:=4) (b:=5) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr56 := Faces.triangle P (a:=5) (b:=6) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr67 := Faces.triangle P (a:=6) (b:=7) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have rim := (Faces.row20 P key).1.rim
  simp only [Fin.sum_univ_seven] at rim
  rw [show Faces.hub20 (finRotate 7 0) = (2 : Fin 10) by decide, show Faces.hub20 (finRotate 7 1) = (3 : Fin 10) by decide, show Faces.hub20 (finRotate 7 2) = (4 : Fin 10) by decide, show Faces.hub20 (finRotate 7 3) = (5 : Fin 10) by decide, show Faces.hub20 (finRotate 7 4) = (6 : Fin 10) by decide, show Faces.hub20 (finRotate 7 5) = (7 : Fin 10) by decide, show Faces.hub20 (finRotate 7 6) = (0 : Fin 10) by decide, show Faces.hub20 0 = (0 : Fin 10) by decide, show Faces.hub20 1 = (2 : Fin 10) by decide, show Faces.hub20 2 = (3 : Fin 10) by decide, show Faces.hub20 3 = (4 : Fin 10) by decide, show Faces.hub20 4 = (5 : Fin 10) by decide, show Faces.hub20 5 = (6 : Fin 10) by decide, show Faces.hub20 6 = (7 : Fin 10) by decide] at rim
  rw [Faces.angle_swap P 7 0] at rim
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
  · rw [Advance.paid_iff]
    change ((((145959/200000) : ℚ) : ℝ)*Faces.chord P 2 3+((-1 : ℚ) : ℝ)*Faces.angle P 2 3)≤(((30039/100000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 4 tr23.2
    change (((145959/200000) : ℚ) : ℝ)*Faces.chord P 2 3-((1 : ℚ) : ℝ)*Faces.angle P 2 3≤(((30039/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*Faces.chord P 3 4+((-1 : ℚ) : ℝ)*Faces.angle P 3 4)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 2 tr34.2
    change (((222861/500000) : ℚ) : ℝ)*Faces.chord P 3 4-((1 : ℚ) : ℝ)*Faces.angle P 3 4≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*Faces.chord P 3 4+((-1 : ℚ) : ℝ)*Faces.angle P 3 4)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 3 tr34.2
    change (((132629/250000) : ℚ) : ℝ)*Faces.chord P 3 4-((1 : ℚ) : ℝ)*Faces.angle P 3 4≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*Faces.chord P 4 5+((-1 : ℚ) : ℝ)*Faces.angle P 4 5)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 2 tr45.2
    change (((222861/500000) : ℚ) : ℝ)*Faces.chord P 4 5-((1 : ℚ) : ℝ)*Faces.angle P 4 5≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*Faces.chord P 4 5+((-1 : ℚ) : ℝ)*Faces.angle P 4 5)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 3 tr45.2
    change (((132629/250000) : ℚ) : ℝ)*Faces.chord P 4 5-((1 : ℚ) : ℝ)*Faces.angle P 4 5≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*Faces.chord P 5 6+((-1 : ℚ) : ℝ)*Faces.angle P 5 6)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 2 tr56.2
    change (((222861/500000) : ℚ) : ℝ)*Faces.chord P 5 6-((1 : ℚ) : ℝ)*Faces.angle P 5 6≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*Faces.chord P 5 6+((-1 : ℚ) : ℝ)*Faces.angle P 5 6)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 3 tr56.2
    change (((132629/250000) : ℚ) : ℝ)*Faces.chord P 5 6-((1 : ℚ) : ℝ)*Faces.angle P 5 6≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*Faces.chord P 6 7+((-1 : ℚ) : ℝ)*Faces.angle P 6 7)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 2 tr67.2
    change (((222861/500000) : ℚ) : ℝ)*Faces.chord P 6 7-((1 : ℚ) : ℝ)*Faces.angle P 6 7≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*Faces.chord P 6 7+((-1 : ℚ) : ℝ)*Faces.angle P 6 7)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 3 tr67.2
    change (((132629/250000) : ℚ) : ℝ)*Faces.chord P 6 7-((1 : ℚ) : ℝ)*Faces.angle P 6 7≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*Faces.angle P 0 2+(((1 : ℚ) : ℝ)*Faces.angle P 0 7+(((1 : ℚ) : ℝ)*Faces.angle P 2 3+(((1 : ℚ) : ℝ)*Faces.angle P 3 4+(((1 : ℚ) : ℝ)*Faces.angle P 4 5+(((1 : ℚ) : ℝ)*Faces.angle P 5 6+((1 : ℚ) : ℝ)*Faces.angle P 6 7))))))≤((2 : ℚ) : ℝ)
    push_cast
    linarith only [rim]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((1/2) : ℚ) : ℝ)*P.arc 1+(((-9/50) : ℚ) : ℝ)*Faces.chord P 1 2)))≤(((10029/250000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 12 1
    rw [Faces.rim_eq] at h
    change P.X 1+P.Y 1+(((1/2) : ℚ) : ℝ)*P.arc 1-(((9/50) : ℚ) : ℝ)*Faces.chord P 1 2≤(((10029/250000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((3/4) : ℚ) : ℝ)*P.arc 1+(((-7/50) : ℚ) : ℝ)*Faces.chord P 1 2)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 16 1
    rw [Faces.rim_eq] at h
    change P.X 1+P.Y 1+(((3/4) : ℚ) : ℝ)*P.arc 1-(((7/50) : ℚ) : ℝ)*Faces.chord P 1 2≤(((72139/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((11/5) : ℚ) : ℝ)*P.arc 1+(((-1/10) : ℚ) : ℝ)*Faces.chord P 1 2)))≤(((197879/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 25 1
    rw [Faces.rim_eq] at h
    change P.X 1+P.Y 1+(((11/5) : ℚ) : ℝ)*P.arc 1-(((1/10) : ℚ) : ℝ)*Faces.chord P 1 2≤(((197879/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+((((1/4) : ℚ) : ℝ)*P.arc 2+(((-3/50) : ℚ) : ℝ)*Faces.chord P 2 3)))≤(((105431/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 4 2
    rw [Faces.rim_eq] at h
    change P.X 2+P.Y 2+(((1/4) : ℚ) : ℝ)*P.arc 2-(((3/50) : ℚ) : ℝ)*Faces.chord P 2 3≤(((105431/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.arc 2+(((-3/50) : ℚ) : ℝ)*Faces.chord P 2 3)))≤(((56863/500000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 9 2
    rw [Faces.rim_eq] at h
    change P.X 2+P.Y 2+(((1/2) : ℚ) : ℝ)*P.arc 2-(((3/50) : ℚ) : ℝ)*Faces.chord P 2 3≤(((56863/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.arc 2+(((-1/10) : ℚ) : ℝ)*Faces.chord P 2 3)))≤(((84169/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 10 2
    rw [Faces.rim_eq] at h
    change P.X 2+P.Y 2+(((1/2) : ℚ) : ℝ)*P.arc 2-(((1/10) : ℚ) : ℝ)*Faces.chord P 2 3≤(((84169/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+((((3/4) : ℚ) : ℝ)*P.arc 2+(((-7/50) : ℚ) : ℝ)*Faces.chord P 2 3)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 16 2
    rw [Faces.rim_eq] at h
    change P.X 2+P.Y 2+(((3/4) : ℚ) : ℝ)*P.arc 2-(((7/50) : ℚ) : ℝ)*Faces.chord P 2 3≤(((72139/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((1/4) : ℚ) : ℝ)*P.arc 3+(((-3/100) : ℚ) : ℝ)*Faces.chord P 3 4)))≤(((129893/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 3 3
    rw [Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((1/4) : ℚ) : ℝ)*P.arc 3-(((3/100) : ℚ) : ℝ)*Faces.chord P 3 4≤(((129893/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((1/4) : ℚ) : ℝ)*P.arc 3+(((-3/50) : ℚ) : ℝ)*Faces.chord P 3 4)))≤(((105431/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 4 3
    rw [Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((1/4) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*Faces.chord P 3 4≤(((105431/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((1/2) : ℚ) : ℝ)*P.arc 3+(((-3/50) : ℚ) : ℝ)*Faces.chord P 3 4)))≤(((56863/500000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 9 3
    rw [Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((1/2) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*Faces.chord P 3 4≤(((56863/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((1/2) : ℚ) : ℝ)*P.arc 3+(((-1/10) : ℚ) : ℝ)*Faces.chord P 3 4)))≤(((84169/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 10 3
    rw [Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((1/2) : ℚ) : ℝ)*P.arc 3-(((1/10) : ℚ) : ℝ)*Faces.chord P 3 4≤(((84169/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((3/4) : ℚ) : ℝ)*P.arc 3+(((-3/50) : ℚ) : ℝ)*Faces.chord P 3 4)))≤(((63141/500000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 14 3
    rw [Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((3/4) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*Faces.chord P 3 4≤(((63141/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((3/4) : ℚ) : ℝ)*P.arc 3+(((-1/10) : ℚ) : ℝ)*Faces.chord P 3 4)))≤(((3017/31250) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 15 3
    rw [Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((3/4) : ℚ) : ℝ)*P.arc 3-(((1/10) : ℚ) : ℝ)*Faces.chord P 3 4≤(((3017/31250) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((3/4) : ℚ) : ℝ)*P.arc 3+(((-7/50) : ℚ) : ℝ)*Faces.chord P 3 4)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 16 3
    rw [Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((3/4) : ℚ) : ℝ)*P.arc 3-(((7/50) : ℚ) : ℝ)*Faces.chord P 3 4≤(((72139/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.arc 3+(((-1/10) : ℚ) : ℝ)*Faces.chord P 3 4)))≤(((111709/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 19 3
    rw [Faces.rim_eq] at h
    change P.X 3+P.Y 3+((1 : ℚ) : ℝ)*P.arc 3-(((1/10) : ℚ) : ℝ)*Faces.chord P 3 4≤(((111709/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((1/4) : ℚ) : ℝ)*P.arc 4+(((-3/100) : ℚ) : ℝ)*Faces.chord P 4 5)))≤(((129893/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 3 4
    rw [Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((1/4) : ℚ) : ℝ)*P.arc 4-(((3/100) : ℚ) : ℝ)*Faces.chord P 4 5≤(((129893/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((1/4) : ℚ) : ℝ)*P.arc 4+(((-3/50) : ℚ) : ℝ)*Faces.chord P 4 5)))≤(((105431/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 4 4
    rw [Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((1/4) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*Faces.chord P 4 5≤(((105431/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((1/2) : ℚ) : ℝ)*P.arc 4+(((-3/50) : ℚ) : ℝ)*Faces.chord P 4 5)))≤(((56863/500000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 9 4
    rw [Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((1/2) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*Faces.chord P 4 5≤(((56863/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((1/2) : ℚ) : ℝ)*P.arc 4+(((-1/10) : ℚ) : ℝ)*Faces.chord P 4 5)))≤(((84169/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 10 4
    rw [Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((1/2) : ℚ) : ℝ)*P.arc 4-(((1/10) : ℚ) : ℝ)*Faces.chord P 4 5≤(((84169/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((3/4) : ℚ) : ℝ)*P.arc 4+(((-3/50) : ℚ) : ℝ)*Faces.chord P 4 5)))≤(((63141/500000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 14 4
    rw [Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((3/4) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*Faces.chord P 4 5≤(((63141/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((3/4) : ℚ) : ℝ)*P.arc 4+(((-1/10) : ℚ) : ℝ)*Faces.chord P 4 5)))≤(((3017/31250) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 15 4
    rw [Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((3/4) : ℚ) : ℝ)*P.arc 4-(((1/10) : ℚ) : ℝ)*Faces.chord P 4 5≤(((3017/31250) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((3/4) : ℚ) : ℝ)*P.arc 4+(((-7/50) : ℚ) : ℝ)*Faces.chord P 4 5)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 16 4
    rw [Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((3/4) : ℚ) : ℝ)*P.arc 4-(((7/50) : ℚ) : ℝ)*Faces.chord P 4 5≤(((72139/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.arc 4+(((-1/10) : ℚ) : ℝ)*Faces.chord P 4 5)))≤(((111709/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 19 4
    rw [Faces.rim_eq] at h
    change P.X 4+P.Y 4+((1 : ℚ) : ℝ)*P.arc 4-(((1/10) : ℚ) : ℝ)*Faces.chord P 4 5≤(((111709/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((1/4) : ℚ) : ℝ)*P.arc 5+(((-3/100) : ℚ) : ℝ)*Faces.chord P 5 6)))≤(((129893/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 3 5
    rw [Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((1/4) : ℚ) : ℝ)*P.arc 5-(((3/100) : ℚ) : ℝ)*Faces.chord P 5 6≤(((129893/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((1/4) : ℚ) : ℝ)*P.arc 5+(((-3/50) : ℚ) : ℝ)*Faces.chord P 5 6)))≤(((105431/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 4 5
    rw [Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((1/4) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*Faces.chord P 5 6≤(((105431/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((1/2) : ℚ) : ℝ)*P.arc 5+(((-3/50) : ℚ) : ℝ)*Faces.chord P 5 6)))≤(((56863/500000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 9 5
    rw [Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((1/2) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*Faces.chord P 5 6≤(((56863/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((1/2) : ℚ) : ℝ)*P.arc 5+(((-1/10) : ℚ) : ℝ)*Faces.chord P 5 6)))≤(((84169/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 10 5
    rw [Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((1/2) : ℚ) : ℝ)*P.arc 5-(((1/10) : ℚ) : ℝ)*Faces.chord P 5 6≤(((84169/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((3/4) : ℚ) : ℝ)*P.arc 5+(((-3/50) : ℚ) : ℝ)*Faces.chord P 5 6)))≤(((63141/500000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 14 5
    rw [Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((3/4) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*Faces.chord P 5 6≤(((63141/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((3/4) : ℚ) : ℝ)*P.arc 5+(((-1/10) : ℚ) : ℝ)*Faces.chord P 5 6)))≤(((3017/31250) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 15 5
    rw [Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((3/4) : ℚ) : ℝ)*P.arc 5-(((1/10) : ℚ) : ℝ)*Faces.chord P 5 6≤(((3017/31250) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((3/4) : ℚ) : ℝ)*P.arc 5+(((-7/50) : ℚ) : ℝ)*Faces.chord P 5 6)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 16 5
    rw [Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((3/4) : ℚ) : ℝ)*P.arc 5-(((7/50) : ℚ) : ℝ)*Faces.chord P 5 6≤(((72139/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.arc 5+(((-1/10) : ℚ) : ℝ)*Faces.chord P 5 6)))≤(((111709/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 19 5
    rw [Faces.rim_eq] at h
    change P.X 5+P.Y 5+((1 : ℚ) : ℝ)*P.arc 5-(((1/10) : ℚ) : ℝ)*Faces.chord P 5 6≤(((111709/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((1/4) : ℚ) : ℝ)*P.arc 6+(((-3/50) : ℚ) : ℝ)*Faces.chord P 6 7)))≤(((105431/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 4 6
    rw [Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((1/4) : ℚ) : ℝ)*P.arc 6-(((3/50) : ℚ) : ℝ)*Faces.chord P 6 7≤(((105431/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((1/2) : ℚ) : ℝ)*P.arc 6+(((-3/50) : ℚ) : ℝ)*Faces.chord P 6 7)))≤(((56863/500000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 9 6
    rw [Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((1/2) : ℚ) : ℝ)*P.arc 6-(((3/50) : ℚ) : ℝ)*Faces.chord P 6 7≤(((56863/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((1/2) : ℚ) : ℝ)*P.arc 6+(((-1/10) : ℚ) : ℝ)*Faces.chord P 6 7)))≤(((84169/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 10 6
    rw [Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((1/2) : ℚ) : ℝ)*P.arc 6-(((1/10) : ℚ) : ℝ)*Faces.chord P 6 7≤(((84169/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((3/4) : ℚ) : ℝ)*P.arc 6+(((-3/50) : ℚ) : ℝ)*Faces.chord P 6 7)))≤(((63141/500000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 14 6
    rw [Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((3/4) : ℚ) : ℝ)*P.arc 6-(((3/50) : ℚ) : ℝ)*Faces.chord P 6 7≤(((63141/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((3/4) : ℚ) : ℝ)*P.arc 6+(((-1/10) : ℚ) : ℝ)*Faces.chord P 6 7)))≤(((3017/31250) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 15 6
    rw [Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((3/4) : ℚ) : ℝ)*P.arc 6-(((1/10) : ℚ) : ℝ)*Faces.chord P 6 7≤(((3017/31250) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((3/4) : ℚ) : ℝ)*P.arc 6+(((-7/50) : ℚ) : ℝ)*Faces.chord P 6 7)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 16 6
    rw [Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((3/4) : ℚ) : ℝ)*P.arc 6-(((7/50) : ℚ) : ℝ)*Faces.chord P 6 7≤(((72139/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.arc 6+(((-1/10) : ℚ) : ℝ)*Faces.chord P 6 7)))≤(((111709/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 19 6
    rw [Faces.rim_eq] at h
    change P.X 6+P.Y 6+((1 : ℚ) : ℝ)*P.arc 6-(((1/10) : ℚ) : ℝ)*Faces.chord P 6 7≤(((111709/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block077
