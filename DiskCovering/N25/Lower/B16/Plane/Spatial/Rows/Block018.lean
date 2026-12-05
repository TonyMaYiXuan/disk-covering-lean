module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block018

open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

def data : List LinearCertificate.Row := [
  ⟨#[(16,-1), (17,-1), (18,-1), (19,-1), (20,-1), (21,-1), (22,-1), (23,-1)], (-120331/312500)⟩,
  ⟨#[(1,1), (16,(1/10))], (76823/1000000)⟩,
  ⟨#[(1,1), (16,(21/100))], (80157/1000000)⟩,
  ⟨#[(1,1), (16,(13/40))], (171299/2000000)⟩,
  ⟨#[(1,1), (16,(1/2))], (96421/1000000)⟩,
  ⟨#[(1,1), (16,(3/4))], (7123/62500)⟩,
  ⟨#[(2,1), (17,(1/10))], (76823/1000000)⟩,
  ⟨#[(2,1), (17,(21/100))], (80157/1000000)⟩,
  ⟨#[(2,1), (17,(13/40))], (171299/2000000)⟩,
  ⟨#[(2,1), (17,(1/2))], (96421/1000000)⟩,
  ⟨#[(2,1), (17,(3/4))], (7123/62500)⟩,
  ⟨#[(5,1)], (75789/1000000)⟩,
  ⟨#[(5,1), (18,(1/10))], (76823/1000000)⟩,
  ⟨#[(5,1), (18,(21/100))], (80157/1000000)⟩,
  ⟨#[(9,1), (20,(1/10))], (76823/1000000)⟩,
  ⟨#[(10,1), (21,(1/10))], (76823/1000000)⟩,
  ⟨#[(14,1)], (75789/1000000)⟩,
  ⟨#[(14,1), (23,(1/10))], (76823/1000000)⟩,
  ⟨#[(14,1), (23,(21/100))], (80157/1000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,1), (15,1), (18,(3/4)), (23,(3/4))], (49609/125000)⟩,
  ⟨#[(26,(145959/200000)), (27,-1)], (30039/100000)⟩,
  ⟨#[(26,(125257/125000)), (27,-1)], (553271/1000000)⟩,
  ⟨#[(28,(132629/250000)), (29,-1)], (64623/500000)⟩,
  ⟨#[(32,(132629/250000)), (33,-1)], (64623/500000)⟩,
  ⟨#[(34,(222861/500000)), (35,-1)], (6519/100000)⟩,
  ⟨#[(34,(132629/250000)), (35,-1)], (64623/500000)⟩,
  ⟨#[(36,(222861/500000)), (37,-1)], (6519/100000)⟩,
  ⟨#[(36,(132629/250000)), (37,-1)], (64623/500000)⟩,
  ⟨#[(38,(222861/500000)), (39,-1)], (6519/100000)⟩,
  ⟨#[(38,(132629/250000)), (39,-1)], (64623/500000)⟩,
  ⟨#[(40,(222861/500000)), (41,-1)], (6519/100000)⟩,
  ⟨#[(40,(132629/250000)), (41,-1)], (64623/500000)⟩,
  ⟨#[(27,1), (29,1), (33,1), (35,1), (37,1), (39,1), (41,1)], 2⟩,
  ⟨#[(0,1), (1,1), (16,(1/2)), (24,(-9/50))], (10029/250000)⟩,
  ⟨#[(2,1), (3,1), (17,(1/2)), (30,(-9/50))], (10029/250000)⟩,
  ⟨#[(4,1), (5,1), (18,(1/2)), (32,(-7/50))], (1483/25000)⟩,
  ⟨#[(6,1), (7,1), (19,(1/4)), (34,(-3/50))], (105431/1000000)⟩,
  ⟨#[(6,1), (7,1), (19,(1/2)), (34,(-3/50))], (56863/500000)⟩,
  ⟨#[(6,1), (7,1), (19,(1/2)), (34,(-1/10))], (84169/1000000)⟩,
  ⟨#[(6,1), (7,1), (19,(3/4)), (34,(-3/50))], (63141/500000)⟩,
  ⟨#[(6,1), (7,1), (19,(3/4)), (34,(-1/10))], (3017/31250)⟩,
  ⟨#[(6,1), (7,1), (19,(3/4)), (34,(-7/50))], (72139/1000000)⟩,
  ⟨#[(6,1), (7,1), (19,1), (34,(-1/10))], (111709/1000000)⟩,
  ⟨#[(8,1), (9,1), (20,(1/4)), (36,(-3/50))], (105431/1000000)⟩,
  ⟨#[(8,1), (9,1), (20,(1/2)), (36,(-3/50))], (56863/500000)⟩,
  ⟨#[(8,1), (9,1), (20,(1/2)), (36,(-1/10))], (84169/1000000)⟩,
  ⟨#[(8,1), (9,1), (20,(3/4)), (36,(-3/50))], (63141/500000)⟩,
  ⟨#[(8,1), (9,1), (20,(3/4)), (36,(-1/10))], (3017/31250)⟩]

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 274))) (data) = true := by
  decide +kernel

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (_prior : Ready H Frame.Block002.before) :
    Replay.pays (coordinates H Frame.Block002.cols) data := by
  classical
  have key : P.row=20 := H.core
  have mark : P.repeats=∅ := H.marked
  have domain : P.Profile [0] none := by
    refine ⟨?_,mark⟩
    intro i hi
    change Roles.ear P.row i
    rw [key]
    fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [Roles.ear, Roles.faces]; decide +kernel)
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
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
    change (((-1 : ℚ) : ℝ)*P.arc 0+(((-1 : ℚ) : ℝ)*P.arc 1+(((-1 : ℚ) : ℝ)*P.arc 2+(((-1 : ℚ) : ℝ)*P.arc 3+(((-1 : ℚ) : ℝ)*P.arc 4+(((-1 : ℚ) : ℝ)*P.arc 5+(((-1 : ℚ) : ℝ)*P.arc 6+((-1 : ℚ) : ℝ)*P.arc 7)))))))≤(((-120331/312500) : ℚ) : ℝ)
    push_cast
    have h : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
      have original := P.all_arc_budget domain.2
      simp only [Fin.sum_univ_eight] at original
      linarith only [original]
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((1/10) : ℚ) : ℝ)*P.arc 0)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 0 false
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((21/100) : ℚ) : ℝ)*P.arc 0)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 0 false
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((13/40) : ℚ) : ℝ)*P.arc 0)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 0 false
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((1/2) : ℚ) : ℝ)*P.arc 0)≤(((96421/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+((1 : ℚ) : ℝ)/2*P.arc 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 4 rfl 0 false
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((3/4) : ℚ) : ℝ)*P.arc 0)≤(((7123/62500) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((3/2) : ℚ) : ℝ)/2*P.arc 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
      exact P.half_price 5 rfl 0 false
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((1/10) : ℚ) : ℝ)*P.arc 1)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+(((1/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((21/100) : ℚ) : ℝ)*P.arc 1)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((13/40) : ℚ) : ℝ)*P.arc 1)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((1/2) : ℚ) : ℝ)*P.arc 1)≤(((96421/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 4 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((3/4) : ℚ) : ℝ)*P.arc 1)≤(((7123/62500) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
      exact P.half_price 5 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((1 : ℚ) : ℝ)*P.Y 2≤(((75789/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 2+((0 : ℚ) : ℝ)/2*P.arc 2 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 0 rfl 2 false
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 2+(((1/10) : ℚ) : ℝ)*P.arc 2)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 2 false
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 2+(((21/100) : ℚ) : ℝ)*P.arc 2)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 2 false
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 4+(((1/10) : ℚ) : ℝ)*P.arc 4)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 4+(((1/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 4 false
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1/10) : ℚ) : ℝ)*P.arc 5)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 5 true
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((1 : ℚ) : ℝ)*P.X 7≤(((75789/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 7+((0 : ℚ) : ℝ)/2*P.arc 7 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 0 rfl 7 true
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 7+(((1/10) : ℚ) : ℝ)*P.arc 7)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 7 true
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 7+(((21/100) : ℚ) : ℝ)*P.arc 7)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 7 true
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 7+((((3/4) : ℚ) : ℝ)*P.arc 2+(((3/4) : ℚ) : ℝ)*P.arc 7)))))))≤(((49609/125000) : ℚ) : ℝ)
    push_cast
    have h : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
      exact P.short_price 21 0 ear0 true false true rfl
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((145959/200000) : ℚ) : ℝ)*Faces.chord P 0 2+((-1 : ℚ) : ℝ)*Faces.angle P 0 2)≤(((30039/100000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 4 tr02.2
    change (((145959/200000) : ℚ) : ℝ)*Faces.chord P 0 2-((1 : ℚ) : ℝ)*Faces.angle P 0 2≤(((30039/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((125257/125000) : ℚ) : ℝ)*Faces.chord P 0 2+((-1 : ℚ) : ℝ)*Faces.angle P 0 2)≤(((553271/1000000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 5 tr02.2
    change (((125257/125000) : ℚ) : ℝ)*Faces.chord P 0 2-((1 : ℚ) : ℝ)*Faces.angle P 0 2≤(((553271/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*Faces.chord P 0 7+((-1 : ℚ) : ℝ)*Faces.angle P 0 7)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 3 tr07.2
    change (((132629/250000) : ℚ) : ℝ)*Faces.chord P 0 7-((1 : ℚ) : ℝ)*Faces.angle P 0 7≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*Faces.chord P 2 3+((-1 : ℚ) : ℝ)*Faces.angle P 2 3)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 3 tr23.2
    change (((132629/250000) : ℚ) : ℝ)*Faces.chord P 2 3-((1 : ℚ) : ℝ)*Faces.angle P 2 3≤(((64623/500000) : ℚ) : ℝ) at h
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
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+((((1/2) : ℚ) : ℝ)*P.arc 0+(((-9/50) : ℚ) : ℝ)*Faces.chord P 0 1)))≤(((10029/250000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 12 0
    rw [Faces.rim_eq] at h
    change P.X 0+P.Y 0+(((1/2) : ℚ) : ℝ)*P.arc 0-(((9/50) : ℚ) : ℝ)*Faces.chord P 0 1≤(((10029/250000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((1/2) : ℚ) : ℝ)*P.arc 1+(((-9/50) : ℚ) : ℝ)*Faces.chord P 1 2)))≤(((10029/250000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 12 1
    rw [Faces.rim_eq] at h
    change P.X 1+P.Y 1+(((1/2) : ℚ) : ℝ)*P.arc 1-(((9/50) : ℚ) : ℝ)*Faces.chord P 1 2≤(((10029/250000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.arc 2+(((-7/50) : ℚ) : ℝ)*Faces.chord P 2 3)))≤(((1483/25000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 11 2
    rw [Faces.rim_eq] at h
    change P.X 2+P.Y 2+(((1/2) : ℚ) : ℝ)*P.arc 2-(((7/50) : ℚ) : ℝ)*Faces.chord P 2 3≤(((1483/25000) : ℚ) : ℝ) at h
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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block018
