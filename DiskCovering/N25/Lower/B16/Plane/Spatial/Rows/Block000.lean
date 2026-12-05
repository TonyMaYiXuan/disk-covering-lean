module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block000

open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

def data : List LinearCertificate.Row := [
  ⟨#[(16,-1), (17,-1), (18,-1), (19,-1), (20,-1), (21,-1), (22,-1)], (-770479/2500000)⟩,
  ⟨#[(1,1), (22,(1/10))], (76823/1000000)⟩,
  ⟨#[(1,1), (22,(21/100))], (80157/1000000)⟩,
  ⟨#[(1,1), (22,(13/40))], (171299/2000000)⟩,
  ⟨#[(2,1), (16,(1/10))], (76823/1000000)⟩,
  ⟨#[(2,1), (16,(21/100))], (80157/1000000)⟩,
  ⟨#[(2,1), (16,(13/40))], (171299/2000000)⟩,
  ⟨#[(2,1), (16,(1/2))], (96421/1000000)⟩,
  ⟨#[(5,1), (17,(1/10))], (76823/1000000)⟩,
  ⟨#[(5,1), (17,(21/100))], (80157/1000000)⟩,
  ⟨#[(6,1), (18,(13/40))], (171299/2000000)⟩,
  ⟨#[(7,1), (18,(13/40))], (171299/2000000)⟩,
  ⟨#[(8,1), (19,(13/40))], (171299/2000000)⟩,
  ⟨#[(9,1), (19,(13/40))], (171299/2000000)⟩,
  ⟨#[(10,1), (20,(1/10))], (76823/1000000)⟩,
  ⟨#[(10,1), (20,(21/100))], (80157/1000000)⟩,
  ⟨#[(13,1), (21,(1/10))], (76823/1000000)⟩,
  ⟨#[(13,1), (21,(21/100))], (80157/1000000)⟩,
  ⟨#[(13,1), (21,(13/40))], (171299/2000000)⟩,
  ⟨#[(13,1), (21,(1/2))], (96421/1000000)⟩,
  ⟨#[(14,1), (22,(1/10))], (76823/1000000)⟩,
  ⟨#[(14,1), (22,(21/100))], (80157/1000000)⟩,
  ⟨#[(14,1), (22,(13/40))], (171299/2000000)⟩,
  ⟨#[(0,1), (1,1), (14,1), (15,1), (22,(1/5))], (218313/1000000)⟩,
  ⟨#[(0,1), (1,1), (14,1), (15,1), (22,(21/50))], (112247/500000)⟩,
  ⟨#[(0,1), (1,1), (14,1), (15,1), (22,(13/20))], (23469/100000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,1), (15,1), (17,(1/2)), (22,(1/2))], (381229/1000000)⟩,
  ⟨#[(0,1), (11,1), (12,1), (13,1), (14,1), (15,1), (20,(1/2)), (22,(1/2))], (381229/1000000)⟩,
  ⟨#[(23,(5743/15625)), (24,-1)], (1711/100000)⟩,
  ⟨#[(23,(222861/500000)), (24,-1)], (6519/100000)⟩,
  ⟨#[(29,(5743/15625)), (30,-1)], (1711/100000)⟩,
  ⟨#[(29,(222861/500000)), (30,-1)], (6519/100000)⟩,
  ⟨#[(31,(222861/500000)), (32,-1)], (6519/100000)⟩,
  ⟨#[(33,(222861/500000)), (34,-1)], (6519/100000)⟩,
  ⟨#[(33,(132629/250000)), (34,-1)], (64623/500000)⟩,
  ⟨#[(35,(222861/500000)), (36,-1)], (6519/100000)⟩,
  ⟨#[(35,(132629/250000)), (36,-1)], (64623/500000)⟩,
  ⟨#[(37,(222861/500000)), (38,-1)], (6519/100000)⟩,
  ⟨#[(37,(132629/250000)), (38,-1)], (64623/500000)⟩,
  ⟨#[(39,(222861/500000)), (40,-1)], (6519/100000)⟩,
  ⟨#[(39,(132629/250000)), (40,-1)], (64623/500000)⟩,
  ⟨#[(41,(222861/500000)), (42,-1)], (6519/100000)⟩,
  ⟨#[(24,1), (26,1), (32,1)], 1⟩,
  ⟨#[(28,1), (30,1), (42,1)], 1⟩,
  ⟨#[(26,1), (28,1), (34,1), (36,1), (38,1), (40,1)], 2⟩,
  ⟨#[(0,1), (1,1), (22,(1/2)), (23,(-9/50))], (10029/250000)⟩,
  ⟨#[(2,1), (3,1), (16,(3/4)), (31,(-7/50))], (72139/1000000)⟩,
  ⟨#[(4,1), (5,1), (17,(3/4)), (33,(-7/50))], (72139/1000000)⟩]

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 264))) (data) = true := by
  decide +kernel

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (_prior : Ready H Frame.Block000.before) :
    Replay.pays (coordinates H Frame.Block000.cols) data := by
  classical
  have key : P.row=17 := H.core
  have mark : P.repeats={0} := H.marked
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  have domain : P.Profile [0, 6] (some 0) := by
    refine ⟨?_,mark⟩
    intro i hi
    change Roles.ear P.row i
    rw [key]
    fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [Roles.ear, Roles.faces]; decide +kernel)
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have tr01 := Faces.triangle P (a:=0) (b:=1) (c:=2) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr02 := Faces.triangle P (a:=0) (b:=2) (c:=1) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr06 := Faces.triangle P (a:=0) (b:=6) (c:=7) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr07 := Faces.triangle P (a:=0) (b:=7) (c:=6) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr12 := Faces.triangle P (a:=1) (b:=2) (c:=0) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr23 := Faces.triangle P (a:=2) (b:=3) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr34 := Faces.triangle P (a:=3) (b:=4) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr45 := Faces.triangle P (a:=4) (b:=5) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr56 := Faces.triangle P (a:=5) (b:=6) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr67 := Faces.triangle P (a:=6) (b:=7) (c:=0) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have rim := (Faces.row17 P key mark).1.rim
  simp only [Fin.sum_univ_six] at rim
  rw [show Faces.hub17 (finRotate 6 0) = (2 : Fin 10) by decide, show Faces.hub17 (finRotate 6 1) = (3 : Fin 10) by decide, show Faces.hub17 (finRotate 6 2) = (4 : Fin 10) by decide, show Faces.hub17 (finRotate 6 3) = (5 : Fin 10) by decide, show Faces.hub17 (finRotate 6 4) = (6 : Fin 10) by decide, show Faces.hub17 (finRotate 6 5) = (0 : Fin 10) by decide, show Faces.hub17 0 = (0 : Fin 10) by decide, show Faces.hub17 1 = (2 : Fin 10) by decide, show Faces.hub17 2 = (3 : Fin 10) by decide, show Faces.hub17 3 = (4 : Fin 10) by decide, show Faces.hub17 4 = (5 : Fin 10) by decide, show Faces.hub17 5 = (6 : Fin 10) by decide] at rim
  rw [Faces.angle_swap P 6 0] at rim
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
  · rw [Advance.paid_iff]
    change (((-1 : ℚ) : ℝ)*P.arc 1+(((-1 : ℚ) : ℝ)*P.arc 2+(((-1 : ℚ) : ℝ)*P.arc 3+(((-1 : ℚ) : ℝ)*P.arc 4+(((-1 : ℚ) : ℝ)*P.arc 5+(((-1 : ℚ) : ℝ)*P.arc 6+((-1 : ℚ) : ℝ)*P.arc 7))))))≤(((-770479/2500000) : ℚ) : ℝ)
    push_cast
    have h : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-770479/2500000) := by
      have original := P.double_arc_budget 0 domain.2
      simp only [Fin.sum_univ_eight] at original
      linarith only [original]
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((1/10) : ℚ) : ℝ)*P.arc 7)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 0 false
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((21/100) : ℚ) : ℝ)*P.arc 7)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 0 false
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((13/40) : ℚ) : ℝ)*P.arc 7)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 0 false
    rw [sameArc] at h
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
    change (((1 : ℚ) : ℝ)*P.X 3+(((13/40) : ℚ) : ℝ)*P.arc 3)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 3 true
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 3+(((13/40) : ℚ) : ℝ)*P.arc 3)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 3 false
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((13/40) : ℚ) : ℝ)*P.arc 4)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 4 true
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 4+(((13/40) : ℚ) : ℝ)*P.arc 4)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 4 false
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
    change (((1 : ℚ) : ℝ)*P.X 5+(((21/100) : ℚ) : ℝ)*P.arc 5)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 5 true
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 6+(((1/10) : ℚ) : ℝ)*P.arc 6)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 6+(((1/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 6 false
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 6+(((21/100) : ℚ) : ℝ)*P.arc 6)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 6 false
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 6+(((13/40) : ℚ) : ℝ)*P.arc 6)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 6 false
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 6+(((1/2) : ℚ) : ℝ)*P.arc 6)≤(((96421/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 4 rfl 6 false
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
    change (((1 : ℚ) : ℝ)*P.X 7+(((13/40) : ℚ) : ℝ)*P.arc 7)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 7 true
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+(((1/5) : ℚ) : ℝ)*P.arc 7))))≤(((218313/1000000) : ℚ) : ℝ)
    push_cast
    have h : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
      exact P.dual_price 33 0 marked true rfl
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+(((21/50) : ℚ) : ℝ)*P.arc 7))))≤(((112247/500000) : ℚ) : ℝ)
    push_cast
    have h : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
      exact P.dual_price 34 0 marked true rfl
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+(((13/20) : ℚ) : ℝ)*P.arc 7))))≤(((23469/100000) : ℚ) : ℝ)
    push_cast
    have h : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((23469/100000) : ℚ) : ℝ) := by
      exact P.dual_price 35 0 marked true rfl
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 7+((((1/2) : ℚ) : ℝ)*P.arc 2+(((1/2) : ℚ) : ℝ)*P.arc 7)))))))≤(((381229/1000000) : ℚ) : ℝ)
    push_cast
    have h : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((381229/1000000) : ℚ) : ℝ) := by
      exact P.short_price 20 0 ear0 true false true rfl
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+((((1/2) : ℚ) : ℝ)*P.arc 5+(((1/2) : ℚ) : ℝ)*P.arc 7)))))))≤(((381229/1000000) : ℚ) : ℝ)
    push_cast
    have h : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+((1 : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((381229/1000000) : ℚ) : ℝ) := by
      exact P.short_price 20 6 ear6 true false true rfl
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((5743/15625) : ℚ) : ℝ)*Faces.chord P 0 1+((-1 : ℚ) : ℝ)*Faces.angle P 0 1)≤(((1711/100000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 1 tr01.2
    change (((5743/15625) : ℚ) : ℝ)*Faces.chord P 0 1-((1 : ℚ) : ℝ)*Faces.angle P 0 1≤(((1711/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*Faces.chord P 0 1+((-1 : ℚ) : ℝ)*Faces.angle P 0 1)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 2 tr01.2
    change (((222861/500000) : ℚ) : ℝ)*Faces.chord P 0 1-((1 : ℚ) : ℝ)*Faces.angle P 0 1≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((5743/15625) : ℚ) : ℝ)*Faces.chord P 0 7+((-1 : ℚ) : ℝ)*Faces.angle P 0 7)≤(((1711/100000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 1 tr07.2
    change (((5743/15625) : ℚ) : ℝ)*Faces.chord P 0 7-((1 : ℚ) : ℝ)*Faces.angle P 0 7≤(((1711/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*Faces.chord P 0 7+((-1 : ℚ) : ℝ)*Faces.angle P 0 7)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 2 tr07.2
    change (((222861/500000) : ℚ) : ℝ)*Faces.chord P 0 7-((1 : ℚ) : ℝ)*Faces.angle P 0 7≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*Faces.chord P 1 2+((-1 : ℚ) : ℝ)*Faces.angle P 1 2)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 2 tr12.2
    change (((222861/500000) : ℚ) : ℝ)*Faces.chord P 1 2-((1 : ℚ) : ℝ)*Faces.angle P 1 2≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*Faces.chord P 2 3+((-1 : ℚ) : ℝ)*Faces.angle P 2 3)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := Faces.sine_price P 2 tr23.2
    change (((222861/500000) : ℚ) : ℝ)*Faces.chord P 2 3-((1 : ℚ) : ℝ)*Faces.angle P 2 3≤(((6519/100000) : ℚ) : ℝ) at h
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
    change (((1 : ℚ) : ℝ)*Faces.angle P 0 1+(((1 : ℚ) : ℝ)*Faces.angle P 0 2+((1 : ℚ) : ℝ)*Faces.angle P 1 2))≤((1 : ℚ) : ℝ)
    push_cast
    have h := tr01.1.1
    change Faces.angle P 0 1+Faces.angle P 1 2+Faces.angle P 2 0≤1 at h
    rw [Faces.angle_swap P 2 0] at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*Faces.angle P 0 6+(((1 : ℚ) : ℝ)*Faces.angle P 0 7+((1 : ℚ) : ℝ)*Faces.angle P 6 7))≤((1 : ℚ) : ℝ)
    push_cast
    have h := tr06.1.1
    change Faces.angle P 0 6+Faces.angle P 6 7+Faces.angle P 7 0≤1 at h
    rw [Faces.angle_swap P 7 0] at h
    linarith only [h]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*Faces.angle P 0 2+(((1 : ℚ) : ℝ)*Faces.angle P 0 6+(((1 : ℚ) : ℝ)*Faces.angle P 2 3+(((1 : ℚ) : ℝ)*Faces.angle P 3 4+(((1 : ℚ) : ℝ)*Faces.angle P 4 5+((1 : ℚ) : ℝ)*Faces.angle P 5 6)))))≤((2 : ℚ) : ℝ)
    push_cast
    linarith only [rim]
  · rw [Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+((((1/2) : ℚ) : ℝ)*P.arc 7+(((-9/50) : ℚ) : ℝ)*Faces.chord P 0 1)))≤(((10029/250000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 12 0
    rw [Faces.rim_eq] at h
    change P.X 0+P.Y 0+(((1/2) : ℚ) : ℝ)*P.arc 0-(((9/50) : ℚ) : ℝ)*Faces.chord P 0 1≤(((10029/250000) : ℚ) : ℝ) at h
    rw [sameArc] at h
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
    change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+((((3/4) : ℚ) : ℝ)*P.arc 2+(((-7/50) : ℚ) : ℝ)*Faces.chord P 2 3)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := EdgeEnvelope.price P 16 2
    rw [Faces.rim_eq] at h
    change P.X 2+P.Y 2+(((3/4) : ℚ) : ℝ)*P.arc 2-(((7/50) : ℚ) : ℝ)*Faces.chord P 2 3≤(((72139/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block000
