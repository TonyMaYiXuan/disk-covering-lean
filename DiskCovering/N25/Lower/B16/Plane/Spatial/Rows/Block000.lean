module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block000

@[expose] public section

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block000
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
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

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  decide +kernel

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (_prior : Ready H Frame.Block000.before) :
    Contraction.Replay.pays (coordinates H Frame.Block000.cols) data := by
  classical
  have key : P.row=17 := H.core
  have mark : P.repeats={0} := H.marked
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  have domain : P.Profile [0, 6] (some 0) := by
    refine ⟨?_,mark⟩
    intro i hi
    change DiskCovering.N25.Lower.B16.Roles.ear P.row i
    rw [key]
    fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [DiskCovering.N25.Lower.B16.Roles.ear, DiskCovering.N25.Lower.B16.Roles.faces]; decide +kernel)
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have tr01 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=0) (b:=1) (c:=2) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr02 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=0) (b:=2) (c:=1) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr06 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=0) (b:=6) (c:=7) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr07 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=0) (b:=7) (c:=6) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr12 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=1) (b:=2) (c:=0) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr23 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=2) (b:=3) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr34 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=3) (b:=4) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr45 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=4) (b:=5) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr56 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=5) (b:=6) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr67 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=6) (b:=7) (c:=0) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have rim := (DiskCovering.N25.Lower.B16.Plane.Faces.row17 P key mark).1.rim
  simp only [Fin.sum_univ_six] at rim
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 (finRotate 6 0) = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 (finRotate 6 1) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 (finRotate 6 2) = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 (finRotate 6 3) = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 (finRotate 6 4) = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 (finRotate 6 5) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 0 = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 1 = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 2 = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 3 = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 4 = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 5 = (6 : Fin 10) by decide] at rim
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.angle_swap P 6 0] at rim
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
  · rw [Contraction.Advance.paid_iff]
    change (((-1 : ℚ) : ℝ)*P.arc 1+(((-1 : ℚ) : ℝ)*P.arc 2+(((-1 : ℚ) : ℝ)*P.arc 3+(((-1 : ℚ) : ℝ)*P.arc 4+(((-1 : ℚ) : ℝ)*P.arc 5+(((-1 : ℚ) : ℝ)*P.arc 6+((-1 : ℚ) : ℝ)*P.arc 7))))))≤(((-770479/2500000) : ℚ) : ℝ)
    push_cast
    have h : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-770479/2500000) := by
      have original := P.double_arc_budget 0 domain.2
      simp only [Fin.sum_univ_eight] at original
      linarith only [original]
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((1/10) : ℚ) : ℝ)*P.arc 7)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 0 false
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((21/100) : ℚ) : ℝ)*P.arc 7)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 0 false
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((13/40) : ℚ) : ℝ)*P.arc 7)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 0 false
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((1/10) : ℚ) : ℝ)*P.arc 1)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+(((1/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((21/100) : ℚ) : ℝ)*P.arc 1)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((13/40) : ℚ) : ℝ)*P.arc 1)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((1/2) : ℚ) : ℝ)*P.arc 1)≤(((96421/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 4 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 2+(((1/10) : ℚ) : ℝ)*P.arc 2)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 2 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 2+(((21/100) : ℚ) : ℝ)*P.arc 2)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 2 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((13/40) : ℚ) : ℝ)*P.arc 3)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 3 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 3+(((13/40) : ℚ) : ℝ)*P.arc 3)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 3 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((13/40) : ℚ) : ℝ)*P.arc 4)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 4 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 4+(((13/40) : ℚ) : ℝ)*P.arc 4)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 4 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1/10) : ℚ) : ℝ)*P.arc 5)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 5 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((21/100) : ℚ) : ℝ)*P.arc 5)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 5 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 6+(((1/10) : ℚ) : ℝ)*P.arc 6)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 6+(((1/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 6 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 6+(((21/100) : ℚ) : ℝ)*P.arc 6)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 6 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 6+(((13/40) : ℚ) : ℝ)*P.arc 6)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 6 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 6+(((1/2) : ℚ) : ℝ)*P.arc 6)≤(((96421/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 4 rfl 6 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 7+(((1/10) : ℚ) : ℝ)*P.arc 7)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 7 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 7+(((21/100) : ℚ) : ℝ)*P.arc 7)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 7 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 7+(((13/40) : ℚ) : ℝ)*P.arc 7)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 7 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+(((1/5) : ℚ) : ℝ)*P.arc 7))))≤(((218313/1000000) : ℚ) : ℝ)
    push_cast
    have h : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
      exact P.dual_price 33 0 marked true rfl
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+(((21/50) : ℚ) : ℝ)*P.arc 7))))≤(((112247/500000) : ℚ) : ℝ)
    push_cast
    have h : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
      exact P.dual_price 34 0 marked true rfl
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+(((13/20) : ℚ) : ℝ)*P.arc 7))))≤(((23469/100000) : ℚ) : ℝ)
    push_cast
    have h : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((23469/100000) : ℚ) : ℝ) := by
      exact P.dual_price 35 0 marked true rfl
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 7+((((1/2) : ℚ) : ℝ)*P.arc 2+(((1/2) : ℚ) : ℝ)*P.arc 7)))))))≤(((381229/1000000) : ℚ) : ℝ)
    push_cast
    have h : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((381229/1000000) : ℚ) : ℝ) := by
      exact P.short_price 20 0 ear0 true false true rfl
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+((((1/2) : ℚ) : ℝ)*P.arc 5+(((1/2) : ℚ) : ℝ)*P.arc 7)))))))≤(((381229/1000000) : ℚ) : ℝ)
    push_cast
    have h : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+((1 : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((381229/1000000) : ℚ) : ℝ) := by
      exact P.short_price 20 6 ear6 true false true rfl
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((5743/15625) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 1)≤(((1711/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 1 tr01.2
    change (((5743/15625) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 1≤(((1711/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 1)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr01.2
    change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 1≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((5743/15625) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7)≤(((1711/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 1 tr07.2
    change (((5743/15625) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7≤(((1711/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr07.2
    change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 1 2)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr12.2
    change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 1 2≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr23.2
    change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr23.2
    change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr34.2
    change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr34.2
    change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr45.2
    change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr45.2
    change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr56.2
    change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr56.2
    change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr67.2
    change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 1+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2+((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 1 2))≤((1 : ℚ) : ℝ)
    push_cast
    have h := tr01.1.1
    change DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 1+DiskCovering.N25.Lower.B16.Plane.Faces.angle P 1 2+DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 0≤1 at h
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.angle_swap P 2 0] at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 6+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7+((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7))≤((1 : ℚ) : ℝ)
    push_cast
    have h := tr06.1.1
    change DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 6+DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7+DiskCovering.N25.Lower.B16.Plane.Faces.angle P 7 0≤1 at h
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.angle_swap P 7 0] at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 6+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5+((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6)))))≤((2 : ℚ) : ℝ)
    push_cast
    linarith only [rim]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+((((1/2) : ℚ) : ℝ)*P.arc 7+(((-9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1)))≤(((10029/250000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 12 0
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 0+P.Y 0+(((1/2) : ℚ) : ℝ)*P.arc 0-(((9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1≤(((10029/250000) : ℚ) : ℝ) at h
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((3/4) : ℚ) : ℝ)*P.arc 1+(((-7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 16 1
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 1+P.Y 1+(((3/4) : ℚ) : ℝ)*P.arc 1-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2≤(((72139/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+((((3/4) : ℚ) : ℝ)*P.arc 2+(((-7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 16 2
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 2+P.Y 2+(((3/4) : ℚ) : ℝ)*P.arc 2-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((72139/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block000
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block001
open DiskCovering.Geometry.Basic (dot length sqNorm vsub)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(6,1), (7,1), (18,(1/4)), (35,(-3/50))], (105431/1000000)⟩,
  ⟨#[(6,1), (7,1), (18,(1/2)), (35,(-3/50))], (56863/500000)⟩,
  ⟨#[(6,1), (7,1), (18,(3/4)), (35,(-3/50))], (63141/500000)⟩,
  ⟨#[(6,1), (7,1), (18,(3/4)), (35,(-1/10))], (3017/31250)⟩,
  ⟨#[(6,1), (7,1), (18,1), (35,(-1/10))], (111709/1000000)⟩,
  ⟨#[(8,1), (9,1), (19,(1/4)), (37,(-3/50))], (105431/1000000)⟩,
  ⟨#[(8,1), (9,1), (19,(1/2)), (37,(-3/50))], (56863/500000)⟩,
  ⟨#[(8,1), (9,1), (19,(3/4)), (37,(-3/50))], (63141/500000)⟩,
  ⟨#[(8,1), (9,1), (19,(3/4)), (37,(-1/10))], (3017/31250)⟩,
  ⟨#[(8,1), (9,1), (19,1), (37,(-1/10))], (111709/1000000)⟩,
  ⟨#[(10,1), (11,1), (20,(3/4)), (39,(-7/50))], (72139/1000000)⟩,
  ⟨#[(12,1), (13,1), (21,(3/4)), (41,(-7/50))], (72139/1000000)⟩,
  ⟨#[(14,1), (15,1), (22,(1/2)), (29,(-9/50))], (10029/250000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(9/5)), (15,(4/5)), (16,(17/20)), (22,(17/20)), (25,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(9/5)), (15,(4/5)), (16,(5/4)), (22,(5/4)), (25,(-9313911/62500000))], (35093053/125000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,(4/5)), (15,(4/5)), (17,(17/20)), (22,(17/20)), (25,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,(9/5)), (1,1), (2,1), (3,(9/5)), (16,(17/20)), (22,(17/20)), (25,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,(4/5)), (11,(4/5)), (12,1), (13,1), (14,1), (15,1), (20,(17/20)), (22,(17/20)), (27,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(12,(9/5)), (13,1), (14,1), (15,(9/5)), (21,(17/20)), (22,(17/20)), (27,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,(4/5)), (12,(9/5)), (13,1), (14,1), (15,1), (21,(17/20)), (22,(17/20)), (27,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,(4/5)), (12,(9/5)), (13,1), (14,1), (15,1), (21,(5/4)), (22,(5/4)), (27,(-9313911/62500000))], (35093053/125000000)⟩,
  ⟨#[(0,-1), (1,-1), (2,-1), (3,-1), (4,-1), (5,-1), (6,-1), (7,-1), (8,-1), (9,-1), (10,-1), (11,-1), (12,-1), (13,-1), (14,-1), (15,-1)], -1⟩,
  ⟨#[(43,(35355339/50000000)), (44,(-35355339/50000000)), (79,(-35355339/50000000)), (80,(35355339/50000000))], 1⟩,
  ⟨#[(43,(4330127/5000000)), (44,(-49999999/100000000)), (79,(-4330127/5000000)), (80,(49999999/100000000))], 1⟩,
  ⟨#[(51,(-1617619/6250000)), (52,(48296291/50000000)), (79,(1617619/6250000)), (80,(-48296291/50000000))], 1⟩,
  ⟨#[(51,(-49999999/100000000)), (52,(4330127/5000000)), (79,(49999999/100000000)), (80,(-4330127/5000000))], 1⟩,
  ⟨#[(75,(-35355339/50000000)), (76,(-35355339/50000000)), (79,(35355339/50000000)), (80,(35355339/50000000))], 1⟩,
  ⟨#[(43,(4330127/5000000)), (44,(49999999/100000000)), (83,(-4330127/5000000)), (84,(-49999999/100000000))], 1⟩,
  ⟨#[(43,(35355339/50000000)), (44,(35355339/50000000)), (83,(-35355339/50000000)), (84,(-35355339/50000000))], 1⟩,
  ⟨#[(67,(-49999999/100000000)), (68,(-4330127/5000000)), (83,(49999999/100000000)), (84,(4330127/5000000))], 1⟩,
  ⟨#[(67,(-1617619/6250000)), (68,(-48296291/50000000)), (83,(1617619/6250000)), (84,(48296291/50000000))], 1⟩,
  ⟨#[(75,(-35355339/50000000)), (76,(35355339/50000000)), (83,(35355339/50000000)), (84,(-35355339/50000000))], 1⟩,
  ⟨#[(51,(4330127/5000000)), (52,(49999999/100000000)), (85,(-4330127/5000000)), (86,(-49999999/100000000))], 1⟩,
  ⟨#[(51,(35355339/50000000)), (52,(35355339/50000000)), (85,(-35355339/50000000)), (86,(-35355339/50000000))], 1⟩,
  ⟨#[(55,(-4330127/5000000)), (56,(49999999/100000000)), (85,(4330127/5000000)), (86,(-49999999/100000000))], 1⟩,
  ⟨#[(75,(1617619/6250000)), (76,(-48296291/50000000)), (85,(-1617619/6250000)), (86,(48296291/50000000))], 1⟩,
  ⟨#[(75,(49999999/100000000)), (76,(-4330127/5000000)), (85,(-49999999/100000000)), (86,(4330127/5000000))], 1⟩,
  ⟨#[(55,(-1617619/6250000)), (56,(48296291/50000000)), (87,(1617619/6250000)), (88,(-48296291/50000000))], 1⟩,
  ⟨#[(59,(-48296291/50000000)), (60,(-1617619/6250000)), (87,(48296291/50000000)), (88,(1617619/6250000))], 1⟩,
  ⟨#[(59,(-4330127/5000000)), (60,(-49999999/100000000)), (87,(4330127/5000000)), (88,(49999999/100000000))], 1⟩,
  ⟨#[(59,(-35355339/50000000)), (60,(-35355339/50000000)), (87,(35355339/50000000)), (88,(35355339/50000000))], 1⟩,
  ⟨#[(75,(4330127/5000000)), (76,(-49999999/100000000)), (87,(-4330127/5000000)), (88,(49999999/100000000))], 1⟩,
  ⟨#[(75,(48296291/50000000)), (76,(-1617619/6250000)), (87,(-48296291/50000000)), (88,(1617619/6250000))], 1⟩,
  ⟨#[(59,(-35355339/50000000)), (60,(35355339/50000000)), (89,(35355339/50000000)), (90,(-35355339/50000000))], 1⟩,
  ⟨#[(59,(-4330127/5000000)), (60,(49999999/100000000)), (89,(4330127/5000000)), (90,(-49999999/100000000))], 1⟩,
  ⟨#[(59,(-48296291/50000000)), (60,(1617619/6250000)), (89,(48296291/50000000)), (90,(-1617619/6250000))], 1⟩,
  ⟨#[(63,(-1617619/6250000)), (64,(-48296291/50000000)), (89,(1617619/6250000)), (90,(48296291/50000000))], 1⟩,
  ⟨#[(75,(48296291/50000000)), (76,(1617619/6250000)), (89,(-48296291/50000000)), (90,(-1617619/6250000))], 1⟩]

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  decide +kernel

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(43,(35355339/50000000)), (44,(-35355339/50000000)), (79,(-35355339/50000000)), (80,(35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(43,(4330127/5000000)), (44,(-49999999/100000000)), (79,(-4330127/5000000)), (80,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(51,(-1617619/6250000)), (52,(48296291/50000000)), (79,(1617619/6250000)), (80,(-48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 2)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(51,(-49999999/100000000)), (52,(4330127/5000000)), (79,(49999999/100000000)), (80,(-4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(75,(-35355339/50000000)), (76,(-35355339/50000000)), (79,(35355339/50000000)), (80,(35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(43,(4330127/5000000)), (44,(49999999/100000000)), (83,(-4330127/5000000)), (84,(-49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 0)) ((-4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 3) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(43,(35355339/50000000)), (44,(35355339/50000000)), (83,(-35355339/50000000)), (84,(-35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 0)) ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) (rod H (.central 3) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(67,(-49999999/100000000)), (68,(-4330127/5000000)), (83,(49999999/100000000)), (84,(4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 6)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 6)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 6)) ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) (rod H (.central 3) 6 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(67,(-1617619/6250000)), (68,(-48296291/50000000)), (83,(1617619/6250000)), (84,(48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 6)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 6)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 6)) ((1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(48296291/50000000))≤1) (rod H (.central 3) 6 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(75,(-35355339/50000000)), (76,(35355339/50000000)), (83,(35355339/50000000)), (84,(-35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 8)) ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) (rod H (.central 3) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(51,(4330127/5000000)), (52,(49999999/100000000)), (85,(-4330127/5000000)), (86,(-49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 2)) ((-4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 4) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(51,(35355339/50000000)), (52,(35355339/50000000)), (85,(-35355339/50000000)), (86,(-35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 2)) ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) (rod H (.central 4) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(55,(-4330127/5000000)), (56,(49999999/100000000)), (85,(4330127/5000000)), (86,(-49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 3)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 3)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 4) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(75,(1617619/6250000)), (76,(-48296291/50000000)), (85,(-1617619/6250000)), (86,(48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 8)) ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) (rod H (.central 4) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(75,(49999999/100000000)), (76,(-4330127/5000000)), (85,(-49999999/100000000)), (86,(4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 8)) ((-49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(4330127/5000000))≤1) (rod H (.central 4) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(55,(-1617619/6250000)), (56,(48296291/50000000)), (87,(1617619/6250000)), (88,(-48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 3)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 3)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 5) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_38 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(59,(-48296291/50000000)), (60,(-1617619/6250000)), (87,(48296291/50000000)), (88,(1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 4)) ((48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(1617619/6250000))≤1) (rod H (.central 5) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(59,(-4330127/5000000)), (60,(-49999999/100000000)), (87,(4330127/5000000)), (88,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 4)) ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) (rod H (.central 5) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_40 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(59,(-35355339/50000000)), (60,(-35355339/50000000)), (87,(35355339/50000000)), (88,(35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 4)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.central 5) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_41 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(75,(4330127/5000000)), (76,(-49999999/100000000)), (87,(-4330127/5000000)), (88,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 8)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 5) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_42 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(75,(48296291/50000000)), (76,(-1617619/6250000)), (87,(-48296291/50000000)), (88,(1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 8)) ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) (rod H (.central 5) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(59,(-35355339/50000000)), (60,(35355339/50000000)), (89,(35355339/50000000)), (90,(-35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 4)) ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) (rod H (.central 6) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(59,(-4330127/5000000)), (60,(49999999/100000000)), (89,(4330127/5000000)), (90,(-49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 4)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 6) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(59,(-48296291/50000000)), (60,(1617619/6250000)), (89,(48296291/50000000)), (90,(-1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 4)) ((48296291/50000000),(-1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(-1617619/6250000))≤1) (rod H (.central 6) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(63,(-1617619/6250000)), (64,(-48296291/50000000)), (89,(1617619/6250000)), (90,(48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 5)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 5)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 5)) ((1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(48296291/50000000))≤1) (rod H (.central 6) 5 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_47 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(75,(48296291/50000000)), (76,(1617619/6250000)), (89,(-48296291/50000000)), (90,(-1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 8)) ((-48296291/50000000),(-1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(-1617619/6250000))≤1) (rod H (.central 6) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (_prior : Ready H Frame.Block000.before) :
    Contraction.Replay.pays (coordinates H Frame.Block000.cols) data := by
  classical
  have key : P.row=17 := H.core
  have mark : P.repeats={0} := H.marked
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  have domain : P.Profile [0, 6] (some 0) := by
    refine ⟨?_,mark⟩
    intro i hi
    change DiskCovering.N25.Lower.B16.Roles.ear P.row i
    rw [key]
    fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [DiskCovering.N25.Lower.B16.Roles.ear, DiskCovering.N25.Lower.B16.Roles.faces]; decide +kernel)
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((1/4) : ℚ) : ℝ)*P.arc 3+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4)))≤(((105431/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 4 3
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((1/4) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((105431/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((1/2) : ℚ) : ℝ)*P.arc 3+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4)))≤(((56863/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 3
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((1/2) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((56863/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((3/4) : ℚ) : ℝ)*P.arc 3+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4)))≤(((63141/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 3
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((3/4) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((63141/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((3/4) : ℚ) : ℝ)*P.arc 3+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4)))≤(((3017/31250) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 15 3
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((3/4) : ℚ) : ℝ)*P.arc 3-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((3017/31250) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.arc 3+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4)))≤(((111709/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 19 3
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 3+P.Y 3+((1 : ℚ) : ℝ)*P.arc 3-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((111709/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((1/4) : ℚ) : ℝ)*P.arc 4+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5)))≤(((105431/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 4 4
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((1/4) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((105431/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((1/2) : ℚ) : ℝ)*P.arc 4+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5)))≤(((56863/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 4
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((1/2) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((56863/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((3/4) : ℚ) : ℝ)*P.arc 4+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5)))≤(((63141/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 4
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((3/4) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((63141/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((3/4) : ℚ) : ℝ)*P.arc 4+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5)))≤(((3017/31250) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 15 4
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((3/4) : ℚ) : ℝ)*P.arc 4-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((3017/31250) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.arc 4+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5)))≤(((111709/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 19 4
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 4+P.Y 4+((1 : ℚ) : ℝ)*P.arc 4-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((111709/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((3/4) : ℚ) : ℝ)*P.arc 5+(((-7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 16 5
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((3/4) : ℚ) : ℝ)*P.arc 5-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((72139/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((3/4) : ℚ) : ℝ)*P.arc 6+(((-7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 16 6
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((3/4) : ℚ) : ℝ)*P.arc 6-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((72139/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+((((1/2) : ℚ) : ℝ)*P.arc 7+(((-9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7)))≤(((10029/250000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 12 7
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 7+P.Y 7+(((1/2) : ℚ) : ℝ)*P.arc 7-(((9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((10029/250000) : ℚ) : ℝ) at h
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((9/5) : ℚ) : ℝ)*P.Y 1+((((4/5) : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 1+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-832517/5000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((9/5) : ℚ) : ℝ)*P.Y 1+((((4/5) : ℚ) : ℝ)*P.Y 7+((((5/4) : ℚ) : ℝ)*P.arc 1+((((5/4) : ℚ) : ℝ)*P.arc 7+(((-9313911/62500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((35093053/125000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 6) 6 (35093053/125000000) (429767/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+((((5/2) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((35093053/125000000) : ℚ) : ℝ)-(((429767/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((35093053/125000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((4/5) : ℚ) : ℝ)*P.X 2+((((4/5) : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 2+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-832517/5000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2))))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((8/5) : ℚ) : ℝ)*P.X 2))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((9/5) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((9/5) : ℚ) : ℝ)*P.Y 1+((((17/20) : ℚ) : ℝ)*P.arc 1+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-832517/5000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((4/5) : ℚ) : ℝ)*P.X 0+((((4/5) : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 5+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-832517/5000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6))))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 6 ear6 true false
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((((17/10) : ℚ) : ℝ)*P.arc 5+(((8/5) : ℚ) : ℝ)*P.Y 5)+((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 0≤(((1103913/5000000) : ℚ) : ℝ) at h
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 6 0] at h
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((9/5) : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+((((9/5) : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 6+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-832517/5000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 6 ear6 false true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((((17/10) : ℚ) : ℝ)*P.arc 6+(((8/5) : ℚ) : ℝ)*P.X 6)+((((17/10) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 0≤(((1103913/5000000) : ℚ) : ℝ) at h
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 6 0] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((4/5) : ℚ) : ℝ)*P.X 0+((((9/5) : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 6+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-832517/5000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6)))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 6 ear6 false false
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((((17/10) : ℚ) : ℝ)*P.arc 6+(((8/5) : ℚ) : ℝ)*P.X 6)+((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 0≤(((1103913/5000000) : ℚ) : ℝ) at h
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 6 0] at h
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((4/5) : ℚ) : ℝ)*P.X 0+((((9/5) : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+((((5/4) : ℚ) : ℝ)*P.arc 6+((((5/4) : ℚ) : ℝ)*P.arc 7+(((-9313911/62500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6)))))))≤(((35093053/125000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 6) 6 (35093053/125000000) (429767/1000000) (by decide +kernel) (by decide +kernel) 6 ear6 false false
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((((5/2) : ℚ) : ℝ)*P.arc 6+(((8/5) : ℚ) : ℝ)*P.X 6)+((((5/2) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0))/2+((((35093053/125000000) : ℚ) : ℝ)-(((429767/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 0≤(((35093053/125000000) : ℚ) : ℝ) at h
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 6 0] at h
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7)))))))))))))))≤((-1 : ℚ) : ℝ)
    push_cast
    have h : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
      linarith only [hw]
    linarith only [h]
  · exact row_22 H
  · exact row_23 H
  · exact row_24 H
  · exact row_25 H
  · exact row_26 H
  · exact row_27 H
  · exact row_28 H
  · exact row_29 H
  · exact row_30 H
  · exact row_31 H
  · exact row_32 H
  · exact row_33 H
  · exact row_34 H
  · exact row_35 H
  · exact row_36 H
  · exact row_37 H
  · exact row_38 H
  · exact row_39 H
  · exact row_40 H
  · exact row_41 H
  · exact row_42 H
  · exact row_43 H
  · exact row_44 H
  · exact row_45 H
  · exact row_46 H
  · exact row_47 H

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block001
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block002
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨573, r"1p!k,2j~R72LuBE92*!2bz;MDP.8.Z-jRw:5]]lgIDyx~eRw_l-iw5-va/Ri.6Ir32_h5kKaO4D67PL=TWbM,!w;HxhTgKL@,X[i=Y~i]qAWEA03#p-Kr8;*Kn0/&i!DF]Dd+)d9eIlFixl]37LNA?I=Y#ey_]zf720FTgIJq$3tTphEI?JR07,2;Zx90TzJM0MSR05a:kIk,zPumj-5UmG0H#BT4*&;lUN8lKEC6=@u:/u,#1KXRFDBFiwu6^EKm-TJpap-cATLeLbsYyWyg(M%LjYKSz!N^U9k$d0w*$D4#0O*m01B7@fEEB50KK/iJBS2[w;oMA#3RB0Ss:H[r,Rst#1/#V5Lp,k7K1.w!~nn[-q,hS5zzo!]cHhZm)C:(m.0q5=gSK^kOI&bKnoB^04k%SU&H[p(3T3o40p%?U.(6r0Z-(AmKuOqBEwP%36cO:3rqoG3jhFsUc.vc#8@%T0=0Q#kP*1V0=4-b3lL2ZEI~A2poGzY4n8yhg?r]mEh%KIu;T:G0y*UX!K?;J4][un0:B4/08"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .seventeen Frame.Block000.before Frame.Block000.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block000.cols Frame.Block000.before Frame.Block000.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block000.before) :
    Contraction.Replay.pays (coordinates H Frame.Block000.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block000.cols Frame.Block000.before Frame.Block000.other
    sectors itemsPayload manualRows prior (Frame.Block000.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block002
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block003
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block000.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block000.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨483, r"0RdA(0ssT!2nPlPGgKTH0svM*qkvFg-QhRFgaLK+DC@svEdcx:1!C(lkOkL?._0+Xz4hS(b-07r%j;1c]kgCOF#GGl*FvBb6u!J46?y8XF3=Hyddplut:Aha7ooSTb[/1)fB;V&uEAK?0J.XK/fDWzM)*QebK--E@t%5]g0a-xRE5V~fGENNTplcI%mH*y07U:ahB?RT[j[O:1X_=k0tpOp3xEkA7MP(xgE0sY1zZirJ?(EUXPB.j3lspk5rPHE-OuZW0.eHx7XS:vyHSFG2Vzh@T:*cO#0#*1*l3?y080R3Kwsi-VWJ=!1x5jl1zd2TxND:cghBp=xB!OZ%mUy8anh!72eq!sfISru6ann25TFlIJahniU/KY[RRDP?%BTa-?&vnW2eAqO7v@Z?:s?Adb0JMR3jj.YGZz4v0%$G)xCGQ(ac~K+Q$nB.v36MS9Sa/[:^MgqVSgPt-HXY&Q2/]t=~8vb@tiii2c!xB0W"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .seventeen Frame.Block000.before Frame.Block000.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block000.cols Frame.Block000.before Frame.Block000.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block000.before) :
    Contraction.Replay.pays (coordinates H Frame.Block000.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block000.cols Frame.Block000.before Frame.Block000.other
    sectors itemsPayload manualRows prior (Frame.Block000.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block003
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block004
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block000.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block000.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨371, r"0RdA(0RRH;1@c8GL]$g_0suoJj^Bh#E%Phm1KUplfIT]hr~_uks(;MZ)2IXAc.KQ4F&Y3p1J)78pbt.GSpYq7=DG8Gpd**K7QiqC0caG!z!srQOaW]Z9KaUg2QUSs-6wpyxU6zI^9.1,Y8[Moe7MvC=dz)$h/4u3+$sR_4=f8jfITpv3IO#2Y$yZOJ-0z30QW+Gr~_:#Du6v2GN/R6)hd8JJzA&(1KFy806p5M8sCE&NDu;iJusjT0QCZZC.EFGz=QIo(JFvFJsPM3031"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .seventeen Frame.Block000.before Frame.Block000.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block000.cols Frame.Block000.before Frame.Block000.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block000.before) :
    Contraction.Replay.pays (coordinates H Frame.Block000.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block000.cols Frame.Block000.before Frame.Block000.other
    sectors itemsPayload manualRows prior (Frame.Block000.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block004
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block005
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block000.entry ++
  (List.finRange 12).map Scalars.Block001.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block000.checked j
  · rw [← hj]; exact Scalars.Block001.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨387, r"0RdA(0ssSp1@cBIR7D5_0st~J$AAC-t;~%v1KZXEKpv.F3IO$CkWdG#;81OO4]]U%0DGXIr~_/FRRDStN_vxzMN^Rlttx-$.-x%k-IS9M3qWPd09yiJ7y]4(0KgWY-Nk$bY9q7P(^,ln4@^_V+IIk(CgZpS0XLn%a0#F-8h_j?[~2@M9?$eb0QCewPzS0iihw-~Y*Yd3d!nEZ1Kt$;Kpyz03IOz:I8X.s:q3A%4@p)h0DADCC.EFB-XoeLh?heg(,lA,da9=c062"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .seventeen Frame.Block000.before Frame.Block000.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block000.cols Frame.Block000.before Frame.Block000.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block000.before) :
    Contraction.Replay.pays (coordinates H Frame.Block000.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block000.cols Frame.Block000.before Frame.Block000.other
    sectors itemsPayload manualRows prior (Frame.Block000.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block005
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block006
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block001.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block001.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨385, r"0RdA(0ssSn1@cBIRaFQF0RTfZUj+aF&*QJ3;kkAb1E;YZpboI83V/G^zA6Ck9V(~-0O?%LPzO$[s(;Dhxl]qxc8Z[51GQBEfF1IvJP$rR=%)z^m-#@V3SbJrs8aw[RE3xV[^vRUrR8hqeYyEByZ!hd5[nk[fJ#Q,ZUHJA:!.]*4E]664(7RxfI4CzDgf&W*r)=pJEEWt0PhNbr~^$#l^UUTPO1RuI:k?20oJO3pboiIRRDIX:Zk*_p]+n2bVaBG4wkh50n,+s08"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .seventeen Frame.Block000.before Frame.Block000.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block000.cols Frame.Block000.before Frame.Block000.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block000.before) :
    Contraction.Replay.pays (coordinates H Frame.Block000.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block000.cols Frame.Block000.before Frame.Block000.other
    sectors itemsPayload manualRows prior (Frame.Block000.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block006
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block007
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block002.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block002.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨389, r"0RdA(0ssSr1@cBIL@[P&0su2JuK=r65!6$U@48S=cb_DU*nk^9EXn_nId)J70nM@2pbmAEWdL)[D5wLUlL~,2IXI]T1C^PafH[QWr~]V=3V/DN/%=ppA*z5m.V8:i9G0p81Ctd%0CJ+J6F4X$pEdA%DERPAev39Z0Z24@U.zT3CIF,Y3SbIQpo9TQA4a.5lV]O:l01^Y0Va0.5(qvHfJt7U;g1uy?]51$)JNoXfH~D=lmW?x;4S,/o=D=X9Q!B(0m(%[KpdD.Q~_AwML,-^0-rg"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .seventeen Frame.Block000.before Frame.Block000.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block000.cols Frame.Block000.before Frame.Block000.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block000.before) :
    Contraction.Replay.pays (coordinates H Frame.Block000.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block000.cols Frame.Block000.before Frame.Block000.other
    sectors itemsPayload manualRows prior (Frame.Block000.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block007
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block008
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block002.entry ++
  (List.finRange 12).map Scalars.Block003.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block002.checked j
  · rw [← hj]; exact Scalars.Block003.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨389, r"0RdA(0ssSr1@cBIRYV8_0suoJuLS=A3EZb&4^P2S0QQO;pbu)QXaM)hOh_)NJwQMY0QEwEC.E3Cu%HiI@d.X=1KtV%pbvZ~ssQw/:YxuyTB,o@?~#@R4@:MO0QQQYpbu)Q:HzlYI)FV8PM]A/$B+ZndIN#40bh?owgG=G3qYm,0JREWAPZoo*8?h$W5PTWFg7ipxCGKRV&D=]HVc4F1lleE-1h7TT7XUB1n?Hk2fLo5Kpv0~1ps.sv/jmA9=tO?0DFNzPzRz@0swk7"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .seventeen Frame.Block000.before Frame.Block000.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block000.cols Frame.Block000.before Frame.Block000.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block000.before) :
    Contraction.Replay.pays (coordinates H Frame.Block000.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block000.cols Frame.Block000.before Frame.Block000.other
    sectors itemsPayload manualRows prior (Frame.Block000.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block008
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block009
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block003.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block003.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨373, r"0RdA(0ssQ@1@cBIMr8-G0RTfZe+2*l,y**b;&qlD2UMZ_fI78MQ~_m1YM:6ux:W#n9onb?1EC#20CY2[pbnIE)B)5?[T#o72G-ys+Ohz32XfQ@Kpi1a6##U@R8#=f9kEac0CxpIQ~_)-HBbk5(kg&D4w+N^0Ch?Br~^82)j%DZ/i~tH?%uhM2M&MWSQ7wL3V_/k096WLm-$g.9KaRAgO~!OaIpYYDd*tzzro[kR_0mz8,PlWIrRXR.,TJ60p3qxPzO*%*#I4J)g4%d2W&@I0W"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .seventeen Frame.Block000.before Frame.Block000.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block000.cols Frame.Block000.before Frame.Block000.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block000.before) :
    Contraction.Replay.pays (coordinates H Frame.Block000.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block000.cols Frame.Block000.before Frame.Block000.other
    sectors itemsPayload manualRows prior (Frame.Block000.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block009
end
