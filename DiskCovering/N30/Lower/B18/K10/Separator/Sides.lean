module

public import DiskCovering.N30.Lower.B18.K10.Separator
public import DiskCovering.N30.Lower.B18.K10.Separator.Chain
public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorSides
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open B16.StarFaceGeometry B16.TwoFiveStars Planar.B18Actual DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarBudget DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped Classical BigOperators

abbrev Edge := Site × Site
abbrev Tri := Site × Site × Site
def labels (t : Tri) : Finset Site := {t.1,t.2.1,t.2.2}
def boundary (t : Tri) : Finset Edge := {(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}
def proper (t : Tri) := decide (t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2)
def useCount {n : Nat} (pay : Fin n→Tri) (t : Tri) := (Finset.univ.filter (fun i=>pay i=t)).card

structure Side (n : Nat) where
  faces : Finset Tri
  rods : Fin n→Edge
  pay : Fin n→Tri
  arc : Finset Edge

/-- All folds are over supplied original triangles or their three sides. -/
def checks {n : Nat} (S : Finset (Finset Site)) (v : Side n) :=
  let on:=Finset.univ.image v.rods
  v.faces.checkAll (fun f=>proper f && decide (labels f∈S ∧ useCount v.pay f≤2)) &&
    v.faces.checkAll (fun f=>v.faces.checkAll (fun g=> (boundary f).checkAll fun e=>
      decide (e∈boundary g → f=g))) &&
    (List.finRange n).all (fun i=>let e:=v.rods i; let f:=v.pay i
      decide (f∈v.faces ∧ e.1≠e.2 ∧ e.1∈labels f ∧ e.2∈labels f)) &&
    decide (boundaryEdges v.faces boundary=v.arc∪on ∧ Disjoint v.arc on ∧ Function.Injective v.rods)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "W" => originalWord M T.P T.ten T.whole
variable (hm : M.diagram.m=30) (C : Finset (Finset Site)) (actual : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
local notation "S" => region C W

include hm actual in
theorem source (t : Tri) (registered : labels t∈S) :
    ∃f:M.diagram.Face,f.val=(labels t).image I:=by
  have h:=Finset.mem_image_of_mem (Finset.image I) registered
  rw [Stars.B18Actual.TenStarBudget.all_rows M T hb hm C actual] at h
  obtain ⟨f,_,eq⟩:=Finset.mem_image.mp h
  exact ⟨f,eq⟩

def faceAt (t : Tri) : M.diagram.Face:=if h:labels t∈S then (source M T hb hm C actual t h).choose
  else face D (DiskCovering.N30.Lower.B18.K10.B18Actual.TenNetwork.pinOrder M T.P hb 0)

theorem faceAt_eq (t : Tri) (registered : labels t∈S) :
    (faceAt M T hb hm C actual t).val=(labels t).image I:=by
  rw [faceAt,dite_eq_left registered];exact (source M T hb hm C actual t registered).choose_spec

def value (e : Edge) := cross (M.diagram.center (I e.1)) (M.diagram.center (I e.2))/2

theorem face_area (t : Tri) (used : proper t=true) (registered : labels t∈S) :
    (∑e∈boundary t,value M T hb e) ≤ M.diagram.rho^2*area (faceAt M T hb hm C actual t) M.diagram.rho:=by
  obtain ⟨ab,ac,bc⟩:=of_decide_eq_true used
  let f:=faceAt M T hb hm C actual t
  have name:=faceAt_eq M T hb hm C actual t registered
  have emb:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  have inc {j:Site} (h:j∈labels t):I j∈f.val:=by rw [show f.val=_ from name];exact Finset.mem_image_of_mem I h
  have a:=named_area (r:=M.diagram.rho) (inc (show t.1∈labels t by simp [labels]))
    (inc (show t.2.1∈labels t by simp [labels])) (inc (show t.2.2∈labels t by simp [labels]))
    (fun h=>ab (emb h)) (fun h=>ac (emb h)) (fun h=>bc (emb h))
  have p:=Classification.OwnerAreaBudget.positive_radius D
  have norm : M.diagram.rho^2*area f M.diagram.rho=|orient (M.diagram.center (I t.1)) (M.diagram.center (I t.2.1)) (M.diagram.center (I t.2.2))|/2:=by
    rw [a];field_simp [p.ne']
  rw [show faceAt M T hb hm C actual t=f from rfl,norm]
  have h:=le_abs_self (orient (M.diagram.center (I t.1)) (M.diagram.center (I t.2.1)) (M.diagram.center (I t.2.2)))
  have h1 : (t.1,t.2.1)∉({(t.2.1,t.2.2),(t.2.2,t.1)}:Finset Edge) := by
    intro hm; simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hm
    rcases hm with ⟨e,_⟩|⟨e,_⟩
    · exact ab e
    · exact ac e
  have h2 : (t.2.1,t.2.2)∉({(t.2.2,t.1)}:Finset Edge) := by
    intro hm; simp only [Finset.mem_singleton,Prod.mk.injEq] at hm
    exact bc hm.1
  simp only [boundary,Finset.sum_insert h1,Finset.sum_insert h2,Finset.sum_singleton,value]
  dsimp only [orient,vsub,cross] at *
  linarith only [h]

/-- An oriented combinatorial side has no orientation premise about the
actual drawing. Its signed sum is bounded by the ordinary area of its true faces. -/
theorem paid {n : Nat} (v : Side n) (verified : checks S v=true) :
    (∑e∈v.arc,value M T hb e)+(∑i,value M T hb (v.rods i))+
      (∑i,M.diagram.rho^2*tax M.diagram.rho (faceAt M T hb hm C actual (v.pay i))/2) ≤
        (v.faces.card:ℝ)*(M.diagram.rho^2*maximumArea):=by
  simp only [checks,Bool.and_eq_true,Finset.checkAll_eq_true,List.all_eq_true,
    List.mem_finRange,true_implies,decide_eq_true_eq] at verified
  obtain ⟨⟨⟨good,unique⟩,rod⟩,bd,apart,inj⟩:=verified
  let weight:=value M T hb
  let fee:=fun t=>M.diagram.rho^2*tax M.diagram.rho (faceAt M T hb hm C actual t)/2
  have pos:=Classification.OwnerAreaBudget.positive_radius D
  have fee0 (t : Tri):0≤fee t:=div_nonneg (mul_nonneg (sq_nonneg _) (tax_nonneg M.diagram.normalizedCover pos _)) (by norm_num)
  have fibers:=Finset.sum_fiberwise_of_maps_to' (s:=Finset.univ) (t:=v.faces) (g:=v.pay)
    (fun i _=>(rod i).1) fee
  have price : (∑i,fee (v.pay i))≤∑t∈v.faces,2*fee t:=by
    rw [←fibers]
    apply Finset.sum_le_sum
    intro t member
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (good t member).2.2) (fee0 t)
  have flow:=sum_faces_eq_boundary v.faces boundary weight (fun f hf g hg e he=>unique f hf g hg e he)
    (fun e _=>by dsimp only [weight,value,cross,Prod.swap];ring)
  rw [bd,Finset.sum_union apart,Finset.sum_image inj.injOn] at flow
  have cap:=Finset.sum_le_sum (s:=v.faces) (fun t member=>
    face_area M T hb hm C actual t (good t member).1 (good t member).2.1)
  have distribute:(∑t∈v.faces,M.diagram.rho^2*area (faceAt M T hb hm C actual t) M.diagram.rho)+
      (∑t∈v.faces,2*fee t)=(v.faces.card:ℝ)*(M.diagram.rho^2*maximumArea):=by
    rw [←Finset.sum_add_distrib]
    simp only [fee,tax,show ∀x:ℝ,M.diagram.rho^2*x+2*(M.diagram.rho^2*(maximumArea-x)/2)=M.diagram.rho^2*maximumArea from by intro x;ring,
      Finset.sum_const,nsmul_eq_mul]
  change (∑t∈v.faces,∑e∈boundary t,weight e)≤_ at cap
  rw [flow] at cap
  change (∑e∈v.arc,weight e)+(∑i,weight (v.rods i))+(∑i,fee (v.pay i))≤_
  linarith only [cap,price,distribute]

def energy (e : Edge) := sqDist (M.diagram.center (I e.1)) (M.diagram.center (I e.2))

include hm actual in
/-- Every cut rod now uses its named remaining face. Incidences have been
counted in the same side that produces the boundary flux in `paid`. -/
theorem account {n : Nat} (v : Side n) (verified : checks S v=true) (u gain : ℚ)
    (pos:0<u) (cap:1/2+(1/4)*u/(4+u)+gain≤1299038/2000000) :
    (∑e∈v.arc,value M T hb e)+(∑i,value M T hb (v.rods i))+
      (∑i,energy M T hb (v.rods i))/(4*(u:ℝ)) ≤
      (v.faces.card:ℝ)*(M.diagram.rho^2*maximumArea)+(n:ℝ)*((1/(u:ℝ)-(gain:ℝ))*M.diagram.rho^2):=by
  have balance:=paid M T hb hm C actual v verified
  simp only [checks,Bool.and_eq_true,Finset.checkAll_eq_true,List.all_eq_true,
    List.mem_finRange,true_implies,decide_eq_true_eq] at verified
  obtain ⟨⟨⟨good,_⟩,rods⟩,_⟩:=verified
  have emb:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  have edge (i : Fin n) : energy M T hb (v.rods i)/(4*(u:ℝ))-
      M.diagram.rho^2*tax M.diagram.rho (faceAt M T hb hm C actual (v.pay i))/2≤(1/(u:ℝ)-(gain:ℝ))*M.diagram.rho^2:=by
    obtain ⟨use,ne,first,last⟩:=rods i
    have id:=faceAt_eq M T hb hm C actual (v.pay i) (good _ use).2.1
    exact DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.half_edge D _ (fun h=>ne (emb h)) (id.symm ▸ Finset.mem_image_of_mem I first)
      (id.symm ▸ Finset.mem_image_of_mem I last) u gain pos cap
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>edge i)
  rw [Finset.sum_sub_distrib,←Finset.sum_div] at all
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at all
  linarith only [all,balance]

end
end DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorSides
