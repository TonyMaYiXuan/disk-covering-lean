module

public import DiskCovering.N25.Lower.B15.K9.Exterior.OccupiedArc
public import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

/-! A central face forces a common oriented switch interval. The admissible
endpoints are decided on at most fifteen labels by the integer gap budget. -/

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.FaceGap

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SwitchPaths DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowReplay DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi
open DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.OccupiedArc
open scoped BigOperators

def candidate (S : Finset (Fin 15)) (a b : Fin 15) : Bool :=
  decide (a≠b ∧ a∈S ∧ b∈S ∧ scale-ticks 3<(complementWidth a b : Int)*ticks 0) &&
    S.checkAll (fun j => decide (width a j≤width a b))

def endpoints (S : Finset (Fin 15)) : Finset (Fin 15 × Fin 15) :=
  (S ×ˢ S).filter (fun e => candidate S e.1 e.2=true)

def certifiedEnd (S : Finset (Fin 15)) (a b : Fin 15) : Bool :=
  (endpoints S).checkAll (fun e => decide (e=(a,b)))

noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15)

private theorem exact_width (a b : Fin 15) :
    width (original C hB a) (original C hB b)=width a b := by
  simp [original,width,hB]

include P in
theorem available (two : TwoSteps C) (f : VoronoiFace C.center)
    (s : ∀ i : Fin D.size,Sector C D i) (S : Finset (Fin 15))
    (different : ∃i∈S, ∃j∈S, i≠j)
    (attached : ∀ z∈S, ∃ i : Fin D.size, D.vertex i∈f.val ∧
      SwitchPaths.Sector.sees C D (s i) (original C hB z)) :
    ∃e∈endpoints S,turn C (original C hB e.1) (original C hB e.2)<(Classification.AngularCaps.cap 3 : ℝ) := by
  classical
  let T := S.image (original C hB)
  obtain ⟨i,hi,j,hj,ij⟩ := different
  have idiff : original C hB i≠original C hB j :=
    fun eqn => ij (Fin.ext (congrArg (Fin.val : Fin C.boundary.count → ℕ) eqn))
  have both : ∃x∈T, ∃y∈T,x≠y :=
    ⟨_,Finset.mem_image.mpr ⟨i,hi,rfl⟩,_,Finset.mem_image.mpr ⟨j,hj,rfl⟩,idiff⟩
  obtain ⟨φ,disk⟩ := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.FaceWindow.common_arc C D P hB two f s
  have common (z : Fin C.boundary.count) (hz : z∈T) :
      ∃u, boundaryPoint u=C.boundary.switch z ∧ |u-φ|<(Classification.AngularCaps.cap 3 : ℝ)/2 := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨idx,fidx,hidx⟩ := attached q hq
    exact disk idx _ fidx hidx
  obtain ⟨x,hx,y,hy,ne,sharp,occupy,long⟩ := extremal C T
    ⟨_,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩ both (by norm_num [Classification.AngularCaps.cap]) common
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  have wide : scale-ticks 3 < (complementWidth a b : Int)*ticks 0 := by
    have p := mul_lt_mul_of_pos_left long (show (0:ℝ)<(scale:ℝ) by norm_num [scale])
    have widthEq : complementWidth (original C hB a) (original C hB b)=complementWidth a b := by
      simp only [complementWidth,exact_width,hB]
    rw [widthEq] at p
    have real : (scale:ℝ)-(ticks 3 : ℝ)<(complementWidth a b : ℝ)*(ticks 0 : ℝ) := by
      rw [ticks_eq,ticks_eq]
      nlinarith only [p]
    exact_mod_cast real
  refine ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,?_⟩,sharp⟩
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true ⟨fun eqn => ne (congrArg (original C hB) eqn),ha,hb,wide⟩,?_⟩
  apply (Finset.checkAll_eq_true _ _).mpr
  intro z hz
  apply decide_eq_true
  simpa only [exact_width] using occupy (original C hB z) (Finset.mem_image.mpr ⟨z,hz,rfl⟩)

include P in
theorem bound (two : TwoSteps C) (f : VoronoiFace C.center)
    (s : ∀i : Fin D.size,Sector C D i) (S : Finset (Fin 15))
    (different : ∃i∈S, ∃j∈S, i≠j)
    (attached : ∀ z∈S, ∃i : Fin D.size,D.vertex i∈f.val ∧ SwitchPaths.Sector.sees C D (s i) (original C hB z))
    {a b : Fin 15} (cert : certifiedEnd S a b=true) :
    turn C (original C hB a) (original C hB b)<(Classification.AngularCaps.cap 3 : ℝ) := by
  obtain ⟨e,he,sharp⟩ := available C D P hB two f s S different attached
  have same : e=(a,b) := of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp cert e he)
  simpa only [same] using sharp

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.FaceGap
