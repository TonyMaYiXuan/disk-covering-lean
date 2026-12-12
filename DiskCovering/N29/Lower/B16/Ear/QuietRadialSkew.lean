module

public import DiskCovering.N29.Lower.B16.Ear.QuietSigned
public import DiskCovering.N29.Lower.Classification.TriangleRadialAngles
public import DiskCovering.N29.Lower.B16.Ear.TenMoments

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed advance ordered)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross dot length length_sq length_vsub_swap sqNorm vsub)
open Geometry.Basic.VectorAngle Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot} {R : Compressed D hb i}

theorem skew_equations {u v L χ ψ δ : ℝ} (δ0 : 0<δ) (δπ : δ<Real.pi) (sum : χ+ψ+δ=Real.pi)
    (base₁ : L*Real.cos χ=u-v*Real.cos δ) (base₂ : L*Real.cos ψ=v-u*Real.cos δ) :
    let t:=(χ-ψ)/2
    L*Real.sin t=(v-u)*Real.cos (δ/2) ∧ L*Real.cos t=(u+v)*Real.sin (δ/2) := by
  exact DiskCovering.N29.Lower.Classification.TriangleRadialAngles.skew_equations δ0 δπ sum base₁ base₂

def RadialSkew (R : Compressed D hb i) : Prop:=∀ j : Fin 15,
  let x:=z D hb i j;let y:=z D hb i (j+1);let L:=length (vsub x y)
  let χ:=left R j (0,0);let ψ:=right R j (0,0);let t:=(χ-ψ)/2;let δ:=advance D hb i j
  t∈Set.Icc (-(Real.pi/2)) (Real.pi/2) ∧
    L*Real.sin t=(length y-length x)*Real.cos (δ/2) ∧ L*Real.cos t=(length x+length y)*Real.sin (δ/2)

theorem radial_skew (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) : RadialSkew R := by
  intro j
  let x:=z D hb i j;let y:=z D hb i (j+1)
  let δ:=advance D hb i j;let χ:=left R j (0,0);let ψ:=right R j (0,0);let L:=length (vsub x y)
  have pos : 0<cross x y:=forward M coarse cap one j
  have xp:=(lengths_pos_of_cross_pos pos).1
  have yp:=(lengths_pos_of_cross_pos pos).2
  have rad:Geometry.Basic.VectorAngle.angle x y=δ:=(ordered M coarse cap one j).2.1
  have δr:=angle_pos_lt_pi_of_cross_pos pos;rw [rad] at δr
  obtain ⟨T,pT⟩:=D.incidences.recurs.original_orientation M
  have sum:χ+ψ+δ=Real.pi:=(measured (R:=R) M coarse cap one T pT j).2.1
  have cosδ:=Geometry.Basic.VectorAngle.gram x y;rw [rad] at cosδ
  have ca:=Geometry.Basic.VectorAngle.gram (vsub y x) (vsub (0,0) x)
  have cb:=Geometry.Basic.VectorAngle.gram (vsub (0,0) y) (vsub x y)
  have da : dot (vsub y x) (vsub (0,0) x)=sqNorm x-dot x y:=by dsimp [dot,sqNorm,vsub];ring
  have db : dot (vsub (0,0) y) (vsub x y)=sqNorm y-dot x y:=by dsimp [dot,sqNorm,vsub];ring
  rw [da,←length_sq,cosδ,length_vsub_swap y x,length_zero_vsub] at ca
  rw [db,←length_sq,cosδ,length_zero_vsub] at cb
  change length x^2-length x*length y*Real.cos δ=L*length x*Real.cos χ at ca
  change length y^2-length x*length y*Real.cos δ=length y*L*Real.cos ψ at cb
  have A : L*Real.cos χ=length x-length y*Real.cos δ:=by apply mul_left_cancel₀ xp.ne';nlinarith only [ca]
  have B : L*Real.cos ψ=length y-length x*Real.cos δ:=by apply mul_left_cancel₀ yp.ne';nlinarith only [cb]
  have law:=skew_equations δr.1 δr.2 sum A B
  have rr : χ∈Set.Icc 0 Real.pi:=angle_mem_Icc _ _
  have tt : ψ∈Set.Icc 0 Real.pi:=angle_mem_Icc _ _
  exact ⟨⟨by linarith only [rr.1,tt.2],by linarith only [rr.2,tt.1]⟩,law⟩
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet
namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed single)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter
open B18.Classification.Eighteen.Chord (neighbor_symm)
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

def adj (H : Observed D Q hb P i R) (a b : Fin 3) := H.site b∈neighbors D.labels.1 (H.site a)
def solos (H : Observed D Q hb P i R) (a : Fin 3) := moment (count H) (single · a)
def backed (H : Observed D Q hb P i R) (a : Fin 3) := moment (count H) (paired · a)

structure Ordered (H : Observed D Q hb P i R) where
  left : Fin 3
  middle : Fin 3
  right : Fin 3
  lm : left≠middle
  lr : left≠right
  mr : middle≠right
  edge1 : adj H left middle
  edge2 : adj H middle right
  runs : solos H left≤solos H right
  triangleOrder : adj H right left → solos H left≤solos H middle ∧ solos H middle≤solos H right

theorem ordered (H : Observed D Q hb P i R) (linked : ∃ a b c : Fin 3,a≠b ∧ a≠c ∧ b≠c ∧
    H.site b∈neighbors D.labels.1 (H.site a) ∧ H.site c∈neighbors D.labels.1 (H.site b)) : Nonempty (Ordered H) := by
  obtain ⟨a,b,c,ab,ac,bc,first,second⟩:=linked
  have ba:adj H b a:=neighbor_symm first
  have cb:adj H c b:=neighbor_symm second
  by_cases close : adj H c a
  · have last:adj H a c:=neighbor_symm close
    have make {u v w:Fin 3} (x:u≠v) (y:u≠w) (z:v≠w) (e:adj H u v) (f:adj H v w)
        (le₁:solos H u≤solos H v) (le₂:solos H v≤solos H w) : Nonempty (Ordered H):=
      ⟨⟨u,v,w,x,y,z,e,f,le₁.trans le₂,fun _=>⟨le₁,le₂⟩⟩⟩
    rcases le_total (solos H a) (solos H b) with x|x
    · rcases le_total (solos H b) (solos H c) with y|y
      · exact make ab ac bc first second x y
      rcases le_total (solos H a) (solos H c) with z|z
      · exact make ac ab bc.symm last cb z y
      · exact make ac.symm bc.symm ab close first z x
    · rcases le_total (solos H a) (solos H c) with y|y
      · exact make ab.symm bc ac ba last x y
      rcases le_total (solos H b) (solos H c) with z|z
      · exact make bc ab.symm ac.symm second close z y
      · exact make bc.symm ac.symm ab.symm cb ba z x
  · rcases le_total (solos H a) (solos H c) with h|h
    · exact ⟨⟨a,b,c,ab,ac,bc,first,second,h,fun e=>(close e).elim⟩⟩
    · exact ⟨⟨c,b,a,bc.symm,ac.symm,ab.symm,cb,ba,h,fun e=>(close (neighbor_symm e)).elim⟩⟩

/-- For either orientation the three names of the price source exhaust the three
actual deep labels. Incidences, solo DSS and paid common sides use these names. -/
theorem full (H : Observed D Q hb P i R) (O : Ordered H) :
    ({H.site O.left,H.site O.middle,H.site O.right}:Finset (Fin n))=deep D Q := by
  have names : ({O.left,O.middle,O.right}:Finset (Fin 3))=Finset.univ:=by
    apply Finset.eq_univ_of_card
    simp [O.lm,O.lr,O.mr]
  rw [←H.labels,←names];simp
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census
