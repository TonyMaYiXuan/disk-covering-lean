module

public import DiskCovering.N29.Lower.Classification.PhysicalDiagram
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar
public import DiskCovering.Geometry.Basic.TriangleChordAngles
public import Mathlib.Topology.Sequences

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.OriginalAngles
open Geometry.Basic (dot length sqDist_pos sqNorm)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Set Filter Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.Basic.VectorAngle
open scoped Classical BigOperators Topology
noncomputable section

variable {n : ℕ}

def corner (d : Fin n→Point) (f : Finset (Fin n)) (z : Fin n) : ℝ :=
  if h : (f.erase z).card=2 then
    let o := (f.erase z).orderEmbOfFin h
    angle (Geometry.Basic.vsub (d (o 0)) (d z)) (Geometry.Basic.vsub (d (o 1)) (d z))
  else 0

theorem corner_three (d : Fin n→Point) {z a b : Fin n} (za : z≠a) (zb : z≠b) (ab : a≠b) :
    corner d {z,a,b} z=angle (Geometry.Basic.vsub (d a) (d z)) (Geometry.Basic.vsub (d b) (d z)) := by
  let f : Finset (Fin n) := {z,a,b}
  have rm : f.erase z={a,b} := by simp [f,za,zb]
  have h : (f.erase z).card=2 := by rw [rm,Finset.card_pair ab]
  let o := (f.erase z).orderEmbOfFin h
  have actual (k : Fin 2) : o k=a ∨ o k=b := by
    have mem : o k ∈ f.erase z := (f.erase z).orderEmbOfFin_mem h k
    rw [rm] at mem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using mem
  have diff := o.injective.ne (by decide : (0:Fin 2)≠1)
  change corner d f z=_
  rw [corner,dite_eq_left h]
  change angle (Geometry.Basic.vsub (d (o 0)) (d z)) (Geometry.Basic.vsub (d (o 1)) (d z))=_
  rcases actual 0 with h0|h0 <;> rcases actual 1 with h1|h1
  · exact (diff (h0.trans h1.symm)).elim
  · rw [h0,h1]
  · rw [h0,h1,angle_symm]
  · exact (diff (h0.trans h1.symm)).elim

theorem normalized_corner {e : Fin n→Point} {z : Fin n} (f : IncidentFace e z) :
    corner e f.val.val z=faceAngle f := by
  have h : (f.val.val.erase z).card = 2 := other_card f
  rw [corner,dite_eq_left h]
  rfl

private theorem cont_corner {d : Fin n→Point} (inj : Function.Injective d) (f : Finset (Fin n)) (z : Fin n) :
    ContinuousAt (fun e => corner e f z) d := by
  unfold corner
  split
  · rename_i sz
    let o := (f.erase z).orderEmbOfFin sz
    have nz (k : Fin 2) : length (Geometry.Basic.vsub (d (o k)) (d z))≠0 := by
      have ne := (Finset.mem_erase.mp ((f.erase z).orderEmbOfFin_mem sz k)).1
      exact ne_of_gt (Real.sqrt_pos.mpr (sqDist_pos (inj.ne ne)))
    dsimp only [angle]
    apply Real.continuous_arccos.continuousAt.comp
    apply ContinuousAt.div
    · unfold dot Geometry.Basic.vsub; fun_prop
    · unfold length sqNorm Geometry.Basic.vsub; fun_prop
    · exact mul_ne_zero (nz 0) (nz 1)
  · exact continuousAt_const

/-- Exact 2π at each real interior site of the original weak disk.
The angle function uses the two surviving labels of each accepted face;
continuity is used solely where the original sites are distinct. -/
theorem star {m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (M : CappedMinimum m n r d) (z : Fin n) (hz : z∉positiveOwners d) :
    ∑ f∈D.labels.1.filter (fun f => z∈f),corner d f z=2*Real.pi := by
  let F := D.labels.1.filter (fun f => z∈f)
  let S := fun e : Fin n→Point => ∑ f∈F,corner e f z
  have norm {e : Fin n→Point} {ρ : ℝ} (hn : Geometry.Radial.RadialNormalization.NormalizedCover e ρ)
      (hF : voronoiFaces e=D.labels.1) (inside : z∉unitBoundaryCells e) : S e=2*Real.pi := by
    let E : IncidentFace e z ≃ ↥F := {
      toFun := fun f => ⟨f.val.val,Finset.mem_filter.mpr ⟨hF ▸ f.val.property,f.property⟩⟩
      invFun := fun f => ⟨⟨f.val,hF.symm ▸ (Finset.mem_filter.mp f.property).1⟩,(Finset.mem_filter.mp f.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    calc
      S e = ∑ f : ↥F,corner e f.val z := (Finset.sum_coe_sort F (fun f => corner e f z)).symm
      _ = ∑ t : IncidentFace e z,corner e (E t).val z := (E.sum_comp _).symm
      _ = ∑ t : IncidentFace e z,faceAngle t := Finset.sum_congr rfl (fun t _ => normalized_corner t)
      _ = _ := Geometry.UnitDiskVoronoi.VoronoiPositiveStar.angle_sum_eq_two_pi hn inside
  let Z : Set (Fin n→Point) := {e | S e=2*Real.pi}
  have hd : d∈closure Z := D.incidences.recurs.at_original isClosed_closure (by
    intro e C ε ha _ hf _
    exact subset_closure (norm ha.normalized hf (by simpa only [ha.boundary_labels] using hz) : e∈Z))
  obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp hd
  have cont (G : FaceSet n) : ContinuousAt (fun e => ∑ f∈G,corner e f z) d := by
    induction G using Finset.induction_on with
    | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : Fin n→Point => (0:ℝ)) d)
    | @insert f G h ih =>
        simp only [Finset.sum_insert h]
        exact (cont_corner M.distinct f z).add ih
  have lim' : Tendsto (fun k => S (u k)) atTop (𝓝 (S d)) := (cont F).tendsto.comp lim
  have C : (fun k => S (u k))=fun _ : ℕ => 2*Real.pi := funext hu
  rw [C] at lim'
  exact tendsto_nhds_unique lim' tendsto_const_nhds

theorem face {m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (M : CappedMinimum m n r d) {f : Finset (Fin n)} (hf : f∈D.labels.1) :
    ∑ z∈f,corner d f z=Real.pi := by
  obtain ⟨a,b,c,ab,ac,bc,labels⟩ := Finset.card_eq_three.mp (D.incidences.faces f hf).1
  subst f
  obtain ⟨_,_,_,_,_,_,nz⟩ := D.incidences.recurs.physical_triangle M hf
    (i:=a) (j:=b) (k:=c) (by simp) (by simp) (by simp) ab ac bc
  have cyc (i j k : Fin n) : ({i,j,k}:Finset (Fin n))={j,k,i} := by ext u; simp; tauto
  have B := corner_three d bc ab.symm ac.symm
  have C := corner_three d ac.symm bc.symm ab
  rw [←cyc a b c] at B
  rw [cyc c a b] at C
  simp only [Finset.sum_insert (show a∉({b,c}:Finset (Fin n)) by simp [ab,ac]),
    Finset.sum_insert (show b∉({c}:Finset (Fin n)) by simp [bc]),Finset.sum_singleton,
    corner_three d ab ac bc,B,C,←add_assoc]
  exact Geometry.Basic.TriangleChordAngles.triangle_angle_sum nz

end
end DiskCovering.N29.Lower.Classification.OriginalAngles
