module

public import DiskCovering.N29.Lower.B16.FivePatch
public import DiskCovering.N29.Lower.B15.ClusterEdges
public import DiskCovering.N29.Lower.Classification.FiveScalarCharge

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.FiveLink
open B17Unit22.FanTriangle DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FivePrice
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {z : Fin n}

theorem corner_data (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    {g : Finset (Fin n)} (mem : g∈D.labels.1) {i j k : Fin n} (hi : i∈g) (hj : j∈g) (hk : k∈g)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    let θ := DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g i
    θ∈Set.Icc 0 Real.pi ∧ ∃ R : ℝ,0≤R ∧ R≤1 ∧
      sqDist (p d j) (p d k)=4*R^2*(Real.sin θ)^2 ∧ area T d g≤R^2*DiskCovering.N29.Lower.Classification.FivePrice.f θ := by
  have geom := B17Unit22.FanTriangle.actual M D.incidences.recurs cap mem hi hj hk ij ik jk
  have ang := B15.Classification.AnnularPrice.Cluster.angle_original M mem hi hj hk ij ik jk
  have same := B15.Classification.AnnularPrice.Cluster.pos_three mem hi hj hk ij ik jk
  have ar : area T d g=Geometry.Wheel.WheelTriangleGeometry.triangleArea (p d i) (p d j) (p d k) := by
    rw [←same]; exact area_three T pos (same.symm ▸ mem)
  obtain ⟨R,lo,up,side,body⟩ := B17Unit22.FanOuter.apex_bound geom
  change DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g i∈Set.Icc 0 Real.pi ∧ _
  rw [←ang]
  refine ⟨Geometry.Basic.VectorAngle.angle_mem_Icc _ _,R,lo,up,side,?_⟩
  rw [ar]
  simpa only [p,DiskCovering.N29.Lower.Classification.FivePrice.f,add_comm] using body

theorem edge_diff (J : Ordered D.labels.1 z) (i : Fin 5) :
    z≠J.label i ∧ z≠J.label (i+1) ∧ J.label i≠J.label (i+1) := by
  have nz (k : Fin 5) : z≠J.label k := fun eq => DiskCovering.N29.Lower.Classification.Eighteen.not_self _ _ (eq.symm ▸ J.adjacent k)
  exact ⟨nz _,nz _,J.label.injective.ne ((by decide : ∀ a : Fin 5,a≠a+1) i)⟩

theorem single_paid (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (J : Ordered D.labels.1 z) (i : Fin 5) :
    area T d (starFace J i)+(rate:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (starFace J i) z≤(single:ℝ) := by
  have dif := edge_diff J i
  obtain ⟨ang,R,l,u,side,pay⟩ := corner_data M cap T pos (g:=starFace J i) (J.face i)
    (by simp [starFace]) (by simp [starFace,edge]) (by simp [starFace,edge]) dif.1 dif.2.1 dif.2.2
  exact DiskCovering.N29.Lower.Classification.FivePrice.single_chart ⟨ang,R,l,u,side,pay⟩

theorem pair_paid (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (J : Ordered D.labels.1 z)
    (i : Fin 5) {g : Finset (Fin n)} (op : Opposite (Q:=Q) J i g) :
    area T d (starFace J i)+area T d g+(rate:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (starFace J i) z≤(pair:ℝ) := by
  let θ := DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (starFace J i) z
  let j := J.label i
  let k := J.label (i+1)
  have dif := edge_diff J i
  obtain ⟨ang,R,R₀,R₁,side,pay⟩ := corner_data M cap T pos (g:=starFace J i) (J.face i)
    (by simp [starFace]) (by simp [starFace,edge]) (by simp [starFace,edge]) dif.1 dif.2.1 dif.2.2
  have star : DiskCovering.N29.Lower.Classification.FivePrice.Apex θ (area T d (starFace J i)) (sqDist (p d j) (p d k)) := ⟨ang,R,R₀,R₁,side,pay⟩
  have gm := (Finset.mem_filter.mp op.1).1
  have outside : ¬g⊆edge J i := fun h => by
    have card := Finset.card_le_card h
    rw [(D.incidences.faces g gm).1,edge_card] at card
    omega
  obtain ⟨x,xm,xe⟩ := Finset.not_subset.mp outside
  have xj : x≠j := by intro eq; apply xe; rw [eq]; exact Finset.mem_insert_self _ _
  have xk : x≠k := by intro eq; apply xe; rw [eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have jm : j∈g := op.2.1 (Finset.mem_insert_self _ _)
  have km : k∈g := op.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨γ,T',t₀,t₁,eq,other⟩ := corner_data M cap T pos gm xm jm km xj xk dif.2.2
  exact DiskCovering.N29.Lower.Classification.FivePrice.paired_chart star ⟨γ,T',t₀,t₁,eq,other⟩ (DiskCovering.N29.Lower.Classification.OriginalArea.absolute_cap T pos M cap gm)

end
end DiskCovering.N29.Lower.Classification.FiveLink
