module

public import DiskCovering.N29.Lower.Classification.ShellCount
public import DiskCovering.N29.Lower.Classification.TenInnerObstruction

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (length_vsub_swap length_vsub_triangle)
open scoped Classical
noncomputable section

/-- A physical weak edge from a block vertex to a positive owner has a
single original face witness. The owner's distance from the origin and
these two actual rods force the vertex above the radial shell threshold. -/
theorem Autonomous.shell_subset_radial {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {Q : Finset (Fin n)} {D : PhysicalDiagram d mark r} (A : Autonomous d mark r D.labels Q)
    (hc : DiskCovering.covers n d r) (owners : NineDisk.touches d r = positiveOwners d) :
    ownerShell Q (positiveOwners d) (diskEdges D.labels.1) ⊆ TenInnerRadial.shells d r := by
  classical
  intro i hi
  obtain ⟨hiQ,j,hj,he⟩ := Finset.mem_filter.mp hi
  obtain ⟨f,hf,hif⟩ := Finset.mem_biUnion.mp he
  have hsub := (Finset.mem_powersetCard.mp hif).1
  have hm : i ∈ f := hsub (by simp)
  have hn : j ∈ f := hsub (by simp)
  obtain ⟨w,_,hw⟩ := D.face_rods hc hf
  have hiw := Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le hc.1 (hw i hm).1
  have hjw := Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le hc.1 (hw j hn).1
  have hfar := NineDisk.far hc.1 j (owners ▸ hj)
  have ha := length_vsub_triangle (d j) w (d i)
  rw [length_vsub_swap w (d i)] at ha
  have hb := length_vsub_triangle (d j) (d i) (0,0)
  rw [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero, Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] at hb
  exact Finset.mem_filter.mpr ⟨NineDisk.mem_others.mpr (by
    rw [owners]; exact Finset.disjoint_left.mp A.nonowners hiQ),by linarith⟩

/-- In both top count layers all ten nonowners are the original block.
The graph-defined shell is the same physical set as the eight radial
guard disks; equality is obtained after proving both counts. -/
theorem Autonomous.highest_identity {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {Q : Finset (Fin n)} {D : PhysicalDiagram d mark r} (A : Autonomous d mark r D.labels Q)
    (W : CountWindow d r) (hc : DiskCovering.covers n d r) (hu : r ≤ (Root.cap:ℝ))
    (high : (n=28 ∧ (positiveOwners d).card=18) ∨ (n=29 ∧ (positiveOwners d).card=19)) :
    Q=NineDisk.others d r ∧
    ownerShell Q (positiveOwners d) (diskEdges D.labels.1)=TenInnerRadial.shells d r ∧
    (TenInnerRadial.shells d r).card=8 ∧ (TenInnerRadial.deeps d r).card=2 := by
  obtain ⟨ho,hi,hs,hd⟩ := TenInnerRadial.highest_eight W hc (cover_radius_pos hc) hu high
  have sub : Q ⊆ NineDisk.others d r := by
    intro i hx
    apply NineDisk.mem_others.mpr
    rw [ho]
    exact Finset.disjoint_left.mp A.nonowners hx
  refine ⟨Finset.eq_of_subset_of_card_le sub (hi ▸ A.ten),?_,hs,hd⟩
  exact Finset.eq_of_subset_of_card_le (A.shell_subset_radial hc ho) (by rw [hs]; exact A.eight)

theorem exclude_28_18 {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {Q : Finset (Fin n)} {D : PhysicalDiagram d mark r} (A : Autonomous d mark r D.labels Q)
    (W : CountWindow d r) (hc : DiskCovering.covers n d r) (hu : r ≤ (Root.cap:ℝ))
    (hn : n=28) (hb : (positiveOwners d).card=18) : False := by
  obtain ⟨_,hset,hsize,_⟩ := A.highest_identity W hc hu (Or.inl ⟨hn,hb⟩)
  have ht := A.ten
  have h9 := (A.shell_counts hu (by omega)).2 (by omega)
  rw [hset,hsize] at h9
  omega

end
end DiskCovering.N29.Lower.Classification
