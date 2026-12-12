module

public import DiskCovering.N29.Lower.Residual.FaceRods
public import DiskCovering.N29.Lower.Residual.Twelve.Chord

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular
open DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular (FaceRods face_data)
open DiskCovering.N29.Lower.Residual.Receiver (Row edges)
open Bridge.Receiver.BridgeLeaf (Slot ownerAt)
open Geometry.Basic (length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {A : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9}

def chordFace (P : ShellPatch (positiveOwners d) Q A.labels.1) (hs : P.size=9) (i : S) :
    Finset (Fin n) := {patchSite P hs i,patchSite P hs (i+1),patchSite P hs (i+2)}
def fanFace (P : ShellPatch (positiveOwners d) Q A.labels.1) (hs : P.size=9) (z : Fin n) (i : S) :
    Finset (Fin n) := {z,patchSite P hs i,patchSite P hs (i+1)}

private theorem pair_data {f : Finset (Fin n)} (hc : covers n d r) (hf : f∈A.labels.1)
    {i j : Fin n} (hi : i∈f) (hj : j∈f) : sqDist (d i) (d j)≤(2*r)^2 := by
  obtain ⟨w,_,rods,_⟩ := face_data hc hf
  have x := length_le_radius_of_sqDist_le hc.1 (rods i hi)
  have y := length_le_radius_of_sqDist_le hc.1 (rods j hj)
  have tri := length_vsub_triangle (d i) w (d j)
  rw [length_vsub_swap w (d j)] at tri
  change sqNorm (vsub (d i) (d j))≤_
  rw [←length_sq]
  exact pow_le_pow_left₀ (length_nonneg _) (by linarith only [tri,x,y]) 2

/-- The input shape of the 9 SSS and 63 DSS source cases in
short_shell_patches.patch_geometry. In a fan a price may select any
subset of its specified five shell marks. Each supported patch face
comes with the exact two signed equal-radius equations used by the price. -/
def CoreRods (A : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (f : Finset (Fin n)) (w : Point) :=
  f∈onBlock A.labels.1 Q ∧ FaceRods d r f w

def PatchGeometry (P : ShellPatch (positiveOwners d) Q A.labels.1) (hs : P.size=9) : Prop :=
  (∃ i : S,∃ w,CoreRods A Q (chordFace P hs i) w ∧
    ∀ a∈chordFace P hs i,∀ b∈chordFace P hs i,sqDist (d a) (d b)≤(2*r)^2) ∨
  (∃ H : Patch P hs,∀ m : Finset S,m⊆H.mask →
    (∀ i∈m,sqDist (d H.site) (d (patchSite P hs i))≤(2*r)^2) ∧
    ∃ w : S→Point,∀ i∈m,i+1∈m → CoreRods A Q (fanFace P hs H.site i) (w i))

theorem patch_geometry (hc : covers n d r) (which : EarFace P hs ∨ Nonempty (Patch P hs)) :
    PatchGeometry P hs := by
  rcases which with ⟨i,src⟩|⟨fan⟩
  · have hf : chordFace P hs i∈A.labels.1 := (Finset.mem_filter.mp src).1
    obtain ⟨w,h⟩ := face_data hc hf
    exact Or.inl ⟨i,w,⟨src,h⟩,fun a ha b hb => pair_data hc hf ha hb⟩
  · obtain ⟨fan⟩ := fan
    refine Or.inr ⟨fan,fun m sub => ⟨fun i hi => ?_,?_⟩⟩
    · have bound := edge_length A hc (mem_neighbors.mpr (fan.edges i (sub hi)))
      change sqNorm (vsub (d fan.site) (d (patchSite P hs i)))≤_
      rw [←length_sq]
      exact pow_le_pow_left₀ (length_nonneg _) bound 2
    · have pick (i : S) : ∃ w,i∈m → i+1∈m → CoreRods A Q (fanFace P hs fan.site i) w := by
        by_cases yes : i∈m ∧ i+1∈m
        · have hf := (Finset.mem_filter.mp (fan.faces i (sub yes.1) (sub yes.2))).1
          obtain ⟨w,p⟩ := face_data hc hf
          exact ⟨w,fun _ _ => ⟨fan.faces i (sub yes.1) (sub yes.2),p⟩⟩
        · exact ⟨(0,0),fun u v => (yes ⟨u,v⟩).elim⟩
      choose w hw using pick
      exact ⟨w,hw⟩

/-- The same original disk supplies all 26 annular vertex triples, the
34 center-to-handover inequalities with equal circumdistances, and a
single realization of the selected deep/diagonal patch. -/
def Measured (Y : Worded A Q hb P hs) : Prop :=
  (∃ w : Row→Point,∀ j,FaceRods d r ((vertices Y.frame j).image Y.geom.l) (w j)) ∧
  (∀ i : Slot,let p := switchPoint A.turns (finCongr hb.symm i)
    sqNorm p=1 ∧ sqDist p (d (ownerAt A hb i))≤r^2 ∧
    sqDist p (d (ownerAt A hb i))=sqDist p (d (ownerAt A hb (i+1)))) ∧ PatchGeometry P hs

theorem measured (Y : Worded A Q hb P hs) (hc : covers n d r)
    (which : EarFace P hs ∨ Nonempty (Patch P hs)) : Measured Y := by
  have get (j : Row) := face_data hc (Y.geom.faces _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  choose w hw using get
  refine ⟨⟨w,hw⟩,fun i => ?_,patch_geometry hc which⟩
  obtain ⟨one,eq,cap⟩ := A.arcs.closed_arcs.switch_incidence hc (finCongr hb.symm i)
  rw [Bridge.Receiver.BridgeLeaf.Window.castNext hb.symm] at eq
  exact ⟨one,cap,eq⟩

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular
