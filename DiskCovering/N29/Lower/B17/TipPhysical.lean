module

public import DiskCovering.N29.Lower.B17.OwnerWinding
public import DiskCovering.N29.Lower.B17.TipChain

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.TipChain
open Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsmul vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Classification.B17Unit22.OrdinaryFoot

noncomputable def scaled {n : Nat} (d : Fin n→Point) (label : Fin 29 ↪ Fin n) (i : Nat) :=
  vsmul (q:ℝ) (d (label (site i)))

structure Ring (w : List Int) (p : Nat→Point) : Prop where
  common : ∀ i : Fin 39, ∃ o, ∀ a∈fs w i.val,sqDist (p a) o≤1
  switches : ∀ j : Fin 17, ∃ Z, sqNorm Z=(q:ℝ)^2 ∧ sqDist (p j.val) Z≤1 ∧ sqDist (p ((j.val+1)%17)) Z≤1
  radial : ∀ j : Fin 17, (351/100:ℝ)≤length (p j.val) ∧ length (p j.val)≤(q:ℝ)
  winding : ∑ j : Fin 17, Geometry.Basic.SignedAngle.value (p j.val) (p ((j.val+1)%17))=2*Real.pi

theorem from_original {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} (w : List Int)
    (freq : Recurs d mark r K) (cover : covers n d r) (cap : r≤(Root.cap:ℝ))
    (H : StrictArcFamily (rimOrder label) d t) (vf : validFaces w=true)
    (real : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) :
    Ring w (scaled d label) := by
  let Q := (q:ℝ)
  have qp : 0<Q := by norm_num [Q,q]
  have radUnit : Q*r≤1 := (mul_le_mul_of_nonneg_left cap qp.le).trans (by norm_num [Q,q,Root.cap])
  have posR : 0≤Q*r := mul_nonneg qp.le cover.1
  have lim := (sq_le_sq₀ posR (by norm_num : (0:ℝ)≤1)).mpr radUnit
  have short {a b : Point} (h : sqDist a b≤r^2) : sqDist (vsmul Q a) (vsmul Q b)≤1 := by
    have eq : sqDist (vsmul Q a) (vsmul Q b)=Q^2*sqDist a b := by dsimp [vsmul,sqDist]; ring
    rw [eq]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (by nlinarith only [lim])
  have norm (v : Point) : sqNorm (vsmul Q v)=Q^2*sqNorm v := by dsimp [sqNorm,vsmul]; ring
  have flip (v z : Point) : sqDist v z=sqDist z v := by dsimp [sqDist]; ring
  obtain ⟨pts,_,_,_,_,_,wall,sites⟩ := realize_original_word_sites freq cover vf H real
  have center (j : Fin 17) : sqNorm (d (label (site j.val)))≤1 := by
    have bound := wall (17+(site j.val).val)
    rw [sites (site j.val)] at bound
    exact bound
  have sw (j : Fin 17) : ∃ Z, sqNorm Z=Q^2 ∧ sqDist (scaled d label j.val) Z≤1 ∧
      sqDist (scaled d label ((j.val+1)%17)) Z≤1 := by
    let z := switchPoint t j
    have contacts := H.closed_arcs.switch_cells j
    have unit : sqNorm z=1 := boundaryPoint_sqNorm _
    refine ⟨vsmul Q z,by rw [norm,unit,mul_one],?_,?_⟩
    · apply short
      rw [flip]
      exact cell_distance_le cover contacts.1
    · apply short
      rw [flip]
      exact cell_distance_le cover contacts.2
  constructor
  · intro j
    obtain ⟨o,ho⟩ := DiskCovering.N29.Lower.B17.B17Unit22.TipArea.face_witness freq cover w real j
    exact ⟨vsmul Q o,fun a ha => short (ho a ha)⟩
  · exact sw
  · intro j
    obtain ⟨Z,z,u,_⟩ := sw j
    have zlen : length Z=Q := (sq_eq_sq₀ (length_nonneg _) qp.le).mp ((length_sq Z).trans z)
    have near : length (vsub Z (scaled d label j.val))≤1 := by
      apply length_le_of_sq_le (by norm_num)
      change sqDist Z (scaled d label j.val)≤1^2
      rw [flip Z]
      simpa using u
    have dist := length_vsub_triangle Z (scaled d label j.val) (0,0)
    have triangle : length Z≤length (vsub Z (scaled d label j.val))+length (scaled d label j.val) := by simpa [vsub] using dist
    rw [zlen] at triangle
    have high : sqNorm (scaled d label j.val)≤Q^2 := by
      change sqNorm (vsmul Q _)≤Q^2
      rw [norm]
      nlinarith only [mul_le_mul_of_nonneg_left (center j) (sq_nonneg Q)]
    constructor
    · norm_num [Q,q] at triangle
      linarith only [triangle,near]
    · exact length_le_of_sq_le qp.le high
  · have h := original_turn cover cap H
    calc
      _ = ∑ i : Fin 17, Geometry.Basic.SignedAngle.value (d (rimOrder label i)) (d (rimOrder label (cycleNext i))) := by
        apply Finset.sum_congr rfl
        intro i _
        have eq := Geometry.Basic.OrthogonalPhase.scale_turn qp (d (rimOrder label i)) (d (rimOrder label (cycleNext i)))
        unfold Geometry.Basic.SignedAngle.turn at eq
        exact (div_left_inj₀ (show 2*Real.pi≠0 by positivity)).mp eq
      _ = _ := h

end DiskCovering.N29.Lower.B17.B17Unit22.TipChain
