module

public import DiskCovering.N29.Lower.B17.VariableExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.FarCycle
open Geometry.Basic (length length_vsub_swap vsmul vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle DiskCovering.N29.Lower.B17.B17Unit22.SecondMetric DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius
noncomputable section
structure Model (G : List (Nat×Nat)) (far : Nat) extends Original G where
  radius : (floorRadius 3:ℝ)≤length (place toOriginal far)

def checkPin (G : List (Nat×Nat)) (far : Nat) (v : Station) := if v.key=far then
  decide (v.grade=3) && pathTest G (v.reference%17) v.key v.path && DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.test 0 v.grade (v.path.length-1) v.allowance
  else anchorTest G v

theorem phase {G : List (Nat×Nat)} {far : Nat} (M : Model G far) (v : Station) (ok : checkPin G far v=true) :
    (floorRadius v.grade:ℝ)≤length (place M.toOriginal v.key) ∧ ∃ t:ℝ,
    place M.toOriginal v.key=vsmul (length (place M.toOriginal v.key)) (boundaryPoint t) ∧ |t-M.phase v.reference|≤(v.allowance:ℝ) := by
  by_cases changes : v.key=far
  · rw [checkPin,ite_eq_left changes] at ok
    obtain ⟨initial,ticket⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨grade,route⟩ := Bool.and_eq_true_iff.mp initial
    have low : (floorRadius v.grade:ℝ)≤length (place M.toOriginal v.key) := by
      rw [of_decide_eq_true grade,changes];exact M.radius
    have g0 : 0<(floorRadius v.grade:ℝ) := by exact_mod_cast (of_decide_eq_true ticket).2.1
    have anchored : place M.toOriginal (v.reference%17)=vsmul Q (boundaryPoint (M.phase v.reference)) := by
      unfold place;rw [M.winding.point]
    obtain ⟨t,_,pt⟩ := Geometry.Radial.DiskRadialShadow.polar_turn (g0.trans_le low)
    obtain ⟨k,extra⟩ := modulo ticket (show (floorRadius 0:ℝ)≤Q by norm_num [floorRadius,outerRadius]) low
      anchored pt (short M.toOriginal route)
    refine ⟨low,t-k,?_,?_⟩
    · rw [show boundaryPoint (t-(k:ℝ))=boundaryPoint t by
        simpa only [Int.cast_neg,sub_eq_add_neg] using Geometry.Radial.UnitDiskVoronoi.RadialBoundaryAdjacency.boundaryPoint_int_shift t (-k)];exact pt
    · rwa [show t-(k:ℝ)-M.phase v.reference=t-M.phase v.reference-k by ring]
  · exact station M.toOriginal v (by simpa only [checkPin,changes,ite_false] using ok)

theorem actual {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (valid : validFaces T.word=true)
    (f : Fin 2) (far : A≤length (pairAt d T.label f)) :
    Nonempty (Model (rods faces T.word) (44+f.val)) := by
  obtain ⟨p,g,pg,edges,l44,l45,_⟩ := realize_original_word_sites D.incidences.recurs L.covering valid T.arcs T.faces_mem
  obtain ⟨u,hu⟩ := DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk.lift_of_gaps pg
  let Z : Original (rods faces T.word) := ⟨p,u,hu,fun e em=>(edges e em).trans (by simpa only [Root.cap,upperBound] using cap)⟩
  refine ⟨⟨Z,?_⟩⟩
  have eq : place Z (44+f.val)=pairAt d T.label f := by
    fin_cases f
    · exact congrArg (vsmul Q) l44
    · exact congrArg (vsmul Q) l45
  rw [eq]
  norm_num [floorRadius,outerRadius,A] at far ⊢
  linarith only [far]

theorem restrict {w : List Int} {f : Family} (M : Model (rods faces w) f.original) (topology : supports w f=true) :
    Nonempty (Model f.legs f.original) := by
  have rods (e : Nat×Nat) (m : e∈f.legs) : length (vsub (M.point e.1) (M.point e.2))≤(upperBound:ℝ) := by
    rcases of_decide_eq_true topology e m with direct|reverse
    · exact M.rodsOK e direct
    · rw [length_vsub_swap];exact M.rodsOK (e.2,e.1) reverse
  exact ⟨⟨⟨M.point,M.phase,M.winding,rods⟩,M.radius⟩⟩
end
end DiskCovering.N29.Lower.B17.B17Unit22.FarCycle
