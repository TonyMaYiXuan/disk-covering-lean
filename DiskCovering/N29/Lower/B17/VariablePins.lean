module

public import DiskCovering.N29.Lower.B17.VariableRadius
public import DiskCovering.N29.Lower.B17.SecondCycleModel

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius
open Geometry.Basic (length length_vsub_swap length_vsub_triangle vsmul vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle DiskCovering.N29.Lower.B17.B17Unit22.SecondMetric
noncomputable section
structure Original (edges : List (Nat×Nat)) where
  point : Nat→Point
  phase : Nat→ℝ
  winding : DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk.Lift point phase
  rodsOK : ∀ e∈edges,length (vsub (point e.1) (point e.2))≤(upperBound:ℝ)
def place {G : List (Nat×Nat)} (D : Original G) (i : Nat) : Point := vsmul Q (D.point i)
theorem actual {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (valid : validFaces T.word=true) :
    Nonempty (Original (rods faces T.word)) := by
  obtain ⟨p,g,pg,edges,_⟩ := realize_original_word_sites D.incidences.recurs M.covering valid T.arcs T.faces_mem
  obtain ⟨u,hu⟩ := DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk.lift_of_gaps pg
  exact ⟨⟨p,u,hu,fun e em=>(edges e em).trans (by simpa only [Root.cap,upperBound] using cap)⟩⟩

theorem short {G : List (Nat×Nat)} (D : Original G) {s t : Nat} {ps : List Nat} (ok : pathTest G s t ps=true) :
    length (vsub (place D s) (place D t))≤((ps.length-1:Nat):ℝ)*(maxLeg:ℝ) := by
  obtain ⟨first,last,ends⟩ := of_decide_eq_true ok
  apply Geometry.FiniteComplex.FiniteRodArc.list_path_distance _ _ _ _ _ first last
  intro e em
  have d : length (vsub (D.point e.1) (D.point e.2))≤(upperBound:ℝ) := by
    rcases ends e em with l|r
    · exact D.rodsOK e l
    · rw [length_vsub_swap];exact D.rodsOK (e.2,e.1) r
  have same : vsub (place D e.1) (place D e.2)=vsmul Q (vsub (D.point e.1) (D.point e.2)) := by
    apply Prod.ext <;> dsimp [place,vsmul,vsub] <;> ring
  rw [same,similarity_length]
  rw [show (maxLeg:ℝ)=Q*(upperBound:ℝ) by norm_num [maxLeg,outerRadius,Q]]
  exact mul_le_mul_of_nonneg_left d (by norm_num : 0≤Q)

structure Station where
  key : Nat
  reference : Nat
  grade : Nat
  path : List Nat
  allowance : ℚ
  deriving DecidableEq,Inhabited
def anchorTest (G : List (Nat×Nat)) (v : Station) : Bool :=
  if v.grade=0 then decide (v.key=v.reference%17 ∧ v.allowance=0)
  else pathTest G (v.reference%17) v.key v.path && decide (v.path.length-1≤v.grade) &&
    test 0 v.grade (v.path.length-1) v.allowance

theorem station {G : List (Nat×Nat)} (D : Original G) (v : Station) (ok : anchorTest G v=true) :
    (floorRadius v.grade:ℝ)≤length (place D v.key) ∧ ∃ t:ℝ,
    place D v.key=vsmul (length (place D v.key)) (boundaryPoint t) ∧ |t-D.phase v.reference|≤(v.allowance:ℝ) := by
  let a := place D (v.reference%17)
  have point : a=vsmul Q (boundaryPoint (D.phase v.reference)) := by dsimp [a,place];rw [D.winding.point]
  have alen : length a=Q := by rw [point];exact Geometry.CentralPatch.DiskRayCone.length_positive_ray (by norm_num) _
  by_cases outer : v.grade=0
  · simp only [anchorTest,outer] at ok
    obtain ⟨id,fee⟩ := of_decide_eq_true ok
    rw [outer,id,fee];change (floorRadius 0:ℝ)≤length a ∧ _
    refine ⟨by rw [alen];norm_num [floorRadius,outerRadius],D.phase v.reference,?_,by simp⟩
    change a=vsmul (length a) _;rwa [alen]
  · simp only [anchorTest,outer,ite_false] at ok
    obtain ⟨ps,chk⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨path,hops⟩ := Bool.and_eq_true_iff.mp ps
    have rod := short D path
    have legs : ((v.path.length-1:Nat):ℝ)≤(v.grade:ℝ) := by exact_mod_cast (of_decide_eq_true hops)
    have wide : length (vsub a (place D v.key))≤(v.grade:ℝ) := rod.trans <|
      (mul_le_mul_of_nonneg_left (show (maxLeg:ℝ)≤1 by norm_num [maxLeg,outerRadius,upperBound]) (Nat.cast_nonneg _)).trans
      (by simpa using legs)
    have tr : length a≤length (vsub a (place D v.key))+length (place D v.key) := by
      simpa [vsub] using length_vsub_triangle a (place D v.key) (0,0)
    rw [alen] at tr
    have low : (floorRadius v.grade:ℝ)≤length (place D v.key) := by
      simp only [floorRadius,Rat.cast_sub,Rat.cast_natCast,show (outerRadius:ℝ)=Q by norm_num [outerRadius,Q]]
      linarith only [wide,tr]
    have g0 : 0<(floorRadius v.grade:ℝ) := by exact_mod_cast (of_decide_eq_true chk).2.1
    obtain ⟨t,_,pt⟩ := Geometry.Radial.DiskRadialShadow.polar_turn (g0.trans_le low)
    have lowA : (floorRadius 0:ℝ)≤Q := by norm_num [floorRadius,outerRadius]
    obtain ⟨k,extra⟩ := modulo chk lowA low point pt rod
    refine ⟨low,t-k,?_,?_⟩
    · rw [show boundaryPoint (t-(k:ℝ))=boundaryPoint t by
        simpa only [Int.cast_neg,sub_eq_add_neg] using Geometry.Radial.UnitDiskVoronoi.RadialBoundaryAdjacency.boundaryPoint_int_shift t (-k)];exact pt
    · rwa [show t-(k:ℝ)-D.phase v.reference=t-D.phase v.reference-k by ring]
end
end DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius
