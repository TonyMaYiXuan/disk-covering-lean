module

public import DiskCovering.N29.Lower.B17.SecondFrontierData
meta import DiskCovering.N29.Lower.B17.SecondFrontierData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.SecondFrontier
open Geometry.Basic (blend blend_distance_difference length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm sqNorm_nonneg vsmul vsub)
open Geometry.Radial (sqDist_vsmul)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle
open scoped BigOperators

def inner (w : List Int) (a b : Bool) (f : Fin 39) : Prop := f=27 ∧ a=true ∨ f=31 ∧ b=true ∨
  ∃ i : Fin 2,27+i.val∈fs w f.val
def outer (w : List Int) (a b : Bool) (f : Fin 39) : Prop := f=27 ∧ a=false ∨ f=31 ∧ b=false ∨
  ∃ i : Fin 17,i.val∈fs w f.val
instance (w : List Int) (a b : Bool) (f : Fin 39) : Decidable (inner w a b f) := by unfold inner;infer_instance
instance (w : List Int) (a b : Bool) (f : Fin 39) : Decidable (outer w a b f) := by unfold outer;infer_instance
def edges (w : List Int) := decide (∀ a b : Bool,∀ s∈walk a b,
  s.left∈fs w s.inside.val ∧ s.right∈fs w s.inside.val ∧ s.left∈fs w s.outside.val ∧ s.right∈fs w s.outside.val ∧
  inner w a b s.inside ∧ outer w a b s.outside)
def selectedGate (i : Nat) := decide (codeAt i=7 ∨ codeAt i=9)
theorem original_inputs : selected.length=460 ∧ selected.Nodup ∧
  (selected.filter (fun i=>decide (codeAt i=7))).length=416 ∧
  (words.zipIdx.all fun p=>decide ((p.2∈selected) ↔ (DiskCovering.N29.Lower.B17.B17Unit22.ProviderProfile.remaining p.1 p.2 && selectedGate p.2)=true))=true ∧
  (selected.all fun i=> match words[i]? with | none=>false | some w=> edges w && outerWalks w)=true := by native_decide
theorem joins (a b : Bool) : (walk a b).length≥8 ∧ (walk a b).length≤10 ∧
    (walk a b).map Step.right=((walk a b).map Step.left).rotate 1 ∧ ((walk a b).map Step.left).Nodup := by
  cases a <;> cases b <;> native_decide

noncomputable abbrev boundary : ℝ := 2009/800
noncomputable def rho {n : Nat} (d : Fin n→Point) (i : Fin n) := vsmul Q (d i)
def nearest {n : Nat} (d : Fin n→Point) (i : Fin n) (p : Point) := ∀ k,sqDist p (rho d i)≤sqDist p (rho d k)
def witness {n : Nat} (w : List Int) (d : Fin n→Point) (lab : Fin 29 ↪ Fin n) (r : ℝ) (c : Fin 39→Point) :=
  ∀ j : Fin 39,∀ v∈fs w j.val, nearest d (lab (site v)) (c j) ∧ sqDist (c j) (rho d (lab (site v)))≤(Q*r)^2

theorem physical_witnesses {n : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) : ∃ c,witness T.word d T.label r c := by
  have one (j : Fin 39) : ∃ V,∀ v∈fs T.word j.val,nearest d (T.label (site v)) V ∧
      sqDist V (rho d (T.label (site v)))≤(Q*r)^2 := by
    obtain ⟨_,u,unit,cell⟩ := D.incidences.recurs.face_incidences (T.faces_mem j)
    refine ⟨vsmul Q u,?_⟩
    intro v mem
    have vp : T.label (site v)∈labelledTriangle T.label (fs T.word j.val) :=
      Finset.mem_image.mpr ⟨v,List.mem_toFinset.mpr mem,rfl⟩
    have raw : VoronoiCell d (T.label (site v)) u := ⟨unit,cell _ vp⟩
    constructor
    · intro k;dsimp only [rho];rw [sqDist_vsmul,sqDist_vsmul]
      exact mul_le_mul_of_nonneg_left (raw.2 k) (sq_nonneg _)
    · dsimp only [rho];rw [sqDist_vsmul,mul_pow]
      exact mul_le_mul_of_nonneg_left (cell_distance_le L.covering raw) (sq_nonneg _)
  choose c fact using one;exact ⟨c,fact⟩

theorem close {x y : Point} {z : ℝ} (zr : z<1) (z0 : 0≤z) (d : sqDist x y≤z^2) :
    length x-length y<1 := by
  have n := length_le_of_sq_le (p:=vsub x y) z0 d
  have t : length x≤length (vsub x y)+length y := by simpa [vsub] using length_vsub_triangle x y (0,0)
  linarith only [n,t,zr]

theorem segment {n : Nat} {d : Fin n→Point} {u v : Point} {radius r : ℝ} (pos : 0≤radius)
    (lo : length u≤radius) (hi : radius≤length v) (i k : Fin n)
    (hu : ∀ z∈[i,k],nearest d z u ∧ sqDist u (rho d z)≤r^2)
    (hv : ∀ z∈[i,k],nearest d z v ∧ sqDist v (rho d z)≤r^2) :
    ∃ t∈Set.Icc (0:ℝ) 1, let x := blend t v u
      length x=radius ∧ sqDist x (rho d i)=sqDist x (rho d k) ∧
      ∀ z∈[i,k],nearest d z x ∧ sqDist x (rho d z)≤r^2 := by
  have cont : Continuous (fun t : ℝ=>sqNorm (blend t v u)) := by fun_prop [blend,sqNorm]
  have at0 : sqNorm (blend 0 v u)≤radius^2 := by
    simpa [blend,←length_sq] using (sq_le_sq₀ (length_nonneg _) pos).mpr lo
  have at1 : radius^2≤sqNorm (blend 1 v u) := by
    simpa [blend,←length_sq] using (sq_le_sq₀ pos (length_nonneg _)).mpr hi
  obtain ⟨t,ht,tt⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) cont.continuousOn ⟨at0,at1⟩
  let x := blend t v u
  have on : length x=radius := (sq_eq_sq₀ (length_nonneg _) pos).mp ((length_sq _).trans tt)
  have all (j : Fin n) (m : j∈[i,k]) : nearest d j x ∧ sqDist x (rho d j)≤r^2 := by
    have a := hu j m
    have b := hv j m
    constructor
    · intro z
      have h := blend_distance_difference t v u (rho d j) (rho d z)
      have A := mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr (b.1 z))
      have B := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (sub_nonpos.mpr (a.1 z))
      change sqDist (blend t v u) _ ≤ _;linarith only [h,A,B]
    · have cb : sqDist x (rho d j)=t*sqDist v (rho d j)+(1-t)*sqDist u (rho d j)-t*(1-t)*sqDist u v := by
        dsimp [x,blend,sqDist];ring
      have av := mul_le_mul_of_nonneg_left a.2 (sub_nonneg.mpr ht.2)
      have bv := mul_le_mul_of_nonneg_left b.2 ht.1
      have non := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sqNorm_nonneg (vsub u v))
      change 0≤t*(1-t)*sqDist u v at non
      linarith only [av,bv,cb,non]
  exact ⟨t,ht,on,le_antisymm ((all i (by simp)).1 k) ((all k (by simp)).1 i),all⟩

end DiskCovering.N29.Lower.B17.B17Unit22.SecondFrontier
