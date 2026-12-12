module

public import DiskCovering.N30.Lower.Classification.TwoFanTours
public import DiskCovering.N30.Lower.Classification.TwoFan.OneEar
public import DiskCovering.N30.Lower.Classification.EightRimAngles
public import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive
meta import DiskCovering.N30.Lower.Classification.TwoFanTours
meta import DiskCovering.N30.Lower.Classification.TwoFan.OneEar
meta import DiskCovering.N30.Lower.Classification.EightRimAngles
meta import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanProjection
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover radialProjectionAt radialProjectionAt_nonexpansive radialProjectionAt_ray sqDist_swap sqDist_vsmul)
open DiskCovering.Geometry.Basic (length length_nonneg sqNorm vsmul)

open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.Classification.TwoFanTours DiskCovering.N30.Lower.Classification.PhysicalRim DiskCovering.Geometry.Wheel.PolarChordDistance TwoFan.Prices
open Energy.Graph.Exact.CyclicAngleTransport
open scoped BigOperators
noncomputable section

def wall : ℝ := 1-2*upperRadius

private theorem wall_pos : 0<wall := by norm_num [wall,upperRadius,upperRadiusQ]

def project (p : Point) : Point := vsmul (1/wall) (radialProjectionAt wall p)

theorem projected_rod {p q : Point} {r : ℝ} (hr : 0≤r) (hU : r≤upperRadius)
    (h : sqDist p q≤r^2) : sqDist (project p) (project q)≤(budget:ℝ) := by
  rw [project,project,sqDist_vsmul]
  have H := (radialProjectionAt_nonexpansive wall_pos p q).trans
    (h.trans (pow_le_pow_left₀ hr hU 2))
  exact (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans
    (by norm_num [wall,budget,upperRadius,upperRadiusQ])

theorem project_phase {p : Point} {φ : ℝ} (h : p=polarPoint (length p) φ)
    (hp : wall≤length p) : project p=circle φ := by
  have hrep : p=vsmul (length p) (circle φ) := h
  have hunit : sqNorm (circle φ)=1 := Real.cos_sq_add_sin_sq φ
  change vsmul (1/wall) (radialProjectionAt wall p)=circle φ
  rw [hrep,radialProjectionAt_ray wall_pos hp hunit]
  ext <;> simp [vsmul] <;> field_simp [wall_pos.ne']

private theorem prefix_as_sum (g : Fin 9 → ℝ) (i : Fin 9) :
    anglePrefix g i=∑ j : Fin 9, if j.val < i.val then g j else 0 := by
  unfold anglePrefix Exact.Interval.GapAngleBox.segmentSumR
  change (∑ j : Fin 9, if 0≤j.val ∧ j.val < i.val then g j else 0) = _
  simp

theorem prefix_step (g : Fin 9 → ℝ) (i : Fin 8) :
    anglePrefix g i.succ = anglePrefix g i.castSucc + g i.castSucc := by
  rw [prefix_as_sum,prefix_as_sum]
  calc
    _ = ∑ j : Fin 9, ((if j.val < i.castSucc.val then g j else 0) +
        if j=i.castSucc then g j else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      change (if j.val < i.val + 1 then g j else 0) =
        (if j.val < i.val then g j else 0) + (if j = i.castSucc then g j else 0)
      by_cases h : j.val < i.val
      · have lt : j.val < i.val + 1 := by omega
        have ne : j ≠ i.castSucc := fun e =>
          (Nat.ne_of_lt h) (congrArg (fun k : Fin 9 => k.val) e)
        simp only [ite_eq_left h, ite_eq_left lt, ite_eq_right ne, add_zero]
      · by_cases e : j = i.castSucc
        · subst j
          simp
        · have hne : j.val ≠ i.val := fun he => e (Fin.ext he)
          have ge : ¬j.val < i.val + 1 := by omega
          simp only [ite_eq_right h, ite_eq_right e, ite_eq_right ge, add_zero]
    _ = _ := by simp [Finset.sum_add_distrib]

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} {Q : Finset (Fin D.m)}
variable (P : Data D.center Q) (hk : P.size=9) (b : Fin P.size)

def raw (i : Fin 9) := carrier P (index hk b i)
def gap (i : Fin 9) := DiskCovering.Geometry.Basic.SignedAngle.value (raw P hk b i) (raw P hk b (finRotate 9 i))

theorem angle_cap (hU : D.rho<upperRadius) (i : Fin P.size) :
    |DiskCovering.Geometry.Basic.SignedAngle.value (carrier P i) (carrier P (finRotate P.size i))| ≤ (cap:ℝ) := by
  let p:=carrier P i
  let q:=carrier P (finRotate P.size i)
  have hp : wall≤length p := by linarith only [carrier_radius D P i,hU,show wall=1-2*upperRadius from rfl]
  have hq : wall≤length q := by linarith only [carrier_radius D P (finRotate P.size i),hU,show wall=1-2*upperRadius from rfl]
  have hd := (DiskCovering.N30.Lower.Classification.EightRim.chord (q:=q) (wall_pos.trans_le hp)).trans (carrier_step D P i)
  change |DiskCovering.Geometry.Basic.SignedAngle.value p q| ≤ (cap:ℝ)
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_value]
  by_contra! hn
  have hnum : Exact.Interval.RationalTrig.checkSinRadian (397/1000) (38665/100000) 1 = true := by native_decide
  have hs := (Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ hnum).1
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at hs
  have hang : (397/1000 : ℝ)≤DiskCovering.Geometry.Basic.VectorAngle.angle p q/2 := by norm_num [cap] at hn; linarith
  have hmon := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2)≤(397/1000:ℝ) by linarith [Real.pi_pos])
    (show DiskCovering.Geometry.Basic.VectorAngle.angle p q/2≤Real.pi/2 by linarith [(DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc p q).2]) hang
  have hprod := mul_le_mul (show 2*wall≤length p+length q by linarith)
    (hs.trans hmon) (by norm_num) (add_nonneg (length_nonneg p) (length_nonneg q))
  have strict : 2*upperRadius < 2*wall*(38665/100000) := by norm_num [wall,upperRadius,upperRadiusQ]
  linarith only [hU,hd,hprod,strict]

theorem raw_phases (hU : D.rho<upperRadius) : ∃ φ : ℝ, ∀ i,
    raw P hk b i = polarPoint (length (raw P hk b i)) (φ+anglePrefix (gap P hk b) i) := by
  have hf (i) : wall≤length (raw P hk b i) := by
    dsimp only [raw,wall]
    linarith only [carrier_radius D P (index hk b i),hU]
  obtain ⟨φ,_,hφ⟩ := DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking.exists_phase (wall_pos.trans_le (hf 0))
  refine ⟨φ,?_⟩
  intro i
  induction i using Fin.induction with
  | zero => simpa [prefix_as_sum] using hφ
  | succ j ih =>
    have heq : finRotate 9 j.castSucc = j.succ := by
      apply Fin.ext
      rw [finRotate_apply]
      change (j.val + 1) % 9 = j.val + 1
      exact Nat.mod_eq_of_lt (Nat.succ_lt_succ j.isLt)
    have ht := DiskCovering.Geometry.Basic.SignedAngle.second_endpoint_phase (q:=raw P hk b j.succ)
      (wall_pos.trans_le (hf j.castSucc)) ih
    simpa only [prefix_step,←add_assoc,gap,heq] using ht

theorem angular_data (hU : D.rho<upperRadius) (hw : ∑ j, DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P j)
    (carrier P (finRotate P.size j))=1) :
    (∀ i, gap P hk b i ≤ (cap:ℝ)) ∧ (∑ i, gap P hk b i)=2*Real.pi ∧
    ∃ φ : ℝ, ∀ i, project (raw P hk b i)=circle (φ+anglePrefix (gap P hk b) i) := by
  have hf (i) : wall≤length (raw P hk b i) := by
    dsimp only [raw,wall]
    linarith only [carrier_radius D P (index hk b i),hU]
  refine ⟨?_,?_,?_⟩
  · intro i
    simp only [gap,raw,index_next]
    exact (le_abs_self _).trans (angle_cap P hU _)
  · let e : Fin 9 ≃ Fin P.size := (Equiv.addLeft (b.cast hk)).trans (finCongr hk.symm)
    have H := Equiv.sum_comp e (fun j => DiskCovering.Geometry.Basic.SignedAngle.value (carrier P j) (carrier P (finRotate P.size j)))
    simp only [DiskCovering.Geometry.Basic.SignedAngle.turn,←Finset.sum_div] at hw
    have hh := (div_eq_iff (by positivity : 2*Real.pi≠0)).mp hw
    calc
      _ = ∑ i : Fin 9, DiskCovering.Geometry.Basic.SignedAngle.value (carrier P (e i)) (carrier P (finRotate P.size (e i))) :=
        Finset.sum_congr rfl (fun i _ => by simp only [gap,raw,index_next]; rfl)
      _ = _ := H.trans (by simpa only [one_mul] using hh)
  · obtain ⟨φ,hφ⟩ := raw_phases P hk b hU
    exact ⟨φ,fun i => project_phase (hφ i) (hf i)⟩

abbrev FaceTable := Fin 11 → Fin 3 → Fin 11

def shellIndex (i : Fin 9) : Fin 11 := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
def siteNode (i : Fin 11) : Fin 31 :=
  ⟨9 + i.val, Nat.lt_trans (Nat.add_lt_add_left i.isLt 9) (by decide)⟩
def faceNode (i : Fin 11) : Fin 31 := ⟨20 + i.val, Nat.add_lt_add_left i.isLt 20⟩

/-- The sites and face witnesses are selected before projection. A site label is
shared literally in every original triangle and every boundary leg. -/
def Marking (F : FaceTable) : Prop := ∃ site : Fin 11 → Fin D.m,
    (∀ i, site (shellIndex i)=vertex P hk b i) ∧
    ∀ j : Fin 11, ∃ f : D.Face, ∀ t, site (F j t)∈f.val

def assignment (convert : Point → Point) (site : Fin 11 → Fin D.m) (f : Fin 11 → D.Face) (v : Fin 31) : Point :=
  if h : v.val<9 then convert (raw P hk b ⟨v.val,h⟩)
  else if h₂ : v.val<20 then convert (D.center (site ⟨v.val-9,by omega⟩))
  else convert (D.witness (f ⟨v.val-20,by omega⟩))

private theorem assign_pin (convert : Point → Point) (site : Fin 11 → Fin D.m) (f : Fin 11 → D.Face) (i : Fin 9) :
    assignment P hk b convert site f (anchorNode i)=convert (raw P hk b i) := by
  simp [assignment,anchorNode,i.isLt]
private theorem assign_site (convert : Point → Point) (site : Fin 11 → Fin D.m) (f : Fin 11 → D.Face) (i : Fin 11) :
    assignment P hk b convert site f (siteNode i)=convert (D.center (site i)) := by
  simp [assignment,siteNode,show ¬9+i.val<9 by omega,show 9+i.val<20 by omega]
private theorem assign_face (convert : Point → Point) (site : Fin 11 → Fin D.m) (f : Fin 11 → D.Face) (j : Fin 11) :
    assignment P hk b convert site f (faceNode j)=convert (D.witness (f j)) := by
  simp [assignment,faceNode,show ¬20+j.val<9 by omega,show ¬20+j.val<20 by omega]

private theorem rim_eq (F : FaceTable) (e : Fin 51) (h : e.val<18) :
    ∃ i : Fin 9, rod F e = (anchorNode i,siteNode (shellIndex i)) ∨
      rod F e = (anchorNode i,siteNode (shellIndex (finRotate 9 i))) := by
  let i : Fin 9 := ⟨e.val/2,by omega⟩
  refine ⟨i,?_⟩
  simp only [rod, dite_eq_left h, finRotate_apply]
  rcases (show e.val%2=0 ∨ e.val%2=1 by omega) with hh|hh
  · left
    exact Prod.ext rfl (Fin.ext (by simp [siteNode,shellIndex,i,hh,Nat.mod_eq_of_lt (show e.val/2<9 by omega)]))
  · right
    exact Prod.ext rfl (Fin.ext (by simp [siteNode,shellIndex,i,hh,Fin.val_add]))

theorem node_data {F : FaceTable} (H : Marking P hk b F) (convert : Point → Point)
    (cost : ℝ) (leg : ∀ {u v : Point}, sqDist u v≤D.rho^2 → sqDist (convert u) (convert v)≤cost) :
    ∃ z : Fin 31→Point, (∀ i,z (anchorNode i)=convert (raw P hk b i)) ∧
      ∀ e,sqDist (z (rod F e).1) (z (rod F e).2) ≤ cost := by
  obtain ⟨site,hs,hface⟩ := H
  choose f hf using hface
  refine ⟨assignment P hk b convert site f,assign_pin P hk b convert site f,?_⟩
  intro e
  by_cases h : e.val<18
  · obtain ⟨i,h₁|h₂⟩ := rim_eq F e h
    · rw [h₁,assign_pin,assign_site,hs]
      exact leg (carrier_rods D P _).1
    · rw [h₂,assign_pin,assign_site,hs]
      simp only [vertex,index_next]
      exact leg (carrier_rods D P _).2.1
  · let j : Fin 11 := ⟨(e.val-18)/3,by omega⟩
    let t : Fin 3 := ⟨(e.val-18)%3,by omega⟩
    have he : rod F e=(siteNode (F j t),faceNode j) := by simp only [rod,dite_eq_right h]; rfl
    rw [he,assign_site,assign_face]
    apply leg
    rw [sqDist_swap]
    exact D.witness_rods (f j) (hf j t)

theorem installed {F : FaceTable} (hU : D.rho<upperRadius) (hw : ∑ j,
    DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P j) (carrier P (finRotate P.size j))=1)
    (H : Marking P hk b F) :
    ∃ (z : Fin 31→Point) (φ : ℝ) (g : Fin 9→ℝ),
      (∀ i, g i≤(cap:ℝ)) ∧ (∑ i,g i)=2*Real.pi ∧
      (∀ i,z (anchorNode i)=circle (φ+anglePrefix g i)) ∧
      ∀ e,sqDist (z (rod F e).1) (z (rod F e).2) ≤ (budget:ℝ) := by
  obtain ⟨hu,hg,φ,hφ⟩ := angular_data P hk b hU hw
  obtain ⟨z,hz,hl⟩ := node_data P hk b H project (budget:ℝ)
    (fun {u v} h => projected_rod D.radius_nonneg hU.le h)
  exact ⟨z,φ,gap P hk b,hu,hg,fun i => (hz i).trans (hφ i),hl⟩

theorem one_ear {a : Fin 8} {p : Fin 5} (hU : D.rho<upperRadius) (hw : ∑ j,
    DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P j) (carrier P (finRotate P.size j))=1)
    (H : Marking P hk b (sourceFace a p)) : False := by
  obtain ⟨z,φ,g,hu,hs,ha,hl⟩ := installed P hk b hU hw H
  exact source_excluded a p z φ g hu hs ha hl

end
end DiskCovering.N30.Lower.Classification.TwoFanProjection
