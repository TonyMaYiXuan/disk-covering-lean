module

public import DiskCovering.N29.Lower.Classification.OriginalFaces
public import DiskCovering.Geometry.UnitDiskVoronoi.Graph

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (blend cross sqDist_pos vsmul)
open Geometry.UnitDiskVoronoi (VoronoiCell)
open Set Geometry.UnitDiskVoronoi

/-- Strict convexity of squared distance excludes every physical site from
the open chord of two distinct co-nearest sites, including at a cocircular tie. -/
theorem no_site_in_open_chord {n : ℕ} {d : Fin n → Point} {i j : Fin n}
    {o : Point} (hi : VoronoiCell d i o) (hj : VoronoiCell d j o)
    (hd : d i ≠ d j) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (k : Fin n) :
    d k ≠ blend s (d i) (d j) := by
  intro he
  have ht := le_antisymm (hi.2 j) (hj.2 i)
  have hnear := hi.2 k
  rw [he] at hnear
  have identity : sqDist o (blend s (d i) (d j)) =
      s*sqDist o (d i)+(1-s)*sqDist o (d j)-s*(1-s)*sqDist (d i) (d j) := by
    dsimp [sqDist,blend]
    ring
  rw [identity,← ht] at hnear
  nlinarith only [hnear,mul_pos (mul_pos hs (sub_pos.mpr hs1)) (sqDist_pos hd)]

def detSeg (a b c d : Point) : ℝ := cross (Geometry.Basic.vsub a b) (Geometry.Basic.vsub c d)
def numA (b c d : Point) : ℝ := cross (Geometry.Basic.vsub d b) (Geometry.Basic.vsub c d)
def numB (a b d : Point) : ℝ := cross (Geometry.Basic.vsub d b) (Geometry.Basic.vsub a b)

private theorem positive_parameter {p z : ℝ} (hp : 0 < p*(z-p)) (hz : z ≠ 0) :
    0 < p/z ∧ p/z < 1 := by
  have hid : (p/z)*(1-p/z) = p*(z-p)/z^2 := by field_simp [hz]
  have hpos : 0 < (p/z)*(1-p/z) := hid.trans_gt (div_pos hp (sq_pos_of_ne_zero hz))
  rcases (mul_pos_iff.mp hpos) with h | h <;> constructor <;> linarith [h.1,h.2]

private theorem segment_intersection (a b c d : Point) (hz : detSeg a b c d ≠ 0) :
    blend (numA b c d / detSeg a b c d) a b =
      blend (numB a b d / detSeg a b c d) c d := by
  apply Prod.ext <;> dsimp only [blend] <;> field_simp [hz] <;>
    simp only [numA, numB, detSeg, Geometry.Basic.vsub, cross] <;> ring

/-- The two open sign conditions express a transverse interior crossing. The
complement is closed in all four site positions, so a cofinal diagram cannot
acquire a crossing when several of its original empty circles coincide. -/
theorem Recurs.no_transverse_crossing {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {K : DiagramLabels n} (freq : Recurs d mark r K) {f g : Finset (Fin n)}
    (hf : f ∈ K.1) (hg : g ∈ K.1) {i j k l : Fin n}
    (hi : i ∈ f) (hj : j ∈ f) (hk : k ∈ g) (hl : l ∈ g)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    let Z := detSeg (d i) (d j) (d k) (d l)
    let A := numA (d j) (d k) (d l)
    let B := numB (d i) (d j) (d l)
    A*(Z-A) ≤ 0 ∨ B*(Z-B) ≤ 0 := by
  let Z := fun e : Fin n → Point => detSeg (e i) (e j) (e k) (e l)
  let A := fun e : Fin n → Point => numA (e j) (e k) (e l)
  let B := fun e : Fin n → Point => numB (e i) (e j) (e l)
  let U := {e : Fin n → Point | A e*(Z e-A e) ≤ 0}
  let V := {e : Fin n → Point | B e*(Z e-B e) ≤ 0}
  have hZ : Continuous Z := by dsimp only [Z]; fun_prop [detSeg, cross, Geometry.Basic.vsub]
  have hA : Continuous A := by dsimp only [A]; fun_prop [numA, cross, Geometry.Basic.vsub]
  have hB : Continuous B := by dsimp only [B]; fun_prop [numB, cross, Geometry.Basic.vsub]
  have hU : IsClosed U := isClosed_le (hA.mul (hZ.sub hA)) continuous_const
  have hV : IsClosed V := isClosed_le (hB.mul (hZ.sub hB)) continuous_const
  change d ∈ U ∪ V
  apply freq.at_original (hU.union hV)
  intro e _ _ ha _ hfam _
  change A e*(Z e-A e) ≤ 0 ∨ B e*(Z e-B e) ≤ 0
  by_contra! h
  have hz : Z e ≠ 0 := by
    intro he
    have bad := h.1
    rw [he] at bad
    nlinarith [sq_nonneg (A e)]
  obtain ⟨A0,A1⟩ := positive_parameter h.1 hz
  obtain ⟨B0,B1⟩ := positive_parameter h.2 hz
  obtain ⟨_,p,hp⟩ := (mem_voronoiFaces_iff e f).mp (hfam.symm ▸ hf)
  obtain ⟨_,q,hq⟩ := (mem_voronoiFaces_iff e g).mp (hfam.symm ▸ hg)
  exact voronoiDualGraph_crossing_free e ha.normalized.no_four_cocircular hij hik hil hjk hjl hkl
    ⟨hij,p,hp i hi,hp j hj⟩ ⟨hkl,q,hq k hk,hq l hl⟩ A0 A1 B0 B1
    (segment_intersection _ _ _ _ hz)

/-- No retained edges with disjoint labels meet transversally at interior
parameters. A shared empty circle in the limit is explicitly allowed. -/
theorem Recurs.no_transverse_meeting {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {K : DiagramLabels n} (freq : Recurs d mark r K) {f g : Finset (Fin n)}
    (hf : f ∈ K.1) (hg : g ∈ K.1) {i j k l : Fin n}
    (hi : i ∈ f) (hj : j ∈ f) (hk : k ∈ g) (hl : l ∈ g)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    {s t : ℝ} (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (ht1 : t < 1)
    (hz : detSeg (d i) (d j) (d k) (d l) ≠ 0) :
    blend s (d i) (d j) ≠ blend t (d k) (d l) := by
  intro he
  let Z := detSeg (d i) (d j) (d k) (d l)
  have key : Geometry.Basic.vsub (d l) (d j) =
      Geometry.Basic.vsub (vsmul s (Geometry.Basic.vsub (d i) (d j))) (vsmul t (Geometry.Basic.vsub (d k) (d l))) := by
    apply Prod.ext
    · have h := congrArg Prod.fst he
      dsimp [blend,Geometry.Basic.vsub,vsmul] at h ⊢
      linarith
    · have h := congrArg Prod.snd he
      dsimp [blend,Geometry.Basic.vsub,vsmul] at h ⊢
      linarith
  have eA : numA (d j) (d k) (d l) = s*Z := by
    unfold numA
    rw [key]
    dsimp [Z,detSeg,cross,Geometry.Basic.vsub,vsmul]
    ring
  have eB : numB (d i) (d j) (d l) = t*Z := by
    unfold numB
    rw [key]
    dsimp [Z,detSeg,cross,Geometry.Basic.vsub,vsmul]
    ring
  have neg := freq.no_transverse_crossing hf hg hi hj hk hl hij hik hil hjk hjl hkl
  change numA (d j) (d k) (d l)*(Z-numA (d j) (d k) (d l)) ≤ 0 ∨
    numB (d i) (d j) (d l)*(Z-numB (d i) (d j) (d l)) ≤ 0 at neg
  rw [eA,eB] at neg
  have z2 : 0 < Z^2 := sq_pos_of_ne_zero hz
  rcases neg with h | h
  · nlinarith only [h,mul_pos (mul_pos hs (sub_pos.mpr hs1)) z2]
  · nlinarith only [h,mul_pos (mul_pos ht (sub_pos.mpr ht1)) z2]

end DiskCovering.N29.Lower.Classification
