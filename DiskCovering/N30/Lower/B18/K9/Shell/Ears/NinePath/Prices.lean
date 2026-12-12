module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ledger
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ledger
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B16Profile.SixteenProfile
open DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan B16.StarAngleSupport B16.StarFaceGeometry
noncomputable section

structure Rate where
  nx : ℕ
  ny : ℕ
  nz : ℕ
  wx : ℚ
  wy : ℚ
  wz : ℚ
  ax : ℚ
  ay : ℚ
  az : ℚ
  dxy : ℚ
  dyz : ℚ

def row : Fin 5 → Rate
  | 0 => ⟨2,4,3,0.6,-0.13,0.6,2.70389,1.97594,2.70389,1.889,1.889⟩
  | 1 => ⟨2,3,4,0.77,0.2,0.295,2.88804,2.29262,2.38754,2.424,1.835⟩
  | 2 => ⟨3,3,3,0.715,0.1,0.715,2.82783,2.19452,2.82783,2.251,2.251⟩
  | 3 => ⟨3,2,4,0.807,0.325,0.325,2.92887,2.41787,2.41787,2.587,2.003⟩
  | 4 => ⟨4,1,4,0.465,0.807,0.465,2.56167,2.92887,2.56167,2.72735,2.72735⟩

def pairCheck (w cap : ℚ) : Bool :=
  check ((w-0.5)/2) (cap/2) 18 0 3.142 && obtuseCheck w cap 18 0 1.571

theorem checked_pairs : ∀i : Fin 5,let r:=row i
    pairCheck r.wx r.ax=true ∧ pairCheck r.wy r.ay=true ∧ pairCheck r.wz r.az=true:=by native_decide

private theorem pair_use {w cap : ℚ} (accept : pairCheck w cap=true) : PairPaid (w:ℝ) (cap:ℝ):=by
  obtain ⟨a,b⟩:=(Bool.and_eq_true _ _).mp accept
  exact paid w cap a b

theorem pairs (i : Fin 5) : let r:=row i
    PairPaid (r.wx:ℝ) (r.ax:ℝ) ∧ PairPaid (r.wy:ℝ) (r.ay:ℝ) ∧ PairPaid (r.wz:ℝ) (r.az:ℝ):=by
  obtain ⟨a,b,c⟩:=checked_pairs i
  exact ⟨pair_use a,pair_use b,pair_use c⟩

def faceCheck (a b c : ℚ):=if a≤b then DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.faceTree b a 0 0 c 36 true 0 3.1416 0 3.1416
  else DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.faceTree a b 0 0 c 36 true 0 3.1416 0 3.1416

private theorem faceCheck_comm (a b c : ℚ) : faceCheck a b c = faceCheck b a c := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [faceCheck, h.le, not_le.mpr h]
  · rfl
  · simp [faceCheck, h.le, not_le.mpr h]

private theorem cf0a : faceCheck (row 0).wx (row 0).wy (row 0).dxy = true := by native_decide
private theorem cf1a : faceCheck (row 1).wx (row 1).wy (row 1).dxy = true := by native_decide
private theorem cf1b : faceCheck (row 1).wy (row 1).wz (row 1).dyz = true := by native_decide
private theorem cf2a : faceCheck (row 2).wx (row 2).wy (row 2).dxy = true := by native_decide
private theorem cf3a : faceCheck (row 3).wx (row 3).wy (row 3).dxy = true := by native_decide
private theorem cf3b : faceCheck (row 3).wy (row 3).wz (row 3).dyz = true := by native_decide
private theorem cf4a : faceCheck (row 4).wx (row 4).wy (row 4).dxy = true := by native_decide

theorem checked_faces : ∀i : Fin 5,let r:=row i
    faceCheck r.wx r.wy r.dxy=true ∧ faceCheck r.wy r.wz r.dyz=true
  | ⟨0, _⟩ => ⟨cf0a, faceCheck_comm (row 0).wx (row 0).wy (row 0).dxy ▸ cf0a⟩
  | ⟨1, _⟩ => ⟨cf1a, cf1b⟩
  | ⟨2, _⟩ => ⟨cf2a, faceCheck_comm (row 2).wx (row 2).wy (row 2).dxy ▸ cf2a⟩
  | ⟨3, _⟩ => ⟨cf3a, cf3b⟩
  | ⟨4, _⟩ => ⟨cf4a, faceCheck_comm (row 4).wx (row 4).wy (row 4).dxy ▸ cf4a⟩

theorem local_face {a b c : ℚ} (pos : 0≤max a b) (h : faceCheck a b c=true)
    {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hU : D.rho<upperRadius)
    {x y : Fin D.m} (xy : x≠y) (f : D.Face) (xf : x∈f.val) (yf : y∈f.val) :
    area f upperRadius+(a:ℝ)*angleAt x f+(b:ℝ)*angleAt y f≤c:=by
  by_cases ord : a≤b
  · rw [faceCheck,ite_eq_left ord] at h;rw [max_eq_right ord] at pos
    linarith only [face b a c pos h D hU xy.symm f yf xf]
  · rw [faceCheck,ite_eq_right ord] at h;rw [max_eq_left (le_of_not_ge ord)] at pos
    exact face a b c pos h D hU xy f xf yf

theorem rates (i : Fin 5) : let r:=row i
    0≤max r.wx r.wy ∧ 0≤max r.wy r.wz ∧
    (r.nx:ℝ)*r.ax+(r.ny:ℝ)*r.ay+(r.nz:ℝ)*r.az+2*(r.dxy:ℝ)+2*(r.dyz:ℝ)<
      20.28+Real.pi+((r.wx:ℝ)+r.wy+r.wz)*(2*Real.pi):=by
  fin_cases i <;> norm_num [row] <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
