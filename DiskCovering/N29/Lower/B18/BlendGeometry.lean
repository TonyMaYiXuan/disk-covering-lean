module

public import DiskCovering.N29.Lower.B18.PortResponse
public import DiskCovering.N29.Lower.B18.PortAngle

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend
open Geometry.Basic (dot length sqDist_eq sqNorm vsmul)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow Geometry.Wheel.PolarChordDistance
open scoped BigOperators Classical
noncomputable section

def frame (a b t : ℝ) : Point := (a*Real.cos t-b*Real.sin t,a*Real.sin t+b*Real.cos t)
def displaced (a b : ℝ) (p : Point) : Point :=
  ((a*p.1-b*p.2)/length p,(a*p.2+b*p.1)/length p)

theorem displaced_polar {p : Point} {t : ℝ} (hp : 0<length p) (h : p=polarPoint (length p) t)
    (a b : ℝ) : displaced a b p=frame a b t := by
  have px : p.1=length p*Real.cos t := congrArg Prod.fst h
  have py : p.2=length p*Real.sin t := congrArg Prod.snd h
  apply Prod.ext <;> dsimp only [displaced,frame] <;> rw [px,py] <;> field_simp [hp.ne']

theorem norm_frame (a b t : ℝ) : sqNorm (frame a b t)=a^2+b^2 := by
  calc _ = (a^2+b^2)*(Real.sin t^2+Real.cos t^2) := by dsimp [frame,sqNorm]; ring
       _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]

theorem frame_chord (a b c e t δ : ℝ) :
    sqDist (frame a b t) (frame c e (t+δ))=a^2+b^2+c^2+e^2-
      2*(a*c+b*e)*Real.cos δ+2*(a*e-b*c)*Real.sin δ := by
  have prod : dot (frame a b t) (frame c e (t+δ))=
      ((a*c+b*e)*Real.cos δ-(a*e-b*c)*Real.sin δ)*(Real.sin t^2+Real.cos t^2) := by
    dsimp only [frame,dot]
    rw [Real.cos_add, Real.sin_add]
    ring
  rw [sqDist_eq,norm_frame,norm_frame,prod,Real.sin_sq_add_cos_sq]; ring

theorem radial_leg {w : Point} (hw : 0<length w) (a b : ℝ) :
    sqDist (vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) w) (displaced a b w)=(radial w-a)^2+b^2 := by
  let t := Geometry.CentralPatch.DiskRayCone.phase w
  have repr : w=polarPoint (length w) t := Geometry.CentralPatch.DiskRayCone.phase_rep _ hw
  have f : vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) w=frame (radial w) 0 t := by
    have px := congrArg Prod.fst repr
    have py := congrArg Prod.snd repr
    change w.1=length w*Real.cos t at px
    change w.2=length w*Real.sin t at py
    apply Prod.ext <;> dsimp [vsmul,frame,radial] <;> simp only [px,py] <;> ring
  rw [f,displaced_polar hw repr a b]
  have h := frame_chord (radial w) 0 a b t 0
  simp at h
  rw [h]
  ring

theorem leg_cap {lo hi ρ : ℝ} (h : lo≤ρ ∧ ρ≤hi) (a b : ℝ) :
    (ρ-a)^2+b^2≤max ((lo-a)^2) ((hi-a)^2)+b^2 := by
  by_cases left : ρ≤a
  · have lb : (ρ-a)^2≤(lo-a)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h.1) (show 0≤2*a-lo-ρ by linarith [h.1,left])]
    exact add_le_add_left (lb.trans (le_max_left _ _)) _
  · have ub : (ρ-a)^2≤(hi-a)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) (show 0≤hi+ρ-2*a by linarith [h.2,lt_of_not_ge left])]
    exact add_le_add_left (ub.trans (le_max_right _ _)) _

def replaceTips (z : Node→Point) (u : Fin 9→Point) (i : Node) : Point :=
  if h : i.val<31 then z i else u ⟨i.val-31,by omega⟩

theorem replace_tip (z : Node→Point) (u : Fin 9→Point) (i : Fin 9) :
    replaceTips z u (tip i)=u i := by simp [replaceTips,tip]

theorem change_legs {n : ℕ} (d : Fin n→Point) (o : Fin 9→Fin n)
    (labels : Fin 11→Fin 3→Fin 11) (w : Fin 9→Point) (z : Node→Point) (a b : Fin 9→ℝ)
    (hw : ∀ i,0<length (w i)) (outer_eq : ∀ i,z (outer i)=vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (w i))
    (bounds : ∀ i,radial (d (o i))-1≤radial (w i) ∧ radial (w i)≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ))
    (raw : ∀ e : Fin 60,sqDist (z (edgesFor labels e).1) (z (edgesFor labels e).2)≤rodCap d o e) :
    let u := fun i => displaced (a i) (b i) (w i)
    let z' := replaceTips z u
    ∀ e : Fin 60,sqDist (z' (edgesFor labels e).1) (z' (edgesFor labels e).2)≤
      if h : e.val<51 then (1:ℝ) else
        let i : Fin 9 := ⟨e.val-51,by omega⟩
        max ((radial (d (o i))-1-a i)^2) (((DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-a i)^2)+(b i)^2 := by
  intro u z' e
  by_cases h : e.val<51
  · have old (i : Node) (hi : i.val<31) : z' i=z i := by simp [z',replaceTips,hi]
    have ends : (edgesFor labels e).1.val<31 ∧ (edgesFor labels e).2.val<31 := by
      by_cases m : e.val<33
      · simp only [edgesFor,m,↓reduceDIte,center,DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.inner]; constructor <;> omega
      · simp only [edgesFor,m,h,↓reduceDIte,center,outer]; constructor <;> omega
    simpa only [old _ ends.1,old _ ends.2,rodCap,h,↓reduceDIte] using raw e
  · let i : Fin 9 := ⟨e.val-51,by omega⟩
    change sqDist (z' (edgesFor labels e).1) (z' (edgesFor labels e).2)≤_
    have edge : edgesFor labels e=(outer i,tip i) := by simp [edgesFor,i,h,show ¬e.val<33 by omega]
    have h₁ : z' (outer i)=vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (w i) := by
      have below : (outer i).val < 31 := by change 22+i.val<31; omega
      simpa only [z',replaceTips,below,dite_eq_left] using outer_eq i
    have h₂ : z' (tip i)=displaced (a i) (b i) (w i) := replace_tip _ _ _
    rw [edge,h₁,h₂,radial_leg (hw i),dite_eq_right h]
    exact leg_cap (bounds i) (a i) (b i)

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend
