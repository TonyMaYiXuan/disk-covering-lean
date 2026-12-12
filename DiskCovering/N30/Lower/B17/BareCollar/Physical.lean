module

public import DiskCovering.N30.Lower.B17.BareCollar.Rows

@[expose] public section

namespace DiskCovering.N30.Lower.B17.BareCollar
open Geometry.Basic (cross length)

open B16.Individual.Hermitian
open B15.Annulus (Site)

noncomputable section

def centered (z : Site→Point) (i : Site) : Point := ((z i).1-(z 0).1,(z i).2-(z 0).2)

def Face.area (f : Face) (z : Site→Point) : ℝ :=
  (cross (z f.a) (z f.b)+cross (z f.b) (z f.c)+cross (z f.c) (z f.a))/2

private theorem center_zero (z : Site→Point) : centered z 0=(0,0) := by simp [centered]

private theorem cross_center (f : Face) (z : Site→Point) :
    f.area (centered z) = f.area z := by unfold Face.area centered cross; ring

private theorem leg_value (e : Edge × Nat) (z : Site→Point) :
    (incidence e).cost (centered z) = sqDist (z e.1.1) (z e.1.2) := by
  by_cases ha : e.1.1=0 <;> by_cases hb : e.1.2=0 <;>
    simp [incidence,ground,ha,hb,B16.Individual.Hermitian.Incidence.cost,Energy.Graph.IntegerGram.linear,centered,sqDist]

private theorem edge_value (e : Edge) (z : Site→Point) :
    ((orientation e).map fun a => a.energy (centered z)).sum =
      -2*(den : ℝ)*cross (centered z e.1) (centered z e.2) := by
  by_cases ha : e.1 = 0 <;> by_cases hb : e.2 = 0 <;>
    simp [orientation, ha, hb, B16.Individual.Hermitian.Atom.energy, center_zero, cross]
  intro same
  exact Or.inr (by rw [same]; ring)

private theorem face_value (fs : List Face) (z : Site→Point) :
    (((fs.flatMap Face.edges).flatMap orientation).map fun a => a.energy (centered z)).sum =
      -4*(den : ℝ)*(fs.map fun f => f.area z).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.flatMap_cons,List.flatMap_append,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons]
    simp only [Face.edges,List.flatMap_cons,List.flatMap_nil,List.map_append,List.sum_append,
      List.map_nil,List.sum_nil,edge_value]
    rw [← cross_center f z]
    unfold Face.area
    ring

private theorem leg_bound (es : List Edge) (ws : List Nat) (hl : ws.length=es.length) (z : Site→Point)
    (R : ℝ) (h : ∀ e∈es,sqDist (z e.1) (z e.2) ≤ R^2) :
    (((es.zip ws).map incidence).map fun g => (g.weight : ℝ)*g.cost (centered z)).sum ≤
      4*((ws.sum : Nat) : ℝ)*R^2 := by
  induction es generalizing ws with
  | nil => cases ws <;> simp_all
  | cons e es ih =>
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      have hn := ih ws (by simpa using hl) (fun f hf => h f (List.mem_cons_of_mem _ hf))
      have hb := mul_le_mul_of_nonneg_left (h e List.mem_cons_self) (by positivity : 0≤4*(w : ℝ))
      simp only [List.zip_cons_cons,List.map_cons,List.sum_cons,leg_value,Nat.cast_add]
      change (↑(4*(w : Int)) : ℝ)*_+_ ≤ _
      push_cast at hn ⊢
      nlinarith only [hn,hb]

/-- Each point appended after the original vertices is a freely placed center of one
original face. All three legs of that face are bounded by the same physical radius. -/
def Valid (r : Row) := ∀ (z : Site→Point) (R : ℝ),
  (∀ e∈r.legs,sqDist (z e.1) (z e.2) ≤ R^2) →
  (r.faces.map fun f => f.area z).sum ≤ ((r.weights.sum : ℝ)/(den : ℝ))*R^2

theorem row_sound (r : Row) (hh : checkRow r=true) : Valid r := by
  obtain ⟨hs,hg⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨_,hw,_⟩ := of_decide_eq_true hs
  intro z R hr
  have hp := physical_nonneg_schur 1024 r.system hg (centered z)
  simp only [Row.system,face_value] at hp
  have hl:=leg_bound r.legs r.weights hw z R hr
  simp only [List.map_map] at hl
  push_cast at hl
  norm_num [den] at hp ⊢
  nlinarith only [hp,hl]

end
end DiskCovering.N30.Lower.B17.BareCollar
