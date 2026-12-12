module

public import DiskCovering.N29.Lower.Classification.OriginalOrientation
public import DiskCovering.N29.Lower.Classification.OwnerArea
public import DiskCovering.N29.Lower.Classification.ShellPatch

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Radial (sqDist_swap)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)

open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped Classical BigOperators
noncomputable section

namespace FifteenStar
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.RadialNormalization

def flux {n : ℕ} (d : Fin n → Point) (f : VoronoiFace d) :=
  ∑ e ∈ directedEdges (positiveTriangle f),cross (d e.1) (d e.2)

theorem flux_orientation {n : ℕ} {d : Fin n → Point} {r : ℝ}
    (h : NormalizedCover d r) (f : VoronoiFace d) :
    let t := positiveTriangle f
    flux d f = orient (d t.a) (d t.b) (d t.c) := by
  let t := positiveTriangle f
  have ht := positiveTriangle_valid h f
  have hab : (t.a,t.b) ≠ (t.b,t.c) := fun he => ht.1.1 (congrArg Prod.fst he)
  have hac : (t.a,t.b) ≠ (t.c,t.a) := fun he => ht.2.2.1 (congrArg Prod.fst he).symm
  have hbc : (t.b,t.c) ≠ (t.c,t.a) := fun he => ht.2.1.1 (congrArg Prod.fst he)
  change (∑ e ∈ directedEdges t,cross (d e.1) (d e.2)) = _
  simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
    hab,hac,hbc,or_self,not_false_eq_true,Finset.sum_singleton]
  dsimp [orient,cross,vsub,t]; ring

theorem reorder {ι : Type*} [DecidableEq ι] (d : ι → Point) {a b c x y z : ι}
    (ha : a∈({x,y,z}:Finset ι)) (hb : b∈({x,y,z}:Finset ι)) (hc : c∈({x,y,z}:Finset ι))
    (ab : a≠b) (bc : b≠c) (ca : c≠a) :
    (orient (d a) (d b) (d c))^2=(orient (d x) (d y) (d z))^2 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl
  all_goals first | exact False.elim (ab rfl) | exact False.elim (bc rfl) |
    exact False.elim (ca rfl) | dsimp [orient,cross,vsub]
  all_goals ring

end FifteenStar

namespace OriginalArea
variable {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim} {D : PhysicalDiagram d mark r}

def raw {K : DiagramLabels n} (a : Orientation K) (d : Fin n→Point) (f : Finset (Fin n)) : ℝ :=
  if hf : f∈K.1 then tripleArea d (a.val ⟨f,hf⟩)/2 else 0

def faceCap : ℚ := 12990381057/10000000000

theorem raw_cap (a : Orientation D.labels) (h : covers n d r) {f : Finset (Fin n)} (hf : f∈D.labels.1) :
    raw a d f≤(faceCap:ℝ)*r^2 := by
  let t := a.val ⟨f,hf⟩
  have vertices := (a.property.1 ⟨f,hf⟩).1
  change ({t.1,t.2.1,t.2.2}:Finset (Fin n))=f at vertices
  obtain ⟨w,_,rods⟩ := D.face_rods h hf
  have pay (i) (hi : i∈({t.1,t.2.1,t.2.2}:Finset (Fin n))) : sqDist w (d i)≤r^2 :=
    (sqDist_swap w (d i)).trans_le (rods i (vertices ▸ hi)).1
  have charge := triangle_shoelace_sharp w _ _ _ (pay t.1 (by simp)) (pay t.2.1 (by simp)) (pay t.2.2 (by simp))
  rw [raw,dite_eq_left hf]
  change orient (d t.1) (d t.2.1) (d t.2.2)/2≤(faceCap:ℝ)*r^2
  dsimp [orient,cross,vsub,faceCap] at charge ⊢
  push_cast
  nlinarith only [charge]

theorem raw_triangle {n : ℕ} {K : DiagramLabels n} {d : Fin n → Point}
    (T : Orientation K) (pos : ∀ f, 0 < tripleArea d (T.val f)) {a b c : Fin n}
    (mem : ({a,b,c} : Finset (Fin n)) ∈ K.1) :
    OriginalArea.raw T d {a,b,c} = |orient (d a) (d b) (d c)| / 2 := by
  let f : ↥K.1 := ⟨{a,b,c}, mem⟩
  let t := T.val f
  obtain ⟨vertices, ab, ac, bc⟩ := T.property.1 f
  change ({t.1,t.2.1,t.2.2} : Finset (Fin n)) = {a,b,c} at vertices
  have aMem : t.1 ∈ ({a,b,c} : Finset (Fin n)) := by rw [← vertices]; simp
  have bMem : t.2.1 ∈ ({a,b,c} : Finset (Fin n)) := by rw [← vertices]; simp
  have cMem : t.2.2 ∈ ({a,b,c} : Finset (Fin n)) := by rw [← vertices]; simp
  have eq := DiskCovering.N29.Lower.Classification.FifteenStar.reorder d aMem bMem cMem ab bc ac.symm
  rw [OriginalArea.raw, dite_eq_left mem]
  change orient (d t.1) (d t.2.1) (d t.2.2) / 2 = |orient (d a) (d b) (d c)| / 2
  congr 1
  apply (sq_eq_sq₀ (pos f).le (abs_nonneg _)).mp
  simpa only [sq_abs, tripleArea] using eq

end OriginalArea

namespace BlockStokes
variable {n : ℕ} {K : DiagramLabels n}

def mass (a : Orientation K) (e : Fin n→Point) (f : Finset (Fin n)) : ℝ :=
  if hf : f∈K.1 then |tripleArea e (a.val ⟨f,hf⟩)| else 0

def Identity {m : ℕ} (a : Orientation K) (Q : Finset (Fin n)) (e : Fin n→Point) (v : Fin m→Fin n) : Prop :=
  (∑ i,cross (e (v i)) (e (v (finRotate m i))))=∑ f∈onBlock K.1 Q,mass a e f

end BlockStokes

end
end DiskCovering.N29.Lower.Classification
