module

public import DiskCovering.N22.Root.Radius
public import DiskCovering.Geometry.Basic.Rotation
public import DiskCovering.Geometry.Basic.Projection

@[expose] public section

/-!
The labels agree with the offline certificate generator
0, A_0,...,A_6, B_0,...,B_6, M_0,...,M_6.
The six local vertices are the vertices of one midpoint-subdivided sector.
They are polynomial coordinates in the same sine, cosine, and radius.
-/

namespace DiskCovering.N22.Root
open Geometry.Basic (Rotation sqNorm)
noncomputable section

namespace Construction

def a0 (c r : ℝ) : Point := (2*r*c, 0)
def a1 (c s r : ℝ) : Point := (2*r*c*(2*c^2-1), 4*r*c^2*s)
def b0 (c r : ℝ) : Point := (4*r*c, 0)
def b1 (c s r : ℝ) : Point := (4*r*c*(2*c^2-1), 8*r*c^2*s)
def mid (c s r : ℝ) : Point := (4*r*c^3, 4*r*c^2*s)

def localCenters (c s r : ℝ) : Fin 6 → Point :=
  ![(0,0), a0 c r, a1 c s r, b0 c r, b1 c s r, mid c s r]

/-- The four entries in the offline certificate generator, before the seven rotations. -/
def localFace : Fin 4 → Fin 3 → Fin 6 :=
  ![![0,1,2], ![1,5,2], ![1,3,5], ![2,5,4]]

def witness (c s r : ℝ) : Fin 4 → Point :=
  ![(r*c,r*s),
    (r*(4*c^2-1)*c,r*(4*c^2-1)*s),
    (3*r*c,r*s),
    (r*(4*c^2-1)*c,r*(4*c^2+1)*s)]

def anchor (c s r : ℝ) : Point :=
  (r*c*(1+4*c^2),r*s*(4*c^2-1))

/-- The preceding anchor of B_0, reflected in the horizontal axis. -/
def anchorBefore (c s r : ℝ) : Point :=
  (r*c*(1+4*c^2),-r*s*(4*c^2-1))

/-- The following anchor of M_0, reflected in its actual radial axis. -/
def anchorAfter (c s r : ℝ) : Point :=
  (r*c*(8*c^2-3),r*s*(8*c^2-1))

def chordB (c _s r : ℝ) : Point :=
  (r*c*(1+4*c^2),0)

def chordM (c s r : ℝ) : Point :=
  (r*c*(6*c^2-1),r*s*(6*c^2-1))

def reflect (c s : ℝ) (p : Point) : Point :=
  ((2*c^2-1)*p.1+2*c*s*p.2,2*c*s*p.1-(2*c^2-1)*p.2)

def reflectedIndex : Fin 6 → Fin 6 := ![0,2,1,4,3,5]

theorem reflect_localCenters {c s : ℝ} (h : c^2+s^2=1) (r : ℝ) (i : Fin 6) :
    reflect c s (localCenters c s r i) =
      localCenters c s r (reflectedIndex i) := by
  have hs : s^2 = 1-c^2 := by linarith
  have h5 : (5 : Fin 6) = Fin.succ (4 : Fin 5) := rfl
  fin_cases i <;>
    apply Prod.ext <;>
    norm_num [reflect, localCenters, reflectedIndex, a0, a1, b0, b1, mid,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.vecHead, Matrix.vecTail, h5] <;>
    ring_nf <;> simp only [hs] <;> ring

theorem reflect_sqDist {c s : ℝ} (h : c^2+s^2=1) (p q : Point) :
    sqDist (reflect c s p) (reflect c s q) = sqDist p q := by
  have hs : s^2 = 1-c^2 := by linarith
  dsimp [reflect,sqDist]
  ring_nf
  simp only [hs]
  ring

theorem reflect_sqNorm {c s : ℝ} (h : c^2+s^2=1) (p : Point) :
    sqNorm (reflect c s p) = sqNorm p := by
  have hd := reflect_sqDist h p (0,0)
  simpa [reflect,sqNorm,sqDist] using hd

theorem reflect_involutive {c s : ℝ} (h : c^2+s^2=1) (p : Point) :
    reflect c s (reflect c s p) = p := by
  have hs : s^2=1-c^2 := by linarith
  apply Prod.ext <;> dsimp [reflect] <;> ring_nf <;> simp only [hs] <;> ring

end Construction

def angleRotation (θ : ℝ) : Rotation :=
  ⟨Real.cos θ, Real.sin θ, by nlinarith [Real.sin_sq_add_cos_sq θ]⟩

def orbit (j : ℕ) (p : Point) : Point :=
  (angleRotation (2*(j:ℝ)*halfAngle)).apply p

def aCenter (j : ℕ) : Point := orbit j (Construction.a0 cosHalf radius)
def bCenter (j : ℕ) : Point := orbit j (Construction.b0 cosHalf radius)
def mCenter (j : ℕ) : Point := orbit j (Construction.mid cosHalf sinHalf radius)

def centers : Fin 22 → Point := fun i =>
  if i.val=0 then (0,0)
  else if i.val<8 then aCenter (i.val-1)
  else if i.val<15 then bCenter (i.val-8)
  else mCenter (i.val-15)

def aIndex (j : Fin 7) : Fin 22 := ⟨1+j.val, by omega⟩
def bIndex (j : Fin 7) : Fin 22 := ⟨8+j.val, by omega⟩
def mIndex (j : Fin 7) : Fin 22 := ⟨15+j.val, by omega⟩

@[simp] theorem centers_zero : centers 0 = (0,0) := by simp [centers]

@[simp] theorem centers_aIndex (j : Fin 7) : centers (aIndex j) = aCenter j.val := by
  have h8 : 1+j.val < 8 := by omega
  simp [centers,aIndex,h8]

@[simp] theorem centers_bIndex (j : Fin 7) : centers (bIndex j) = bCenter j.val := by
  have h8 : ¬8+j.val < 8 := by omega
  have h15 : 8+j.val < 15 := by omega
  simp [centers,bIndex,h8,h15]

@[simp] theorem centers_mIndex (j : Fin 7) : centers (mIndex j) = mCenter j.val := by
  have h8 : ¬15+j.val < 8 := by omega
  have h15 : ¬15+j.val < 15 := by omega
  simp [centers,mIndex,h8,h15]

theorem orbit_zero (p : Point) : orbit 0 p = p := by
  simp [orbit,angleRotation,Geometry.Basic.Rotation.apply]

theorem orbit_origin (j : ℕ) : orbit j (0,0) = (0,0) := by
  simp [orbit,angleRotation,Geometry.Basic.Rotation.apply]

theorem orbit_seven (p : Point) : orbit 7 p = p := by
  have he : 2*(7:ℝ)*halfAngle = 2*Real.pi := by unfold halfAngle; ring
  simp [orbit,angleRotation,Geometry.Basic.Rotation.apply,he,Real.cos_two_pi,Real.sin_two_pi]

theorem aCenter_formula (j : ℕ) : aCenter j =
    (2*radius*cosHalf*Real.cos (2*(j:ℝ)*halfAngle),
     2*radius*cosHalf*Real.sin (2*(j:ℝ)*halfAngle)) := by
  apply Prod.ext <;> simp [aCenter,orbit,angleRotation,Geometry.Basic.Rotation.apply,Construction.a0] <;> ring

theorem bCenter_formula (j : ℕ) : bCenter j =
    (4*radius*cosHalf*Real.cos (2*(j:ℝ)*halfAngle),
     4*radius*cosHalf*Real.sin (2*(j:ℝ)*halfAngle)) := by
  apply Prod.ext <;> simp [bCenter,orbit,angleRotation,Geometry.Basic.Rotation.apply,Construction.b0] <;> ring

theorem mCenter_formula (j : ℕ) : mCenter j =
    (4*radius*cosHalf^2*Real.cos ((2*(j:ℝ)+1)*halfAngle),
     4*radius*cosHalf^2*Real.sin ((2*(j:ℝ)+1)*halfAngle)) := by
  have he : (2*(j:ℝ)+1)*halfAngle = 2*(j:ℝ)*halfAngle+halfAngle := by ring
  apply Prod.ext <;>
    simp [mCenter,orbit,angleRotation,Geometry.Basic.Rotation.apply,Construction.mid,he,
      Real.cos_add,Real.sin_add,cosHalf,sinHalf] <;> ring

theorem orbit_a1 (j : ℕ) :
    orbit j (Construction.a1 cosHalf sinHalf radius) = aCenter (j+1) := by
  have hc : Real.cos (2*halfAngle)=2*cosHalf^2-1 := Real.cos_two_mul halfAngle
  have hs : Real.sin (2*halfAngle)=2*sinHalf*cosHalf := Real.sin_two_mul halfAngle
  have he : 2*((j+1:ℕ):ℝ)*halfAngle=2*(j:ℝ)*halfAngle+2*halfAngle := by push_cast; ring
  rw [aCenter_formula,he,Real.cos_add,Real.sin_add,hc,hs]
  apply Prod.ext <;> dsimp [orbit,angleRotation,Geometry.Basic.Rotation.apply,Construction.a1] <;> ring

theorem orbit_b1 (j : ℕ) :
    orbit j (Construction.b1 cosHalf sinHalf radius) = bCenter (j+1) := by
  have hc : Real.cos (2*halfAngle)=2*cosHalf^2-1 := Real.cos_two_mul halfAngle
  have hs : Real.sin (2*halfAngle)=2*sinHalf*cosHalf := Real.sin_two_mul halfAngle
  have he : 2*((j+1:ℕ):ℝ)*halfAngle=2*(j:ℝ)*halfAngle+2*halfAngle := by push_cast; ring
  rw [bCenter_formula,he,Real.cos_add,Real.sin_add,hc,hs]
  apply Prod.ext <;> dsimp [orbit,angleRotation,Geometry.Basic.Rotation.apply,Construction.b1] <;> ring

theorem aCenter_present (j : ℕ) (hj : j ≤ 7) : ∃ i : Fin 22, centers i=aCenter j := by
  by_cases h : j<7
  · exact ⟨aIndex ⟨j,h⟩,centers_aIndex ⟨j,h⟩⟩
  · have he : j=7 := by omega
    subst j
    refine ⟨aIndex 0, ?_⟩
    rw [centers_aIndex]
    simp [aCenter,orbit_zero,orbit_seven]

theorem bCenter_present (j : ℕ) (hj : j ≤ 7) : ∃ i : Fin 22, centers i=bCenter j := by
  by_cases h : j<7
  · exact ⟨bIndex ⟨j,h⟩,centers_bIndex ⟨j,h⟩⟩
  · have he : j=7 := by omega
    subst j
    refine ⟨bIndex 0, ?_⟩
    rw [centers_bIndex]
    simp [bCenter,orbit_zero,orbit_seven]

/-- All six local labels transport to the actual 22 labels, including sector 6. -/
theorem orbit_local_present (j : Fin 7) (k : Fin 6) :
    ∃ i : Fin 22, centers i=orbit j.val (Construction.localCenters cosHalf sinHalf radius k) := by
  fin_cases k
  · exact ⟨0,by simp [Construction.localCenters,orbit_origin]⟩
  · simpa [Construction.localCenters,aCenter] using aCenter_present j.val (by omega)
  · simpa [Construction.localCenters,orbit_a1] using aCenter_present (j.val+1) (by omega)
  · simpa [Construction.localCenters,bCenter] using bCenter_present j.val (by omega)
  · simpa [Construction.localCenters,orbit_b1] using bCenter_present (j.val+1) (by omega)
  · exact ⟨mIndex j,by simp [Construction.localCenters,mCenter]⟩

def nextSector (j : Fin 7) : Fin 7 := ⟨(j.val+1)%7, Nat.mod_lt _ (by norm_num)⟩

def sectorIndex (j : Fin 7) : Fin 6 → Fin 22 :=
  ![0,aIndex j,aIndex (nextSector j),bIndex j,bIndex (nextSector j),mIndex j]

theorem aCenter_wrap (j : ℕ) (hj : j≤7) : aCenter (j%7)=aCenter j := by
  by_cases h : j<7
  · rw [Nat.mod_eq_of_lt h]
  · have he : j=7 := by omega
    subst j
    norm_num
    simp [aCenter,orbit_zero,orbit_seven]

theorem bCenter_wrap (j : ℕ) (hj : j≤7) : bCenter (j%7)=bCenter j := by
  by_cases h : j<7
  · rw [Nat.mod_eq_of_lt h]
  · have he : j=7 := by omega
    subst j
    norm_num
    simp [bCenter,orbit_zero,orbit_seven]

theorem sectorIndex_binding (j : Fin 7) (k : Fin 6) :
    centers (sectorIndex j k)=orbit j.val (Construction.localCenters cosHalf sinHalf radius k) := by
  fin_cases k
  · simp [sectorIndex,Construction.localCenters,orbit_origin]
  · simp [sectorIndex,Construction.localCenters,aCenter]
  · change centers (aIndex (nextSector j))=
      orbit j.val (Construction.a1 cosHalf sinHalf radius)
    rw [centers_aIndex,orbit_a1]
    change aCenter ((j.val+1)%7)=aCenter (j.val+1)
    exact aCenter_wrap (j.val+1) (by omega)
  · simp [sectorIndex,Construction.localCenters,bCenter]
  · change centers (bIndex (nextSector j))=
      orbit j.val (Construction.b1 cosHalf sinHalf radius)
    rw [centers_bIndex,orbit_b1]
    change bCenter ((j.val+1)%7)=bCenter (j.val+1)
    exact bCenter_wrap (j.val+1) (by omega)
  · simp [sectorIndex,Construction.localCenters,mCenter]

/-- Exactly 7 times 4 faces, in the order used by the offline certificate generator. -/
def faces (f : Fin 28) (k : Fin 3) : Fin 22 :=
  sectorIndex ⟨f.val/4,by have := f.isLt; omega⟩
    (Construction.localFace ⟨f.val%4,Nat.mod_lt _ (by norm_num)⟩ k)

def faceLabels : List (ℕ × ℕ × ℕ) :=
  List.ofFn (fun f : Fin 28 => ((faces f 0).val,(faces f 1).val,(faces f 2).val))

theorem faceLabels_binding : faceLabels =
    [(0,1,2),(1,15,2),(1,8,15),(2,15,9),
     (0,2,3),(2,16,3),(2,9,16),(3,16,10),
     (0,3,4),(3,17,4),(3,10,17),(4,17,11),
     (0,4,5),(4,18,5),(4,11,18),(5,18,12),
     (0,5,6),(5,19,6),(5,12,19),(6,19,13),
     (0,6,7),(6,20,7),(6,13,20),(7,20,14),
     (0,7,1),(7,21,1),(7,14,21),(1,21,8)] := by
  decide +kernel

/-- The two anchors in each sector are ordered as in geometry.drawing(). -/
def anchors (e : Fin 14) : Point :=
  if e.val%2=0 then orbit (e.val/2) (Construction.anchor cosHalf sinHalf radius)
  else orbit (e.val/2+1) (Construction.anchorBefore cosHalf sinHalf radius)

def anchorOwners (e : Fin 14) : Fin 22 × Fin 22 :=
  let j : Fin 7 := ⟨e.val/2,by have := e.isLt; omega⟩
  if e.val%2=0 then (bIndex j,mIndex j)
  else (mIndex j,bIndex (nextSector j))

def anchorOwnerLabels : List (ℕ × ℕ) :=
  List.ofFn (fun e : Fin 14 => ((anchorOwners e).1.val,(anchorOwners e).2.val))

theorem anchorOwnerLabels_binding : anchorOwnerLabels =
    [(8,15),(15,9),(9,16),(16,10),(10,17),(17,11),(11,18),
     (18,12),(12,19),(19,13),(13,20),(20,14),(14,21),(21,8)] := by
  decide +kernel

theorem orbit_succ (j : ℕ) (p : Point) :
    orbit (j+1) p=orbit j ((angleRotation (2*halfAngle)).apply p) := by
  have he : 2*((j+1:ℕ):ℝ)*halfAngle=2*(j:ℝ)*halfAngle+2*halfAngle := by
    push_cast
    ring
  apply Prod.ext <;>
    simp only [orbit,angleRotation,Geometry.Basic.Rotation.apply,he,Real.cos_add,Real.sin_add] <;> ring

theorem orbit_anchorAfter (j : ℕ) :
    orbit j (Construction.anchorAfter cosHalf sinHalf radius)=
      orbit (j+1) (Construction.anchorBefore cosHalf sinHalf radius) := by
  rw [orbit_succ]
  congr 1
  have hs : sinHalf^2=1-cosHalf^2 := by linarith [halfAngle_unit]
  have hc2 : Real.cos (2*halfAngle)=2*cosHalf^2-1 := Real.cos_two_mul halfAngle
  have hs2 : Real.sin (2*halfAngle)=2*sinHalf*cosHalf := Real.sin_two_mul halfAngle
  apply Prod.ext <;>
    (dsimp [angleRotation,Geometry.Basic.Rotation.apply,Construction.anchorAfter,Construction.anchorBefore]
     rw [hc2,hs2])
  · ring_nf
    simp only [hs]
    ring
  · ring

end
end DiskCovering.N22.Root
