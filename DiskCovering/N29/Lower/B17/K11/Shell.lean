module

public import DiskCovering.N29.Lower.B17.K11.Rim
public import DiskCovering.N29.Lower.B17.K11.Moments

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
open DiskCovering.N29.Lower.B17.Classification.SeventeenEleven (MarkedRing ringDebit ringFace)
open DiskCovering.N29.Lower.Classification (CappedMinimum LabelTriple Orientation PhysicalDiagram Rim positiveOwners tripleArea tripleEdges)
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Geometry.Rod.TwoLayerBoundaryCount Exact.Interval
open scoped Classical BigOperators
noncomputable section
variable {k : ℕ}
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem positive_edge {t : LabelTriple n} {i j k : Fin n}
    (verts : ({t.1,t.2.1,t.2.2}:Finset (Fin n))={i,j,k})
    (a : t.1≠t.2.1) (b : t.1≠t.2.2) (c : t.2.1≠t.2.2)
    (pos : 0<tripleArea d t) (sign : 0<orient (d i) (d j) (d k)) :
    (i,j)∈tripleEdges t := by
  obtain ⟨x,y,z⟩ := t
  change ({x,y,z}:Finset (Fin n))={i,j,k} at verts
  change x≠y at a; change x≠z at b; change y≠z at c
  change 0<orient (d x) (d y) (d z) at pos
  change (i,j)∈({(x,y),(y,z),(z,x)}:Finset (Fin n×Fin n))
  have mem (v : Fin n) (hv : v∈({x,y,z}:Finset (Fin n))) : v=i ∨ v=j ∨ v=k := by
    rw [verts] at hv
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hv
  have hx := mem x (by simp)
  have hy := mem y (by simp)
  have hz := mem z (by simp)
  have rev1 : ¬0<orient (d i) (d k) (d j) := by rw [Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.orient_swap]; linarith
  have rev2 : ¬0<orient (d k) (d j) (d i) := by rwa [Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.orient_rotate (d i) (d k) (d j)]
  have rev3 : ¬0<orient (d j) (d i) (d k) := by rwa [Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.orient_rotate (d k) (d j) (d i)]
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  grind

def shellHit (B : FaceBox) (T : Original D Q) (i : Fin 11) : Prop :=
  let Z := scaled d
  let a := Z (T.v i)
  let b := Z (T.v (finRotate 11 i))
  let o := Z (T.o i)
  Contains B.old (length a) ∧ Contains B.new (length b) ∧ Contains B.hold (length o) ∧
    Contains B.angleOld (Geometry.Basic.SignedAngle.value a o) ∧ Contains B.angleNew (Geometry.Basic.SignedAngle.value b o)

theorem ring_shell_price (T : MarkedRing D Q k) (L : CappedMinimum 29 n r d)
    (full : Q=Finset.univ \ positiveOwners d) (a : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (a.val f)) (i : Fin k) :
    let Z := scaled d
    let j := finRotate k i
    let v := Z (T.v i)
    let w := Z (T.v j)
    let o := Z (T.o i)
    ringShellNet a T i=shellLocal (decide (i∈T.marked)) (decide (j∈T.marked))
      (length o) (length v) (length w) (Geometry.Basic.SignedAngle.value v o) (Geometry.Basic.SignedAngle.value w o)
      (length (vsub v (Z T.x))) (sqNorm (Z T.x)) := by
  let j := finRotate k i
  let f := ringFace T i
  have ab : T.v j≠T.v i := T.labels.1.ne (T.step_ne i).symm
  have owns := T.labels.2.2.1 i
  have non (u : Fin k) : T.v u∉positiveOwners d := by
    have s := Finset.mem_image_of_mem T.v (Finset.mem_univ u)
    rw [T.labels.2.1] at s
    have q : T.v u ∈ Q := (Finset.mem_filter.mp s).1
    have m := (congrArg (fun S : Finset (Fin n) => T.v u ∈ S) full).mp q
    exact (Finset.mem_sdiff.mp m).2
  have ao : T.v j≠T.o i := fun eq => non j (eq ▸ owns)
  have bo : T.v i≠T.o i := fun eq => non i (eq ▸ owns)
  have mem : f∈D.labels.1 := T.labels.2.2.2 i
  have eq : f=({T.v j,T.v i,T.o i}:Finset (Fin n)) := by simp [f,ringFace,j,Finset.insert_comm]
  obtain ⟨_,_,_,_,_,_,nz⟩ := D.incidences.recurs.physical_triangle L mem
    (i:=T.v j) (j:=T.v i) (k:=T.o i) (by rw [eq];simp) (by rw [eq];simp) (by rw [eq];simp) ab ao bo
  have sig : 0<orient (d (T.v j)) (d (T.v i)) (d (T.o i)) := lt_of_le_of_ne (T.oriented i) nz.symm
  obtain ⟨verts,e1,e2,e3⟩ := a.property.1 ⟨f,mem⟩
  have edge := positive_edge (t:=a.val ⟨f,mem⟩) (verts.trans eq) e1 e2 e3 (pos _) sig
  have fl := flux_on_edge D a T.x ab ao bo _ mem eq edge
  have marked (t : Fin k) : (T.v t∈neighbors D.labels.1 T.x) ↔ t∈T.marked := by rw [T.marks];simp
  dsimp only
  unfold ringShellNet ringDebit
  rw [fl]
  simp only [flux,non i,non j,owns,not_true_eq_false,not_false_eq_true,and_false,true_and,
    false_and,ite_false,ite_true,zero_sub,sub_zero,atEdge,marked,shellLocal,decide_eq_true_eq]
  ring

theorem shell_price (T : Original D Q) (L : CappedMinimum 29 n r d)
    (full : Q=Finset.univ \ positiveOwners d) (a : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (a.val f)) (i : Fin 11) :
    let Z := scaled d
    let j := finRotate 11 i
    let v := Z (T.v i)
    let w := Z (T.v j)
    let o := Z (T.o i)
    shellNet a T i=shellLocal (decide (i∈T.marked)) (decide (j∈T.marked))
      (length o) (length v) (length w) (Geometry.Basic.SignedAngle.value v o) (Geometry.Basic.SignedAngle.value w o)
      (length (vsub v (Z T.x))) (sqNorm (Z T.x)) := by
  exact ring_shell_price (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Original.toMarked T) L full a pos i

theorem shell_physical (T : Original D Q) (B : FaceBox) (i : Fin 11) (hit : shellHit B T i)
    (old : i∈T.marked) :
    let Z := scaled d
    let X := Z T.x
    let V := Z (T.v i)
    let t := length (vsub V X)
    (B.old.lo:ℝ)-(eccentricity:ℝ)≤t ∧ t≤2 ∧ (length V-t)^2≤sqNorm X ∧ sqNorm X≤(eccentricity:ℝ)^2 := by
  let X := scaled d T.x
  let V := scaled d (T.v i)
  let t := length (vsub V X)
  have near := (Finset.mem_filter.mp (T.marks ▸ old)).2
  have right : t≤2 := T.mass.2.2.2.2.1 _ near
  have ecc : length X≤(eccentricity:ℝ) := T.mass.1
  have a := length_vsub_triangle V X (0,0)
  have b := length_vsub_triangle V (0,0) X
  rw [length_vsub_zero,length_vsub_zero] at a
  rw [length_vsub_zero,length_zero_vsub] at b
  change length V≤t+length X at a
  change t≤length V+length X at b
  have ab : |length V-t|≤length X := abs_le.mpr ⟨by linarith only [b],by linarith only [a]⟩
  have sq := pow_le_pow_left₀ (abs_nonneg _) ab 2
  have up := pow_le_pow_left₀ (length_nonneg _) ecc 2
  rw [sq_abs,length_sq] at sq
  rw [length_sq] at up
  exact ⟨by linarith only [hit.1.1,a,ecc],right,sq,up⟩

theorem shell_probe (T : Original D Q) (L : CappedMinimum 29 n r d)
    (full : Q=Finset.univ \ positiveOwners d) (a : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (a.val f)) (i : Fin 11)
    (old : i∈T.marked) (new : finRotate 11 i∈T.marked) (hit : shellHit markedProbe T i) :
    (7/10:ℝ)≤shellNet a T i := by
  rw [shell_price T L full a pos i]
  simp only [old,new,decide_true]
  have h := shell_sound marked_probe_run hit.1 hit.2.1 hit.2.2.1 hit.2.2.2.1 hit.2.2.2.2
    (fun _ => shell_physical T markedProbe i hit old)
  norm_num at h ⊢
  exact h

end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
