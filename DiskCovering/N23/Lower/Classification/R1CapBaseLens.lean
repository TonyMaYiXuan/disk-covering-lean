module

public import DiskCovering.N23.Lower.Classification.R1CapCompression

@[expose] public section

/-! The remaining one-face cap base has two different selected owners.
Its two OII faces, its OOI face, its original OOO cap, and its two wheel
faces are kept as six original faces of the same diagram.  In particular
the shallow point and deep point in the three bridge inequalities below
are shared physical points.  No joint-envelope inequality is postulated.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover (shared_edge_energy)
open DiskCovering.Geometry.Basic (length vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover}

namespace B14Ear
variable (E : D.B14Ear)

def baseShallow (hq : D.outsideCentral.card=0) : Fin D.m:=
  D.centralBoundary.vertex (E.baseFan hq)
def leftShallow (hq : D.outsideCentral.card=0) : Fin D.m:=
  D.centralBoundary.vertex (previous D.centralBoundary (E.baseFan hq))
def rightShallow (hq : D.outsideCentral.card=0) : Fin D.m:=
  D.centralBoundary.vertex (finRotate D.centralBoundary.size (E.baseFan hq))

theorem baseFan_one_supports (hq : D.outsideCentral.card=0)
    (hf : D.fanLength (E.baseFan hq)=1) :
    D.supportOwner (previous D.centralBoundary (E.baseFan hq))=E.index 0 ∧
      D.supportOwner (E.baseFan hq)=E.index 2 := by
  let i:=E.baseFan hq
  let k:=E.baseOffset hq
  have hk : k.val=0 := by have h:=k.isLt;change k.val<D.fanLength i at h;omega
  have hfirst : k.castSucc=0 := Fin.ext hk
  have hlast : k.succ=Fin.last (D.fanLength i) := by apply Fin.ext;simp [hk,hf,i]
  have h0 : E.fanOwner hq i 0=0 := by
    rw [←hfirst]
    exact E.basePosition_spec hq
  have h2 : E.fanOwner hq i (Fin.last (D.fanLength i))=1 := by
    rw [←hlast,E.fanOwner_next,E.basePosition_spec]
    decide
  constructor
  · apply D.owner_injective
    rw [←D.fanOwner_first hq i,←E.fanOwner_label,h0]
    change E.original (DiskCovering.N23.Lower.Classification.PeeledFourteen.gamma 0)=E.original 0
    rw [show DiskCovering.N23.Lower.Classification.PeeledFourteen.gamma (0 : Fin 13)=0 by decide]
  · apply D.owner_injective
    rw [←D.fanOwner_last hq i,←E.fanOwner_label,h2]
    change E.original (DiskCovering.N23.Lower.Classification.PeeledFourteen.gamma 1)=E.original 2
    rw [show DiskCovering.N23.Lower.Classification.PeeledFourteen.gamma (1 : Fin 13)=2 by decide]

theorem baseFan_one_face_vertices (hq : D.outsideCentral.card=0)
    (_hf : D.fanLength (E.baseFan hq)=1) :
    (E.face 0).val={E.baseShallow hq,E.original 0,E.original 2} := by
  let i:=E.baseFan hq
  let k:=E.baseOffset hq
  have h0 : E.fanOwner hq i k.castSucc=0:=E.basePosition_spec hq
  have h1 : E.fanOwner hq i k.succ=1 := by rw [E.fanOwner_next,h0];decide
  have he : D.fanFace i k=E.face 0 := by rw [E.fanFace_eq hq,h0]
  have hv:=E.fanFace_vertices hq i k
  rw [he,h0,h1] at hv
  simpa only [baseShallow,i,owner,
    show DiskCovering.N23.Lower.Classification.PeeledFourteen.gamma (0 : Fin 13)=0 by decide,
    show DiskCovering.N23.Lower.Classification.PeeledFourteen.gamma (1 : Fin 13)=2 by decide] using hv

theorem baseFan_one_support_face_vertices (hq : D.outsideCentral.card=0)
    (hf : D.fanLength (E.baseFan hq)=1) :
    (D.centralBoundary.outsideFace (previous D.centralBoundary (E.baseFan hq))).val=
        {E.leftShallow hq,E.baseShallow hq,E.original 0} ∧
    (D.centralBoundary.outsideFace (E.baseFan hq)).val=
        {E.baseShallow hq,E.rightShallow hq,E.original 2} := by
  have he:=E.baseFan_one_supports hq hf
  constructor
  · rw [D.support_face_vertices,he.1,next_previous]
    rfl
  · rw [D.support_face_vertices,he.2]
    rfl

theorem baseFan_one_inside_face_vertices (hq : D.outsideCentral.card=0)
    (hz : D.centralDeep.card=1) (hm : D.rootDegree=D.centralShell.card) :
    (D.centralBoundary.insideFace (previous D.centralBoundary (E.baseFan hq))).val=
        {D.centralRoot.val,E.leftShallow hq,E.baseShallow hq} ∧
    (D.centralBoundary.insideFace (E.baseFan hq)).val=
        {D.centralRoot.val,E.baseShallow hq,E.rightShallow hq} := by
  constructor
  · rw [D.wheel_insideFace_vertices hz hm,next_previous]
    rfl
  · rw [D.wheel_insideFace_vertices hz hm]
    rfl

def capLocalLabel (hq : D.outsideCentral.card=0) : Fin 7→Fin D.m:=
  ![D.centralRoot.val,E.leftShallow hq,E.baseShallow hq,E.rightShallow hq,
    E.original 0,E.original 1,E.original 2]

def capLocalFace (hq : D.outsideCentral.card=0) : Fin 6→D.Face:=
  ![D.centralBoundary.insideFace (previous D.centralBoundary (E.baseFan hq)),
    D.centralBoundary.insideFace (E.baseFan hq),
    D.centralBoundary.outsideFace (previous D.centralBoundary (E.baseFan hq)),
    D.centralBoundary.outsideFace (E.baseFan hq),E.face 0,E.cap]

def capLocalTriangle : Fin 6→Fin 3→Fin 7:=
  ![![0,1,2],![0,2,3],![1,2,4],![2,3,6],![2,4,6],![4,5,6]]

theorem capLocalFace_vertices (hq : D.outsideCentral.card=0)
    (hf : D.fanLength (E.baseFan hq)=1) (hz : D.centralDeep.card=1)
    (hm : D.rootDegree=D.centralShell.card) (f : Fin 6) :
    (E.capLocalFace hq f).val=
      {E.capLocalLabel hq (capLocalTriangle f 0),
        E.capLocalLabel hq (capLocalTriangle f 1),
        E.capLocalLabel hq (capLocalTriangle f 2)} := by
  have hi:=E.baseFan_one_inside_face_vertices hq hz hm
  have ho:=E.baseFan_one_support_face_vertices hq hf
  have hb:=E.baseFan_one_face_vertices hq hf
  have hc:=E.cap_vertices
  fin_cases f
  · simpa [capLocalFace,capLocalLabel,capLocalTriangle] using hi.1
  · simpa [capLocalFace,capLocalLabel,capLocalTriangle] using hi.2
  · simpa [capLocalFace,capLocalLabel,capLocalTriangle] using ho.1
  · simpa [capLocalFace,capLocalLabel,capLocalTriangle] using ho.2
  · simpa [capLocalFace,capLocalLabel,capLocalTriangle] using hb
  · simpa [capLocalFace,capLocalLabel,capLocalTriangle] using hc

/-- All six witnesses and their empty-circle inequalities belong to the
original configuration.  The same `capLocalLabel` is used in every face.
-/
theorem capLocalFace_circles (hq : D.outsideCentral.card=0)
    (hf : D.fanLength (E.baseFan hq)=1) (hz : D.centralDeep.card=1)
    (hm : D.rootDegree=D.centralShell.card) (f : Fin 6) :
    (∀ j : Fin 3,sqDist (D.witness (E.capLocalFace hq f))
        (D.center (E.capLocalLabel hq (capLocalTriangle f j)))≤D.rho^2) ∧
    (∀ j k : Fin 3,sqDist (D.witness (E.capLocalFace hq f))
        (D.center (E.capLocalLabel hq (capLocalTriangle f j)))=
      sqDist (D.witness (E.capLocalFace hq f))
        (D.center (E.capLocalLabel hq (capLocalTriangle f k)))) ∧
    (∀ j : Fin 3,∀ a : Fin D.m,sqDist (D.witness (E.capLocalFace hq f))
        (D.center (E.capLocalLabel hq (capLocalTriangle f j)))≤
      sqDist (D.witness (E.capLocalFace hq f)) (D.center a)) := by
  have hmemb (j : Fin 3) : E.capLocalLabel hq (capLocalTriangle f j)∈
      (E.capLocalFace hq f).val := by
    rw [E.capLocalFace_vertices hq hf hz hm]
    fin_cases j <;> simp
  exact ⟨fun j=>D.witness_rods _ (hmemb j),
    fun j k=>D.witness_equal_distance _ (hmemb j) (hmemb k),
    fun j a=>D.witness_empty_circle _ (hmemb j) a⟩

def capBaseEnergy (hq : D.outsideCentral.card=0) : ℝ:=
  sqDist (D.center (E.leftShallow hq)) (D.center (E.baseShallow hq))+
    sqDist (D.center (E.baseShallow hq)) (D.center (E.rightShallow hq))+
    sqDist (D.center (E.original 0)) (D.center (E.original 2))+
    (max (length (vsub (D.center D.centralRoot.val) (D.center (E.original 0)))-2*D.rho) 0)^2+
    (max (length (vsub (D.center D.centralRoot.val) (D.center (E.original 2)))-2*D.rho) 0)^2+
    (max (length (vsub (D.center (E.baseShallow hq)) (D.center (E.original 1)))-2*D.rho) 0)^2

theorem capBaseEnergy_le (hq : D.outsideCentral.card=0)
    (hf : D.fanLength (E.baseFan hq)=1) (hz : D.centralDeep.card=1)
    (hm : D.rootDegree=D.centralShell.card) : E.capBaseEnergy hq≤12*D.rho^2 := by
  have hsupport:=E.baseFan_one_supports hq hf
  have hleft:=D.rim_bridge_energy (previous D.centralBoundary (E.baseFan hq))
  have hright:=D.rim_bridge_energy (E.baseFan hq)
  rw [D.wheel_rimInsideThird hz hm,hsupport.1,next_previous] at hleft
  rw [D.wheel_rimInsideThird hz hm,hsupport.2] at hright
  have hbase:=(DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.shared_edge_energy D) (E.face 0) E.cap
    (show E.original 0∈(E.face 0).val by rw [E.baseFan_one_face_vertices hq hf];simp)
    (show E.original 2∈(E.face 0).val by rw [E.baseFan_one_face_vertices hq hf];simp)
    (show E.baseShallow hq∈(E.face 0).val by rw [E.baseFan_one_face_vertices hq hf];simp)
    (show E.original 0∈E.cap.val by rw [E.cap_vertices];simp)
    (show E.original 2∈E.cap.val by rw [E.cap_vertices];simp)
    (show E.original 1∈E.cap.val by rw [E.cap_vertices];simp)
  dsimp only [capBaseEnergy,baseShallow,leftShallow,rightShallow,original]
    at hleft hright hbase ⊢
  linarith only [hleft,hright,hbase]

end B14Ear

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
