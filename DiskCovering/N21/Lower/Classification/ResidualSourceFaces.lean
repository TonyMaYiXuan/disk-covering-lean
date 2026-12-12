module

public import DiskCovering.N21.Lower.Classification.SupportedLabels
public import DiskCovering.N21.Lower.Classification.B12Words
public import DiskCovering.N21.Lower.Classification.B13ResidualCyclicTransport
public import DiskCovering.N21.Lower.Classification.B14CyclicTransport

@[expose] public section

/-!
Literal source-face assembly for the four non-wheel residual families.
Every source vertex is one of the supplied physical centers, original
boundary owners, responsibility pins or original common face witnesses.
The input label records are constructed from the actual mixed annulus in
ResidualBranches; all continuous and numerical hypotheses are discharged
by the already proved source-specific residual theorems.
-/

namespace DiskCovering.N21.Lower.Classification.ResidualSourceFaces

open DiskCovering.N21.Lower.Residual
open scoped BigOperators
noncomputable section

variable {R : ℝ} {D : StrictVoronoiCover R}

namespace B12

variable {hB : D.B=12} (j : Fin 38)
    (L : SupportedLabels D hB (DiskCovering.N21.Lower.Classification.B12Words.step j))
    (F : D.Face) (hF : ∀ i∈({7,0,1} : Finset (Fin 8)),L.inner i∈F.val)

def faces (q : Fin 9) : D.Face :=
  if hq : q.val<8 then L.support ⟨q.val,hq⟩ else F

def incidences : DiskCovering.N21.Lower.Classification.B12CyclicTransport.Incidences
    (D:=D) (hB:=hB) (j:=j) (frame:=L.frame) (reversed:=L.reversed) where
  inner := L.inner
  faces := faces j L F
  face_mem := by
    intro q h
    by_cases hq : q.val<8
    · let i : Fin 8 := ⟨q.val,hq⟩
      have hm : DiskCovering.N21.Lower.Classification.B12CyclicTransport.guardIndex j i=
          DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark 12 (by decide) (DiskCovering.N21.Lower.Classification.B12Words.step j) i :=
        DiskCovering.N21.Lower.Classification.B12Words.source_mark_binding j i
      fin_cases h
      · simpa [DiskCovering.N21.Lower.Classification.B12CyclicTransport.layout,DiskCovering.N21.Lower.Classification.B12CyclicTransport.faceSite,
          DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site,faces,hq,i,hm,
          DiskCovering.N21.Lower.Classification.SupportedLabels.owner,DiskCovering.N21.Lower.Classification.CyclicBoundary.owner,
          DiskCovering.N21.Lower.Classification.GuardWordReindex.ownerIndex,DiskCovering.N21.Lower.Classification.CyclicBoundary.ownerIndex]
          using L.owner_mem i
      · simpa [DiskCovering.N21.Lower.Classification.B12CyclicTransport.layout,DiskCovering.N21.Lower.Classification.B12CyclicTransport.faceSite,
          DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site,faces,hq,i] using L.first_mem i
      · have hi : (q.val + 1) % 8 < 8 := Nat.mod_lt _ (by decide)
        simpa [DiskCovering.N21.Lower.Classification.B12CyclicTransport.layout, DiskCovering.N21.Lower.Classification.B12CyclicTransport.faceSite,
          DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site, faces, hq, i, hi, Fin.add_def] using L.second_mem i
    · fin_cases h
      · simpa [DiskCovering.N21.Lower.Classification.B12CyclicTransport.layout,DiskCovering.N21.Lower.Classification.B12CyclicTransport.faceSite,
          DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site,faces,hq] using hF 7 (by simp)
      · simpa [DiskCovering.N21.Lower.Classification.B12CyclicTransport.layout,DiskCovering.N21.Lower.Classification.B12CyclicTransport.faceSite,
          DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site,faces,hq] using hF 0 (by simp)
      · simpa [DiskCovering.N21.Lower.Classification.B12CyclicTransport.layout,DiskCovering.N21.Lower.Classification.B12CyclicTransport.faceSite,
          DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site,faces,hq] using hF 1 (by simp)

include hF in
theorem impossible (hR : R≤(upperRadius : ℝ)) : False :=
  DiskCovering.N21.Lower.Classification.B12CyclicTransport.impossible (incidences j L F hF) hR

end B12

namespace Separator

def index (g : Fin 3) (w : Fin 6888) : Fin 20664 :=
  ⟨g.val*6888+w.val,by omega⟩

@[simp] theorem index_group (g : Fin 3) (w : Fin 6888) :
    Residual.B13SeparatorData.group (index g w)=g := by
  apply Fin.ext
  simp only [index,Residual.B13SeparatorData.group]
  omega

@[simp] theorem index_word (g : Fin 3) (w : Fin 6888) :
    Residual.B13SeparatorData.word (index g w)=w := by
  apply Fin.ext
  simp only [index,Residual.B13SeparatorData.word]
  omega

def selected (g : Fin 3) (h : Fin 3) : Fin 8 :=
  ⟨Residual.B13SeparatorData.selectedFace g h.val,
    by fin_cases g <;> fin_cases h <;> norm_num [Residual.B13SeparatorData.selectedFace]⟩

variable {hB : D.B=13} (g : Fin 3) (w : Fin 6888)
    (L : SupportedLabels D hB (Residual.B13SeparatorData.steps w))
    (F : D.Face) (hF : ∀ h : Fin 3,L.inner (selected g h)∈F.val)

def faces (q : Fin 9) : D.Face :=
  if hq : q.val<8 then L.support ⟨q.val,hq⟩ else F

def incidences : B13ResidualCyclicTransport.Separator.Incidences
    (D:=D) (hB:=hB) (j:=index g w) (frame:=L.frame) (reversed:=L.reversed) where
  inner := L.inner
  faces := faces w L F
  face_mem := by
    intro q h
    by_cases hq : q.val<8
    · let i : Fin 8 := ⟨q.val,hq⟩
      fin_cases h
      · simpa [B13Transport.Separator.layout,B13Transport.Separator.faceSite,
          DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site,faces,hq,i,Residual.B13SeparatorData.mark,
          DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark,DiskCovering.N21.Lower.Classification.SupportedLabels.owner,DiskCovering.N21.Lower.Classification.CyclicBoundary.owner,
          DiskCovering.N21.Lower.Classification.GuardWordReindex.ownerIndex,DiskCovering.N21.Lower.Classification.CyclicBoundary.ownerIndex]
          using L.owner_mem i
      · simpa [B13Transport.Separator.layout,B13Transport.Separator.faceSite,
          DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site,faces,hq,i] using L.first_mem i
      · have hi : (q.val + 1) % 8 < 8 := Nat.mod_lt _ (by decide)
        simpa [B13Transport.Separator.layout, B13Transport.Separator.faceSite,
          DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site, faces, hq, i, hi, Fin.add_def] using L.second_mem i
    · have hs : Residual.B13SeparatorData.selectedFace g h.val < 8 := (selected g h).isLt
      simpa [B13Transport.Separator.layout,B13Transport.Separator.faceSite,
        DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site,faces,hq,selected,hs] using hF h

include hF in
theorem impossible (hR : R≤(upperRadius : ℝ)) : False :=
  B13ResidualCyclicTransport.Separator.impossible (incidences g w L F hF) hR

end Separator

namespace Ear

variable {hB : D.B=13} (w : Fin 1113)
    (L : SupportedLabels D hB (Residual.B13EarData.steps w))
    (F : D.Face) (hF : ∀ i∈({6,0,1} : Finset (Fin 7)),L.inner i∈F.val)

def faces (q : Fin 8) : D.Face :=
  if hq : q.val<7 then L.support ⟨q.val,hq⟩ else F

def incidences : B13ResidualCyclicTransport.Ear.Incidences
    (D:=D) (hB:=hB) (j:=w) (frame:=L.frame) (reversed:=L.reversed) where
  inner := L.inner
  faces := faces w L F
  face_mem := by
    intro q h
    by_cases hq : q.val<7
    · let i : Fin 7 := ⟨q.val,hq⟩
      fin_cases h
      · simpa [B13Transport.Ear.layout,B13Transport.Ear.faceSite,
          DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site,faces,hq,i,Residual.B13EarData.mark,
          DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark,DiskCovering.N21.Lower.Classification.SupportedLabels.owner,DiskCovering.N21.Lower.Classification.CyclicBoundary.owner,
          DiskCovering.N21.Lower.Classification.GuardWordReindex.ownerIndex,DiskCovering.N21.Lower.Classification.CyclicBoundary.ownerIndex]
          using L.owner_mem i
      · simpa [B13Transport.Ear.layout,B13Transport.Ear.faceSite,
          DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site,faces,hq,i] using L.first_mem i
      · have hi : (q.val + 1) % 7 < 7 := Nat.mod_lt _ (by decide)
        simpa [B13Transport.Ear.layout, B13Transport.Ear.faceSite,
          DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site, faces, hq, i, hi, Fin.add_def] using L.second_mem i
    · fin_cases h
      · simpa [B13Transport.Ear.layout,B13Transport.Ear.faceSite,
          DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site,faces,hq] using hF 6 (by simp)
      · simpa [B13Transport.Ear.layout,B13Transport.Ear.faceSite,
          DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site,faces,hq] using hF 0 (by simp)
      · simpa [B13Transport.Ear.layout,B13Transport.Ear.faceSite,
          DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site,faces,hq] using hF 1 (by simp)

include hF in
theorem impossible (hR : R≤(upperRadius : ℝ)) : False :=
  B13ResidualCyclicTransport.Ear.impossible (incidences w L F hF) hR

end Ear

namespace B14Seven

def index (g : Fin 4) (w : Fin 4950) : Fin 19800 :=
  ⟨g.val*4950+w.val,by omega⟩

@[simp] theorem index_kernel (g : Fin 4) (w : Fin 4950) :
    Residual.B14K7Data.kernel (index g w)=g := by
  apply Fin.ext
  simp only [index,Residual.B14K7Data.kernel]
  omega

@[simp] theorem index_word (g : Fin 4) (w : Fin 4950) :
    Residual.B14K7Data.word (index g w)=w := by
  apply Fin.ext
  simp only [index,Residual.B14K7Data.word]
  omega

variable {hB : D.B=14} (g : Fin 4) (w : Fin 4950)
    (L : SupportedLabels D hB (Residual.B14K7Data.steps w))
    (F : Fin 5→D.Face)
    (hF : ∀ (f : Fin 5) (h : Fin 3),
      L.inner (Residual.B14K7Data.innerVertex g f.val h.val)∈(F f).val)

def faces (q : Fin 12) : D.Face :=
  if hq : q.val<7 then L.support ⟨q.val,hq⟩ else F ⟨q.val-7,by omega⟩

def incidences : B14CyclicTransport.K7.Incidences
    (D:=D) (hB:=hB) (j:=index g w) (frame:=L.frame) (reversed:=L.reversed) where
  inner := L.inner
  faces := faces w L F
  face_mem := by
    intro q h
    by_cases hq : q.val<7
    · let i : Fin 7 := ⟨q.val,hq⟩
      fin_cases h
      · simpa [DiskCovering.N21.Lower.Classification.B14K7Transport.layout,DiskCovering.N21.Lower.Classification.B14K7Transport.faceSite,
          DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site,faces,hq,i,Residual.B14K7Data.mark,
          DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark,DiskCovering.N21.Lower.Classification.SupportedLabels.owner,DiskCovering.N21.Lower.Classification.CyclicBoundary.owner,
          DiskCovering.N21.Lower.Classification.GuardWordReindex.ownerIndex,DiskCovering.N21.Lower.Classification.CyclicBoundary.ownerIndex]
          using L.owner_mem i
      · simpa [DiskCovering.N21.Lower.Classification.B14K7Transport.layout,DiskCovering.N21.Lower.Classification.B14K7Transport.faceSite,
          DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site,faces,hq,i] using L.first_mem i
      · have hi : (q.val + 1) % 7 < 7 := Nat.mod_lt _ (by decide)
        simpa [DiskCovering.N21.Lower.Classification.B14K7Transport.layout, DiskCovering.N21.Lower.Classification.B14K7Transport.faceSite,
          DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site, faces, hq, i, hi, Fin.add_def] using L.second_mem i
    · let f : Fin 5 := ⟨q.val-7,by omega⟩
      have hs : (Residual.B14K7Data.innerVertex g f.val h.val).val<7 :=
        (Residual.B14K7Data.innerVertex g f.val h.val).isLt
      simpa [DiskCovering.N21.Lower.Classification.B14K7Transport.layout,DiskCovering.N21.Lower.Classification.B14K7Transport.faceSite,
        DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site,faces,hq,f,hs] using hF f h

include hF in
theorem impossible (hR : R≤(upperRadius : ℝ)) : False :=
  B14CyclicTransport.K7.impossible (incidences g w L F hF) hR

end B14Seven
end
end DiskCovering.N21.Lower.Classification.ResidualSourceFaces
