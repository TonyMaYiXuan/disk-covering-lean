module

public import DiskCovering.N29.Lower.B15.Four.Named
public import DiskCovering.N29.Lower.B15.Four.MeshPhysical
meta import DiskCovering.N29.Lower.B15.Four.Named
meta import DiskCovering.N29.Lower.B15.Four.MeshPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum FaceSet Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (hit)
open BigOperators B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped Classical BigOperators

def face (f : Fin 16) : Finset (Fin 14):=
  let t:=sortedCell.get f
  {t.1,t.2.1,t.2.2}
def inputFace (f : Fin 16) : Finset (Fin 14):=
  let t:=cell.get f
  {t.1,t.2.1,t.2.2}
def disk : FaceSet 14:=Finset.univ.image face

theorem indexed (f : Fin 16) : face f=inputFace f ∧
    let t:=sortedCell.get f
    t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2 := by
  exact (by native_decide : ∀ i : Fin 16,face i=inputFace i ∧
    let t:=sortedCell.get i
    t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2) f

theorem face_injective : Function.Injective face:=by
  exact (by native_decide : ∀ i j : Fin 16,face i=face j → i=j)
theorem budget_eq : (∑ f : Fin 16,(roles.get (faceRole.get f)).2.2.2)=budget:=by native_decide

theorem coefficients (f : Fin 16) (g : Fin 14→ℝ) :
    let t:=sortedCell.get f
    let w:=roles.get (faceRole.get f)
    (∑ j : Fin 4,(price.get j:ℝ)/100*(if deepId j∈face f then g (deepId j) else 0))=
      (w.1:ℝ)*g t.1/100+(w.2.1:ℝ)*g t.2.1/100+(w.2.2.1:ℝ)*g t.2.2/100 := by
  fin_cases f <;> norm_num [Fin.sum_univ_succ,deepId,face,price,roles,faceRole,sortedCell,Vector.get] <;> ring

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- A row match is a single injection of its fourteen true vertices mapping
the entire unoriented original 16-face row and its four price centers. -/
def Realizes (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) :=
  ∃ b : Fin 14 ↪ Fin n,(∀ j,b (deepId j)∈deepSet D Q) ∧
    disk.image (fun f=>f.image b)=central D Q

theorem once {b : Fin 14 ↪ Fin n} (cells : disk.image (fun f=>f.image b)=central D Q) :
    Function.Injective (fun i=> (face i).image b) ∧
      Finset.univ.image (fun i=>(face i).image b)=central D Q := by
  exact ⟨(Finset.image_injective b.injective).comp face_injective,by simpa only [disk,Finset.image_image,Function.comp_def] using cells⟩

theorem star_sum {b : Fin 14 ↪ Fin n} (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (all : Q∪positiveOwners d=Finset.univ) (j : Fin 4) (inQ : b (deepId j)∈deepSet D Q)
    (cells : disk.image (fun f=>f.image b)=central D Q) :
    (∑ i : Fin 16,if deepId j∈face i then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d ((face i).image b) (b (deepId j)) else 0)=2*Real.pi := by
  let z:=b (deepId j)
  have nz : z∉positiveOwners d:=Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp inQ).1
  have block : (central D Q).filter (fun f=>z∈f)=D.labels.1.filter (fun f=>z∈f):=by
    apply Finset.eq_of_subset_of_card_le
    · intro f hf;obtain ⟨fm,zm⟩:=Finset.mem_filter.mp hf
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp fm).1,zm⟩
    · rw [(original_degree D nz).2,(block_degree D A all inQ).2]
  obtain ⟨inj,onto⟩:=once cells
  have mem (i : Fin 16) : z∈(face i).image b ↔ deepId j∈face i:=
    by
      constructor
      · intro h;obtain ⟨t,tm,et⟩:=Finset.mem_image.mp h
        exact b.injective et ▸ tm
      · exact Finset.mem_image_of_mem b
  have sum:=DiskCovering.N29.Lower.Classification.OriginalAngles.star D M z nz
  rw [←block,Finset.sum_filter,←onto,Finset.sum_image inj.injOn] at sum
  simpa only [mem] using sum

noncomputable section
theorem bill (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (all : Q∪positiveOwners d=Finset.univ) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (hit : Realizes D Q) {s : ℝ} (sp : 0<s) (unit : s*r≤1) :
    (∑ f∈central D Q,DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d f)+(235/100)*(2*Real.pi)≤(budget:ℝ)/640000000 := by
  obtain ⟨b,deep,cells⟩:=hit
  let F:=fun i=>(face i).image b
  let ang:=fun (i : Fin 16) (j : Fin 4)=>if deepId j∈face i then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (F i) (b (deepId j)) else 0
  obtain ⟨inj,onto⟩:=once cells
  have charge (i : Fin 16) : DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d (F i)+(∑ j : Fin 4,(price.get j:ℝ)/100*ang i j)≤
      ((roles.get (faceRole.get i)).2.2.2:ℝ)/640000000 := by
    have member : F i∈central D Q:=onto ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have fm : F i∈D.labels.1:=(Finset.mem_filter.mp member).1
    let t:=sortedCell.get i
    have vv:= (indexed i).2
    have im : b t.1∈F i:=Finset.mem_image_of_mem _ (by simp [face,t])
    have jm : b t.2.1∈F i:=Finset.mem_image_of_mem _ (by simp [face,t])
    have km : b t.2.2∈F i:=Finset.mem_image_of_mem _ (by simp [face,t])
    have paid:=Mesh.sharpened (faceRole.get i) sp unit M T pos fm im jm km (b.injective.ne vv.1)
      (b.injective.ne vv.2.1) (b.injective.ne vv.2.2)
    have coeff:=coefficients i (fun z=>DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (F i) (b z))
    change (∑ j : Fin 4,(price.get j:ℝ)/100*ang i j)=_ at coeff
    rw [coeff]
    dsimp only at paid ⊢
    linarith only [paid]
  have full := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>charge i)
  have stars (j) : (∑ i : Fin 16,ang i j)=2*Real.pi:=star_sum M A all j (deep j) cells
  have mass : (∑ i : Fin 16,∑ j : Fin 4,(price.get j:ℝ)/100*ang i j)=(235/100)*(2*Real.pi):=by
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,stars]
    norm_num [Fin.sum_univ_succ,price,Vector.get]; ring
  have bsum : (∑ i : Fin 16,((roles.get (faceRole.get i)).2.2.2:ℝ))=(budget:ℝ):=by exact_mod_cast budget_eq
  rw [Finset.sum_add_distrib,mass,←Finset.sum_div,bsum] at full
  rw [←onto,Finset.sum_image inj.injOn]
  exact full
end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff
