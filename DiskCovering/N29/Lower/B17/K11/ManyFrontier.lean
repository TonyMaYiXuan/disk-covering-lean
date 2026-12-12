module

public import DiskCovering.N29.Lower.B17.CompoundEar
public import DiskCovering.N29.Lower.B17.K11.ManyExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear.Many
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

def Exceptional (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) : Prop :=
  ∃ f∈owners D,(∀ i,f≠triangle D hb i) ∧ ∃ i j : Slot,ownerAt D hb i∈f ∧ ownerAt D hb j∈f ∧
    ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i) ∧ steps i j=3

theorem exceptional (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hn : n≤29) (no : ¬ Ordinary D hb) : Exceptional D hb := by
  let S := origins D hb
  let o := ownerAt D hb
  have oi := (rim17 D hb).1
  have O := (rim17 D hb).2.1
  have own (j : Slot) : o j∈positiveOwners d := O ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have lower : S.image (triangle D hb)⊆owners D := by
    intro f mem;obtain ⟨i,h,rfl⟩:=Finset.mem_image.mp mem
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).2,?_⟩
    intro v hv;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hv;exact own j
  have miss : ¬owners D⊆S.image (triangle D hb) := fun sub => no (Finset.Subset.antisymm sub lower)
  obtain ⟨f,hf,out⟩ := Finset.not_subset.mp miss
  obtain ⟨mem,sites⟩ := Finset.mem_filter.mp hf
  have unlike (i : Slot) : f≠triangle D hb i := fun eq => out (Finset.mem_image.mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ mem⟩,eq.symm⟩)
  refine ⟨f,hf,unlike,?_⟩
  by_contra unavailable
  have short (i j : Slot) (neq : o i≠o j) (fi : o i∈f) (fj : o j∈f) : close i j := by
    have adj := adjacent_of_face mem neq fi fj
    have limited (a b : Slot) (edge : o b∈neighbors D.labels.1 (o a)) (ma : o a∈f) (mb : o b∈f)
        (hi : steps a b≤3) : steps a b≤2 := by
      by_contra! low
      exact unavailable ⟨a,b,ma,mb,edge,by omega⟩
    exact decide_eq_true ((DiskCovering.N29.Lower.B17.Classification.SeventeenFourChord.short D hb L cap hn adj).imp (limited i j adj fi fj)
      (limited j i (neighbor_symm adj) fj fi))
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := Finset.card_eq_three.mp (D.incidences.faces f mem).1
  have label (v) (fv : v∈f) : ∃ i,o i=v := by
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp (O.symm ▸ sites fv);exact ⟨i,e⟩
  obtain ⟨a,rfl⟩ := label x (by rw [eq];simp)
  obtain ⟨b,rfl⟩ := label y (by rw [eq];simp)
  obtain ⟨c,rfl⟩ := label z (by rw [eq];simp)
  have am : o a∈f := by rw [eq];simp
  have bm : o b∈f := by rw [eq];simp
  have cm : o c∈f := by rw [eq];simp
  obtain ⟨i,co⟩ := triples a b c (fun e => xy (congrArg o e)) (fun e => xz (congrArg o e))
    (fun e => yz (congrArg o e)) (short a b xy am bm) (short a c xz am cm) (short b c yz bm cm)
  exact unlike i (by rw [triangle,co,eq];simp [o])

def Frontier (T : Original D Q) (hb : (positiveOwners d).card=17) : Prop :=
  (Exceptional D hb ∧ DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Row D hb) ∨ (Ordinary D hb ∧ (¬Certified scheduled) ∧ ∃ (E : Packet D hb) (a : Orientation D.labels),
    (∀ f,0<tripleArea d (a.val f)) ∧ ((∃ j,shellNet a T j < -(tol 1:ℝ)) ∨
     ∃ j∈kept (origins D hb),net a T E j < -(tol (if j∈origins D hb then 2 else 0):ℝ)))

theorem observed (T : Original D Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (L : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n=29)
    (hs : P.size=11) (q : Q.card=12) (full : Q=Finset.univ \ positiveOwners d) : Frontier T hb := by
  by_cases all : Ordinary D hb
  · apply Or.inr
    obtain ⟨E⟩ := packet D hb all
    obtain ⟨a,pos⟩ := D.incidences.recurs.original_orientation L
    refine ⟨all,?_,E,a,pos,failure T E P L cap hn hs q full a⟩
    intro gate;exact exclude gate T P L coarse cap hn hs q full all
  · have e := exceptional D hb L cap hn.le all
    obtain ⟨f,mem,_,i,j,ia,jb,_,three⟩ := e
    exact Or.inl ⟨exceptional D hb L cap hn.le all,DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.original D hb L cap hn.le mem ia jb three⟩
end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear.Many
