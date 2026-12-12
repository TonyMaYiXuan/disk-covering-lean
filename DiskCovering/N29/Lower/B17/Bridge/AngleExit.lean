module

public import DiskCovering.N29.Lower.B17.Bridge.AnnularAngle

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven DiskCovering.N29.Lower.Classification.OriginalAngles DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {Q : Finset (Fin n)}

def RemainingAngle (D : PhysicalDiagram d mark r) (z p : Fin n) : Prop :=
  ∀ A∈positiveOwners d,∀ B∈positiveOwners d,A≠B →
    ({z,p,A}:Finset (Fin n))∈D.labels.1 → ({z,p,B}:Finset (Fin n))∈D.labels.1 →
    let leaf := sideFaces D.labels.1 (positiveOwners d) z
    let bridges : Finset (Finset (Fin n)) := {{z,p,A},{z,p,B}}
    (∑ f∈row D 2\leaf,innerAngle d f)+omega (scaled d p) (scaled d A) (scaled d z) (scaled d B)-
      (∑ f∈row D 1\bridges,ownerAngle d f)=2*Real.pi

theorem remaining_angle (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) (hn : n=29) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (A : Autonomous d mark r D.labels Q) (short : K10.Classification.SeventeenTen.BridgeEars.short D hb)
    {z p : Fin n} (zo : z∉positiveOwners d) (po : p∉positiveOwners d) (zp : z≠p)
    (mass : (sideFaces D.labels.1 (positiveOwners d) z).card+2=(neighbors D.labels.1 z).card) :
    Star D z p ∧ RemainingAngle D z p := by
  have actual := star D M zo po zp mass
  refine ⟨actual,?_⟩
  intro a ao b bo ab lf rf
  let O := positiveOwners d
  let L : Finset (Fin n) := {z,p,a}
  let R : Finset (Fin n) := {z,p,b}
  let sides := sideFaces D.labels.1 O z
  let flanks : Finset (Finset (Fin n)) := {L,R}
  have za : z≠a := fun e => zo (e.symm ▸ ao)
  have pa : p≠a := fun e => po (e.symm ▸ ao)
  have lr : L≠R := by
    intro e;have inR : a∈R := e ▸ (by simp [L] : a∈L)
    simp [R,za.symm,pa.symm,ab] at inR
  have out (k : Fin n) (own : k∈O) : ({z,p,k}:Finset (Fin n))∩O={k} := by
    ext x;simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl|rfl|e,h⟩
      · exact (zo h).elim
      · exact (po h).elim
      · exact e
    · rintro rfl;exact ⟨Or.inr (Or.inr rfl),own⟩
  have inner (f : Finset (Fin n)) (h : f∈sides) : f\O={z} ∧ f∩O=f.erase z := by
    obtain ⟨_,zf,only⟩ := Finset.mem_filter.mp h
    constructor
    · ext v
      simp only [Finset.mem_sdiff,Finset.mem_singleton]
      constructor
      · rintro ⟨vf,vo⟩;by_contra ne;exact vo (only (Finset.mem_erase.mpr ⟨ne,vf⟩))
      · rintro rfl;exact ⟨zf,zo⟩
    · ext v
      simp only [Finset.mem_inter,Finset.mem_erase]
      constructor
      · rintro ⟨vf,vo⟩;exact ⟨fun e => zo (e ▸ vo),vf⟩
      · rintro ⟨nz,vf⟩;exact ⟨vf,only (Finset.mem_erase.mpr ⟨nz,vf⟩)⟩
  have sub : sides⊆row D 2 := by
    intro f h;obtain ⟨real,mem,_⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨real,by change (f∩O).card=2;rw [(inner f h).2,Finset.card_erase_of_mem mem,(D.incidences.faces _ real).1]⟩
  have so : (∑ f∈sides,innerAngle d f)=∑ f∈sides,corner d f z := by
    apply Finset.sum_congr rfl;intro f h
    change (∑ v∈f\O,corner d f v)=_;rw [(inner f h).1,Finset.sum_singleton]
  have cL := out a ao
  have cR := out b bo
  have sub1 : flanks⊆row D 1 := by
    intro f h
    change f∈({L,R}:Finset (Finset (Fin n))) at h
    rcases Finset.mem_insert.mp h with rfl|single
    · exact Finset.mem_filter.mpr ⟨lf,by change (L∩O).card=1;rw [cL,Finset.card_singleton]⟩
    · obtain rfl := Finset.mem_singleton.mp single
      exact Finset.mem_filter.mpr ⟨rf,by change (R∩O).card=1;rw [cR,Finset.card_singleton]⟩
  have own : (∑ f∈flanks,ownerAngle d f)=corner d L a+corner d R b := by
    dsimp only [flanks]
    rw [Finset.sum_insert (by simpa using lr),Finset.sum_singleton]
    change (∑ i∈L∩O,corner d L i)+(∑ i∈R∩O,corner d R i)=_
    rw [cL,cR,Finset.sum_singleton,Finset.sum_singleton]
  have l := Finset.sum_sdiff (f:=innerAngle d) sub
  have h := Finset.sum_sdiff (f:=ownerAngle d) sub1
  rw [so] at l;rw [own] at h
  have removed := (actual a ao b bo ab lf rf).2
  have all := annular_angle D M hn hb (outer_count D hb P A short)
  change (∑ f∈row D 2\sides,innerAngle d f)+omega (scaled d p) (scaled d a) (scaled d z) (scaled d b)-
    (∑ f∈row D 1\flanks,ownerAngle d f)=_
  linarith only [removed,l,h,all]

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
