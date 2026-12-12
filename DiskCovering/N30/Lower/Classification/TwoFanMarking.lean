module

public import DiskCovering.N30.Lower.Classification.TwoFanWords
public import DiskCovering.N30.Lower.Classification.TwoFan.Network
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanMarking
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.Classification.TwoFanJunctions DiskCovering.N30.Lower.Classification.TwoFanTours DiskCovering.N30.Lower.Classification.TwoFanCensus DiskCovering.N30.Lower.Classification.TwoFanWords
open TwoFan.Prices
open scoped Classical Fin.NatCast
noncomputable section

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} {Q : Finset (Fin D.m)}
variable {S : Spine D Q} {P : Data D.center Q} {k : ℕ} [NeZero k]

def Realization (P : Data D.center Q) (hk : P.size=9) (b : Fin P.size)
    (F : Fin 11 → Fin 3 → Fin 11) : Prop :=
  ∃ label : Fin 11 → Fin D.m, (∀ i : Fin 9, label ⟨i.val,by omega⟩=vertex P hk b i) ∧
    ∀ j : Fin 11, ∃ f : D.Face, ∀ t : Fin 3, label (F j t)∈f.val

def label (T : Tour S P k) (t : Fin 11) : Fin D.m :=
  if h : t.val<9 then vertex P T.size_eq T.base ⟨t.val,h⟩ else if t.val=9 then S.x else S.y

omit [NeZero k] in
private theorem shell_labels (T : Tour S P k) (i : Fin 9) :
    label T ⟨i.val,by omega⟩=vertex P T.size_eq T.base i := by simp [label,i.isLt]

def shellId (T : Tour S P k) (a : Fin k) (j : ℕ) : Fin 11 :=
  ⟨(a.val+j)%k,by have := Nat.mod_lt (a.val+j) (NeZero.pos k); have := T.length_le; omega⟩

private theorem shellId_label (T : Tour S P k) (a : Fin k) (j : ℕ) :
    label T (shellId T a j) = site T (a+(j:Fin k)) := by
  let i := a+(j:Fin k)
  have hi : i.val=(a.val+j)%k := by simp only [i,Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]
  have he : shellId T a j=⟨(i.castLE T.length_le).val,by have := (i.castLE T.length_le).isLt; omega⟩ :=
    Fin.ext hi.symm
  rw [he,shell_labels]
  rfl

private theorem row (l : Fin 11 → Fin D.m) (f : D.Face) {a b d : Fin 11}
    (ha : l a∈f.val) (hb : l b∈f.val) (hd : l d∈f.val) :
    ∀ t : Fin 3, l (![a,b,d] t)∈f.val := by
  intro t
  fin_cases t
  · exact ha
  · exact hb
  · exact hd

private theorem edge_row (T : Tour S P k) (W : Word T) (j : Fin k) :
    ∃ f : D.Face, ∀ t : Fin 3,
      label T (![if j.val<W.length then 9 else 10,shellId T W.start j.val,
        shellId T W.start (j.val+1)] t)∈f.val := by
  let i := W.start+j
  have h := site_in_face T i
  refine ⟨T.face i,row _ _ ?_ ?_ ?_⟩
  · have hw := W.labels j
    change T.owner i=_ at hw
    rw [hw] at h
    split_ifs at h ⊢ with hj <;> simpa [label] using h.2.2
  · simpa only [shellId_label,Fin.cast_val_eq_self] using h.1
  · rw [shellId_label,Nat.cast_add,Nat.cast_one,Fin.cast_val_eq_self]
    simpa only [i,finRotate_apply,add_assoc] using h.2.1

private theorem junction_row (T : Tour S P k) (W : Word T) (j : ℕ)
    (hj : j=0 ∨ j=W.length) :
    ∃ f : D.Face, ∀ t : Fin 3, label T (![9,10,shellId T W.start j] t)∈f.val := by
  have hm : site T (W.start+(j:Fin k))=S.z ∨ site T (W.start+(j:Fin k))=S.w := by
    rcases W.junctions with h | h
    · rcases hj with rfl | rfl
      · exact Or.inl (by simpa only [Nat.cast_zero, add_zero] using h.1)
      · exact Or.inr h.2
    · rcases hj with rfl | rfl
      · exact Or.inr (by simpa only [Nat.cast_zero, add_zero] using h.1)
      · exact Or.inl h.2
  have make (f : D.Face) (a : Fin D.m) (hf : f.val={S.x,S.y,a})
      (ha : site T (W.start+(j:Fin k))=a) :
      ∀ t : Fin 3, label T (![9,10,shellId T W.start j] t)∈f.val := by
    apply row
    · rw [hf]; simp [label]
    · rw [hf]; simp [label]
    · rw [shellId_label,ha,hf]; simp
  rcases hm with h | h
  · exact ⟨S.leftFace,make _ _ S.left_labels h⟩
  · exact ⟨S.rightFace,make _ _ S.right_labels h⟩

theorem one (T : Tour S P 8) (W : Word T) :
    ∃ p : Fin 5, p.val+2=W.length ∧
      Realization P T.size_eq T.base (sourceFace W.start p) := by
  let p : Fin 5 := ⟨W.length-2,by have := W.room; omega⟩
  have hp : p.val+2=W.length := by change W.length-2+2=W.length; have := W.two_le; omega
  refine ⟨p,hp,label T,shell_labels T,?_⟩
  intro j
  by_cases h8 : j.val<8
  · have h := edge_row T W (⟨j.val,h8⟩ : Fin 8)
    simpa only [sourceFace,ite_eq_left h8,hp,shellId] using h
  · by_cases h10 : j.val<10
    · have h := junction_row T W (if j.val=8 then 0 else W.length) (by split <;> simp)
      simpa only [sourceFace,ite_eq_right h8,ite_eq_left h10,hp,shellId] using h
    · have hc := T.ears_card
      obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0<T.ears.card by omega)
      refine ⟨e,?_⟩
      simp only [sourceFace,ite_eq_right h8,ite_eq_right h10]
      apply row
      all_goals rw [T.ear_labels e he]; simp [label]

theorem zero (T : Tour S P 9) (W : Word T) :
    Realization P T.size_eq T.base (zeroFace W.start W.length) := by
  refine ⟨label T,shell_labels T,?_⟩
  intro j
  by_cases h9 : j.val<9
  · have h := edge_row T W (⟨j.val,h9⟩ : Fin 9)
    simpa only [zeroFace,ite_eq_left h9,shellId] using h
  · have h := junction_row T W (if j.val=9 then 0 else W.length) (by split <;> simp)
    simpa only [zeroFace,ite_eq_right h9,shellId] using h

end
end DiskCovering.N30.Lower.Classification.TwoFanMarking
