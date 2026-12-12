module

public import DiskCovering.N29.Lower.B15.Bridge.PhysicalWord
meta import DiskCovering.N29.Lower.B15.Bridge.PhysicalWord

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch onBlock positiveOwners singles)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior (Carriers Measurements)
open scoped BigOperators Classical Fin.NatCast
noncomputable section
def switchRun (j : Fin 10) : Run := ⟨j.val+2,by omega⟩
def switchSlot (g : Run→ℕ) (j : Fin 10) : Slot := ((startAt g (switchRun j)+g (switchRun j):ℕ):Slot)
def shellEdge (b : Bool) (j : Fin 10) : Fin 10 := if b then -(j+1) else j

private theorem sorted_pair : ∀ (b : Bool) (j : Fin 10),
    ({site b (walk (switchRun j)),site b (walk (switchRun j+1))}:Finset Small)=
      {shell (shellEdge b j),shell (shellEdge b j+1)} := by decide +kernel

private theorem spoke_key (T : Frame) (i : Row) (j : Fin 10) (k : Slot)
    (h : vertices T i=({inner (shell j),inner (shell (j+1)),outer k}:Finset Site)) : T.support j=k := by
  rcases i with t|(t|c)
  · exact ((by native_decide : ∀ (u : Small) (i : Slot) (j : Fin 10) (k : Slot),
      ({inner u,outer i,outer (nextOwner i)}:Finset Site)≠{inner (shell j),inner (shell (j+1)),outer k})
      (T.side t) t j k h).elim
  · have rule : ∀ (a j : Fin 10) (v k : Slot),({inner (shell a),inner (shell (a+1)),outer v}:Finset Site)=
        {inner (shell j),inner (shell (j+1)),outer k} → a=j ∧ v=k := by native_decide
    obtain ⟨rfl,eq⟩ := rule t j (T.support t) k h;exact eq
  · exact ((by native_decide : ∀ (v k : Slot) (j : Fin 10),
      ({inner 10,inner 0,outer v}:Finset Site)≠{inner (shell j),inner (shell (j+1)),outer k}) _ k j h).elim

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=15}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hk : P.size=10}

theorem supporters (A : Autonomous d mark r D.labels Q) {Z : Carriers D Q hb P hk}
    {T : Frame} {Y : Realization D hb (rows T)} (p : Physical Z T Y)
    {b : Bool} {g : Run→ℕ} (fs : Faces T Y b g) (j : Fin 10) :
    T.support (shellEdge b j)=owner T g (switchSlot g j) := by
  let z := shellEdge b j
  let k := owner T g (switchSlot g j)
  let F := ({inner (shell z),inner (shell (z+1)),outer k}:Finset Site)
  have raw := fs.switch (switchRun j)
  have pair := congrArg (Finset.image (fun t => Y.l (inner t))) (sorted_pair b j)
  simp only [Finset.image_insert,Finset.image_singleton] at pair
  have collect (i j k : Fin n) : ({i,j,k}:Finset (Fin n))=insert k {i,j} := by ext x;simp;tauto
  have realF : F.image Y.l∈D.labels.1 := by
    let left := Y.l (inner (site b (walk (switchRun j))))
    let right := Y.l (inner (site b (walk (switchRun j+1))))
    let o := Y.l (outer k)
    have carried : ({left,right,o}:Finset (Fin n))=F.image Y.l := calc
      _ = insert o {left,right} := collect left right o
      _ = insert o {Y.l (inner (shell z)),Y.l (inner (shell (z+1)))} := congrArg (insert o) pair
      _ = F.image Y.l := by
        simp only [F,Finset.image_insert,Finset.image_singleton]
        exact (collect _ _ _).symm
    exact carried ▸ raw
  have ow : Y.l (outer k)∈positiveOwners d := by
    rw [Y.rim,←(rim15 D hb).2.1];exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have outside : F.image Y.l∉onBlock D.labels.1 Q := fun ins =>
    Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp ins).2 (Finset.mem_image_of_mem _ (by simp [F] : outer k∈F))) ow
  obtain ⟨i,eq⟩ := ((p.exactFaces _).mp realF).resolve_left outside
  exact spoke_key T i z k ((Finset.image_injective Y.l.injective) eq)

theorem support_count {T : Frame} (b : Bool) (g : Run→ℕ)
    (key : ∀ j,T.support (shellEdge b j)=owner T g (switchSlot g j)) :
    (Finset.univ.image (switchSlot g)).card=(Finset.univ.image T.support).card := by
  have onto := (by decide : ∀ b,Function.Surjective (shellEdge b)) b
  have eq : (Finset.univ.image (switchSlot g)).image (owner T g)=Finset.univ.image T.support := by
    rw [Finset.image_image];ext k;simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
    constructor
    · rintro ⟨j,rfl⟩;exact ⟨shellEdge b j,key j⟩
    · rintro ⟨j,rfl⟩;obtain ⟨u,rfl⟩ := onto j;exact ⟨u,(key u).symm⟩
  rw [←eq,Finset.card_image_of_injective _ (show Function.Injective (owner T g) from fun i j h => add_left_cancel h)]

structure Routed (Z : Carriers D Q hb P hk) : Prop where
  replay : ∃ (T : Frame) (Y : Realization D hb (rows T)) (L : LocalReplay T) (b : Bool),
    Physical Z T Y ∧ Balanced T ∧ prefixWalk T L 15=tour b ∧ Reading T L b ∧
    (∀ j,word T L j≤2) ∧ 9≤(Finset.univ.image (switchSlot (word T L))).card ∧
    (∀ j,T.support (shellEdge b j)=owner T (word T L) (switchSlot (word T L) j)) ∧ Faces T Y b (word T L)

theorem original (A : Autonomous d mark r D.labels Q) (Z : Carriers D Q hb P hk) (M : Measurements Z)
    (cover : Finset.univ.image (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior.vertices Z)=D.labels.1 \ onBlock D.labels.1 Q)
    (many : 9≤(Finset.univ.image P.supporter).card) : Routed Z := by
  obtain ⟨T,Y,p⟩ := physical A Z M cover
  have enough : 9≤(Finset.univ.image T.support).card := by rw [p.supportCount];exact many
  have bal := actual_balance Y A.nonowners p.exactFaces
  obtain ⟨L,flip⟩ := original_tour T bal enough p.starts
  obtain ⟨b,turn⟩ : ∃ b : Bool,prefixWalk T L 15=tour b := by
    rcases flip with pos|neg
    · exact ⟨false,pos⟩
    · exact ⟨true,neg⟩
  have leaf (i : Slot) : T.side i=10 ↔ i=T.first ∨ i=T.first+1 := by
    rw [p.first,←M.fan]
    constructor
    · intro h;rw [←p.sides,h,p.leaf]
    · intro h
      exact Fin.ext (congrArg (fun s : Site => s.val) (Y.l.injective ((p.sides i).trans (h.trans p.leaf.symm))))
  have reading := read T L b turn leaf
  have fs := faces T Y L reading
  have keys := supporters A p fs
  exact ⟨T,Y,L,b,p,bal,turn,reading,cap_word T L reading p.sideCount,
    by rw [support_count b _ keys];exact enough,keys,fs⟩

theorem support_many {o : Fin P.size→Fin n} (hk : P.size=10) (roles : K10.Classification.FifteenTen.Roles o)
    (same : Finset.univ.image P.supporter=Finset.univ.image o) : 9≤(Finset.univ.image P.supporter).card := by
  rw [same]
  rcases roles with inj|⟨z,inside,_,singles,_⟩
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,hk];decide
  · have h := Finset.card_erase_add_one inside
    change 9≤(K10.Classification.FifteenTen.used o).card;omega

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook
