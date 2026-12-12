module

public import DiskCovering.N29.Lower.B16.OuterBook
public import DiskCovering.N29.Lower.B16.RingAdvances
meta import DiskCovering.N29.Lower.B16.OuterBook
meta import DiskCovering.N29.Lower.B16.RingAdvances

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim onBlock positiveOwners)
open Geometry.Rod (orient)
open OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer
open Leaf.Classification.SixteenLeaf.Trace.RunBook hiding oldOwner oldHand oldSite
open scoped BigOperators Classical
structure Catalog where
  runs : Fin 10→ℕ
  central : Vector (Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.Triple 13) 14
  full : Vector (Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.Triple 29) 40
  prices : Fin 152→ℕ

def coreShell (j:Fin 10) : Fin 13:=⟨j.val,by omega⟩
def embed13 (i:Fin 13) : Fin 29:=⟨i.val,by omega⟩
def embed26 (i:Fin 26) : Fin 29:=⟨if i.val<10 then i.val else i.val+3,by split <;> omega⟩
def outside (i:O) : Fin 29:=⟨13+i.val,by omega⟩
def core (S:Catalog) :=Finset.univ.image fun i:Fin 14=>Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (S.central.get i)
def net (S:Catalog) : Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.Network 29 40:=⟨S.full,outside,S.prices⟩
def ring (S:Catalog) : Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.Network 26 26:=⟨Outer.Book.originalFaces S.runs,fun i=>ownerSite i,fun _=>0⟩
def divided (S:Catalog) : Prop:=
  (∀ t, (∃ j,Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (S.full.get t)=(Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (S.central.get j)).image embed13) ∨
    ∃ j,Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (S.full.get t)=(Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row ((ring S).faces.get j)).image embed26) ∧
  (∀ j,S.runs j+((core S).filter (fun t=>coreShell j∈t)).card=4) ∧
  ∀ f a,Aligned S.runs (ring S) f a
instance (S:Catalog) : Decidable (divided S):=by unfold divided;infer_instance

variable {n k:ℕ} [NeZero k] {d:Fin n→Point} {mark:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d mark r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=16} {v o:Fin k→Fin n}
def Realizes (S:Catalog) (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (size:k=10) (Q:Finset (Fin n)) : Prop:=
  ∃ (flip:Bool) (shift:Fin 10) (lab:Fin 13↪Fin n),
    (∀ j,lab (coreShell j)=v (W.perm ((finCongr size).symm (oldShell flip shift j)))) ∧
    (core S).image (fun t=>t.image lab)=onBlock D.labels.1 Q

private theorem stars {L:Fin 13↪Fin n} {S:Catalog}
    (all:(core S).image (fun t=>t.image L)=onBlock D.labels.1 Q) (u:Fin 13) :
    centralStar D Q (L u)=((core S).filter (fun t=>u∈t)).card := by
  have eq : (onBlock D.labels.1 Q).filter (fun t=>L u∈t)=
      ((core S).filter (fun t=>u∈t)).image (fun t=>t.image L) := by
    rw [←all];ext t
    constructor
    · intro m;obtain ⟨f,mf,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp m).1
      refine Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨mf,?_⟩,rfl⟩
      obtain ⟨w,hw,ident⟩:=Finset.mem_image.mp (Finset.mem_filter.mp m).2
      exact L.injective ident ▸ hw
    · intro m;obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp m
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hf).1,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mp hf).2⟩
  unfold centralStar;rw [eq,Finset.card_image_of_injective _ (Finset.image_injective L.injective)]

private theorem ends : ∀ (s:O) (f:Bool) (i:O),oldOwner s f i=(if f then oldHand s f i+1 else oldHand s f i) ∧
    oldOwner s f (i+1)=(if f then oldHand s f i else oldHand s f i+1) := by native_decide

def Refutes (N:Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.Network 29 40) : Prop :=
  ∀ {r : ℝ}, 0 ≤ r → r ≤ (Root.cap : ℝ) → ∀ (q : O → Point) (g : O → ℝ), K9.Classification.SixteenNinePlain.Ordered q g → ∀ c : Fin 29 → Point,
    (∀ j,∃ w,∀ k∈Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (N.faces.get j),sqDist (c k) w≤r^2)→
    (∀ i,sqDist (c (N.owners i)) (q i)≤r^2 ∧ sqDist (c (N.owners (i+1))) (q i)≤r^2)→False

def Covers (S:Catalog) : Prop :=
  (∀ t,(∃ j,Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (S.full.get t)=(Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (S.central.get j)).image embed13) ∨
    ∃ j,Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (S.full.get t)=(Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row ((ring S).faces.get j)).image embed26) ∧
  ∀ f a,Aligned S.runs (ring S) f a
instance (S:Catalog):Decidable (Covers S):=by unfold Covers;infer_instance

def Joint (S:Catalog) (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (size:k=10) (Q:Finset (Fin n)):Prop:=
  ∃ (f:Bool) (a:Fin 10) (L:Fin 13↪Fin n),
    (∀ j,L (coreShell j)=v (W.perm ((finCongr size).symm (oldShell f a j)))) ∧
    (core S).image (fun t=>t.image L)=onBlock D.labels.1 Q ∧
    (∀ j,W.g ((finCongr size).symm j)=raw S.runs f a j)

theorem exclude_joint (S:Catalog) (covered:Covers S) (paid:Refutes (net S))
    (M:CappedMinimum 29 n r d) (hu:r≤(Root.cap:ℝ)) (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (size:k=10):¬Joint S W size Q:=by
  rintro ⟨f,a,L,pin,seen,runs⟩
  subst k
  have pin' (j:Fin 10):L (coreShell j)=v (W.perm (oldShell f a j)):=pin j
  have word:W.g=raw S.runs f a:=funext runs
  let shift:=offset S.runs f a
  let c:=fun b:Fin 29=>if h:b.val<13 then d (L ⟨b.val,h⟩) else
    W.drawing.outer (oldOwner shift f ⟨b.val-13,by omega⟩)
  have lab (b:Fin 13) : c (embed13 b)=d (L b):=by simp [c,embed13,b.isLt]
  have ov (i:O) : c (outside i)=W.drawing.outer (oldOwner shift f i):=by simp [c,outside,show ¬13+i.val<13 by omega]
  have embed (b:Fin 26) : c (embed26 b)=location W.drawing (oldSite S.runs f a b):=by
    by_cases h:b.val<10
    · let j:Fin 10:=⟨b.val,h⟩
      have e:embed26 b=embed13 (coreShell j):=Fin.ext (by simp [embed26,embed13,coreShell,j,h])
      have u:oldSite S.runs f a b=shellSite (oldShell f a j):=by simp [oldSite,j,h]
      rw [e,u,lab,inner_loc,pin',W.inner]
    · let i:O:=⟨b.val-10,by omega⟩
      have e:embed26 b=outside i:=Fin.ext (by simp [embed26,h,outside,i];omega)
      have u:oldSite S.runs f a b=ownerSite (oldOwner shift f i):=by simp [oldSite,shift,h,i]
      rw [e,u,ov,outer_loc]
  let q:=fun i=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (W.drawing.hand (oldHand shift f i))
  obtain ⟨angles,hAngles⟩:=Leaf.Classification.SixteenLeaf.Trace.RunBook.ordering f _ _ (Leaf.Classification.SixteenLeaf.Trace.RunBook.shift W.drawing.ordered shift)
  apply paid M.covering.1 hu q angles hAngles (fun b=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (c b))
  · intro t;rcases covered.1 t with ⟨j,h⟩|⟨j,h⟩
    · let T:=Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (S.central.get j)
      have mem:T.image L∈onBlock D.labels.1 Q:=seen ▸ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      obtain ⟨w,_,rods⟩:=D.face_rods M.covering (Finset.mem_filter.mp mem).1
      refine ⟨Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f w,?_⟩;intro b inside
      change b∈Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (S.full.get t) at inside
      rw [h] at inside;obtain ⟨z,mz,rfl⟩:=Finset.mem_image.mp inside
      rw [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient,lab];exact (rods _ (Finset.mem_image_of_mem L mz)).1
    · have hit:=(covered.2 f a).2 j;rw [←word] at hit
      obtain ⟨w,rods⟩:=actual_row W.drawing hit
      refine ⟨Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f w,?_⟩;intro b inside
      change b∈Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (S.full.get t) at inside
      rw [h] at inside;obtain ⟨z,mz,rfl⟩:=Finset.mem_image.mp inside
      rw [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient,embed];exact rods _ (Finset.mem_image_of_mem _ mz)
  · intro i
    have cost:=W.drawing.seam (oldHand shift f i)
    have id:=ends shift f i
    change sqDist (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (c (outside i))) (q i)≤_ ∧ sqDist (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (c (outside (i+1)))) (q i)≤_
    simp only [q,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient,ov,id.1,id.2];cases f <;> simp_all

theorem exclude_of_price (S:Catalog) (covered:divided S) (paid:Refutes (net S))
    (M:CappedMinimum 29 n r d) (hu:r≤(Root.cap:ℝ)) (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (size:k=10)
    (six:∀ j,W.g j+centralStar D Q (v (W.perm j))=4) : ¬ Realizes S W size Q := by
  subst k
  rintro ⟨f,a,L,pin,seen⟩
  have pin' (j:Fin 10) : L (coreShell j)=v (W.perm (oldShell f a j)):=pin j
  have inverse : ∀ j:Fin 10,oldShell f a (if f then a-j else a+j)=j := by
    intro j;cases f <;> simp [oldShell]
  have word:W.g=raw S.runs f a:=by
    funext j
    let t:=if f then a-j else a+j
    have s:=six j
    have p:=pin' t;rw [show oldShell f a t=j from inverse j] at p
    rw [←p,stars seen] at s
    have z:=covered.2.1 t
    change W.g j=S.runs t;omega
  exact exclude_joint S ⟨covered.1,covered.2.2⟩ paid M hu W rfl
    ⟨f,a,L,pin',seen,congrFun word⟩

theorem exclude (S:Catalog) (covered:divided S) (fee:Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.checked (net S)=true)
    (M:CappedMinimum 29 n r d) (hu:r≤(Root.cap:ℝ)) (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (size:k=10)
    (six:∀ j,W.g j+centralStar D Q (v (W.perm j))=4) : ¬ Realizes S W size Q :=
  exclude_of_price S covered (Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.exclude (net S) fee) M hu W size six

end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole
