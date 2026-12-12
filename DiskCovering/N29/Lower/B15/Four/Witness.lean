module

public import DiskCovering.N29.Lower.B15.Four.Gap
public import DiskCovering.N29.Lower.B15.Four.SupplementData
public import DiskCovering.N29.Lower.B15.Four.RawEars
public import DiskCovering.N29.Lower.B15.Four.WitnessData
meta import DiskCovering.N29.Lower.B15.Four.Gap
meta import DiskCovering.N29.Lower.B15.Four.SupplementData
meta import DiskCovering.N29.Lower.B15.Four.RawEars
meta import DiskCovering.N29.Lower.B15.Four.WitnessData

@[expose] public section
namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Supplement
open DiskCovering.N29.Lower.Classification (FaceSet)
open Fin.NatCast
abbrev Slot:=Fin 302
def values : Array ℤ:=(DiskCovering.Exact.Certificate.CompactStream.Payload.decode payload).getD #[]
def face (i : Slot) (f : Fin 16) : Finset (Fin 14):=
  let t:=(values.getD (16*i.val+f.val) 0).toNat
  {((t/196:ℕ):Fin 14),((t/14:ℕ):Fin 14),(t:Fin 14)}
def cells (i : Slot):FaceSet 14:=Finset.univ.image (face i)
def histogram:=(List.finRange 302).foldl (fun a i=>
    let k:=(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.shellRows (cells i)).card
    a.set! k (a.getD k 0+1)) (Array.replicate 7 0)
theorem stats : values.size=4832 ∧ histogram=#[14,66,114,92,15,1,0] :=by native_decide
theorem returned : cells 119=Domain.Gap.faces Domain.Gap.normalizedFaces:=by native_decide
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Supplement

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index
open DiskCovering.N29.Lower.Classification (FaceSet)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (S address)

theorem unpose (H : Hit):pull (forward H) H.2=cells H.1 := by
  let ρ:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.relabel H.2.1 H.2.2.1 H.2.2.2
  have ident (x : Fin 14) : inverse H.2 (ρ x)=x:=inverse_left H.2 x
  have each (f : Finset (Fin 14)) : (f.image ρ).image (inverse H.2)=f := by
    rw [Finset.image_image,show inverse H.2 ∘ ρ=id from funext ident,Finset.image_id]
  change ((cells H.1).image (fun f=>f.image ρ)).image (fun f=>f.image (inverse H.2))=cells H.1
  rw [Finset.image_image]
  exact Finset.image_congr (fun f _ => each f) |>.trans Finset.image_id

theorem witness {G : FaceSet 14} (H : Hit) (matchG : forward H=G) :
    ∃ H' : Hit,lookup G=some H' := by
  have pullBack : address (pull G H.2)=some H.1:=by rw [←matchG,unpose];exact (recovered H.1).1
  have found (S : List Pose) (hm : H.2∈S) : ∃ k,scan G S=some k:=by
    induction S with
    | nil=>simp at hm
    | cons p tail ih=>
      by_cases left : p=H.2
      · subst p
        refine ⟨H,?_⟩
        simp only [scan,pullBack,matchG,ite_true]
      · have m: H.2∈tail:=by rcases List.mem_cons.mp hm with eq|mem;exact (left eq.symm).elim;exact mem
        cases a : address (pull G p) with
        | none=>simpa only [scan,a] using ih m
        | some i=>
          by_cases eq:forward (i,p)=G
          · exact ⟨(i,p),by simp only [scan,a,ite_eq_left eq]⟩
          · simpa only [scan,a,ite_eq_right eq] using ih m
  have cover : ∀ p : Pose,p∈probes:=by native_decide
  exact found probes (cover H.2)

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness
open DiskCovering.N29.Lower.Classification (FaceSet)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (offset)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (S)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour
abbrev Entry:=Fin 6490
abbrev Address:=Entry × Pose

def graph (e : Entry) : FaceSet 14:=
  if h : e.val<6188 then DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.cells ⟨e.val,h⟩ else DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Supplement.cells ⟨e.val-6188,by omega⟩

def assigned (H : Address):=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.orbit (graph H.1) H.2.1 H.2.2.1 H.2.2.2
def codes : Array ℤ:=(DiskCovering.Exact.Certificate.CompactStream.Payload.decode hints).getD #[]

def countRank : ℕ→List ℕ→ℕ
  | _,[]=>0
  | w,a::xs=>if xs.isEmpty then 0 else
    (List.range a).foldl (fun n b=>n+Nat.choose (w-b+xs.length-1) (xs.length-1)) 0+countRank (w-a) xs

def earRank (B : Finset ℕ) : ℕ→ℕ→ℕ→ℕ
  | 0,_,_=>0
  | m+1,i,k=>
    if k=0 then 0 else if i∈B then earRank B m (i+1) (k-1)
    else Nat.choose m (k-1)+earRank B m (i+1) k

def groupId (k : Fin 4) (p : Corner k) (w : ℕ):ℕ:=
  ((if k.val=0 then 0 else if k.val=1 then 6 else if k.val=2 then 12 else 17)+p.val)*3+(w-8)

open Fin.NatCast

def read (k : Fin 4) (p : Corner k) (w : ℕ) (x : List ℕ) (B : Finset ℕ) : Option Address:=
  let g:=groupId k p w
  if hg : g<63 then
    let offset:=offsets.get ⟨g,hg⟩
    let rank:=countRank w x*Nat.choose w (10-w)+earRank B w 0 (10-w)
    let n:=(codes.getD (offset+rank) 0).toNat
    if n=0 then none else
      let v:=n-1
      let pose:=v/6490
      let id : Entry:=⟨v%6490,Nat.mod_lt _ (by decide)⟩
      some (id,decide (240≤pose),((pose/24:ℕ):Fin 10),(pose:Fin 24))
  else none

def test (k : Fin 4) (p : Corner k) (w : ℕ) (xs : List ℕ) (B : Finset ℕ):Bool:=
  let G:=(candidate k p xs B).faces
  if admissible G then
    match read k p w xs B with
    | some H=>decide (assigned H=G)
    | none=>false
  else true

def chamber (k : Fin 4) (p : Corner k) (w : ℕ):Bool:=
  (counts (sourceWalk.get k).length w).all (fun xs=>
    let S:=(Finset.range w).powersetCard (10-w)
    @decide (∀ B∈S,test k p w xs B=true) (Finset.decidableDforallFinset (s:=S)))

def all : Bool:=(List.finRange 4).all fun k=>(List.finRange (sourceWalk.get k).length).all fun p=>
  (List.range 3).all fun t=>chamber k p (8+t)

theorem read_eq (R : Recipe) (vr : R.Valid) (need : Required R.faces)
    (checked : chamber R.k R.offset R.width=true) :
    ∃ H : Address,read R.k R.offset R.width (List.ofFn R.counts) R.ears=some H ∧ assigned H=R.faces := by
  let xs:=List.ofFn R.counts
  have m : xs∈counts (sourceWalk.get R.k).length R.width:=by
    simpa only [xs,List.length_ofFn,List.sum_ofFn,Tour.Recipe.width] using counts_mem xs
  have each:=of_decide_eq_true (List.all_eq_true.mp checked xs m)
  have B : R.ears∈(Finset.range R.width).powersetCard (10-R.width):=by
    apply Finset.mem_powersetCard.mpr
    exact ⟨fun s sm=>Finset.mem_range.mpr (vr.2.2.2 s sm),by have:=vr.2.2.1;omega⟩
  have t:=each R.ears B
  change test R.k R.offset R.width (List.ofFn R.counts) R.ears=true at t
  simp only [test,recovered_recipe,admissible,need,decide_true,ite_true] at t
  cases h : read R.k R.offset R.width (List.ofFn R.counts) R.ears with
  | none=>simp [h] at t
  | some H=>
    refine ⟨H,rfl,?_⟩
    simpa [h] using t

theorem whole (checked : all=true) (R : Recipe) (vr : R.Valid) (need : Required R.faces) :
    ∃ H : Address,read R.k R.offset R.width (List.ofFn R.counts) R.ears=some H ∧ assigned H=R.faces := by
  apply read_eq R vr need
  obtain ⟨a,b⟩:=retained R vr need
  have k:=List.all_eq_true.mp checked R.k (List.mem_finRange _)
  have p:=List.all_eq_true.mp k R.offset (List.mem_finRange _)
  have t:=List.all_eq_true.mp p (R.width-8) (List.mem_range.mpr (by omega))
  simpa only [show 8+(R.width-8)=R.width by omega] using t

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness
