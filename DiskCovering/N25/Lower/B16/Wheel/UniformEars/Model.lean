module

public import DiskCovering.N25.Lower.B16.Wheel.UniformEars.Geometry
meta import DiskCovering.N25.Lower.B16.Wheel.UniformEars.Geometry

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.UniformEars

open DiskCovering.Exact.Certificate.CompactData DiskCovering.N25.Lower.B16.Wheel.Frame DiskCovering.N25.Lower.B16.Wheel.Shapes DiskCovering.N25.Lower.B16.Wheel.Refined DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase DiskCovering.N25.Lower.Classification Classification.B16CandidateSource

def bits (b : Nat) (i : Fin 8) : Nat := (b/2^i.val)%2

def encode (s : Shape) : Fin 256 :=
  ⟨(s 0+2*s 1+4*s 2+8*s 3+16*s 4+32*s 5+64*s 6+128*s 7)%256,by omega⟩

theorem bit_correct (s : Shape) (small : ∀i,s i<2) : ∀ j,bits (encode s).val j=s j := by
  have a := small 0
  have b := small 1
  have c := small 2
  have d := small 3
  have e := small 4
  have f := small 5
  have g := small 6
  have h := small 7
  intro j
  fin_cases j <;> dsimp [bits,encode] <;> omega

def uniformWord : Array Nat := #[2,2,2,2,2,2,2,2]

def marks (b : Nat) : Array Nat :=
  ((List.finRange 8).filterMap fun i => if bits b i=1 then some i.val else none).toArray

def pathHeader (b : Nat) : DiskCovering.N25.Lower.B16.Wheel.Energy.Header :=
  let w : Word := fun _ => 2
  let fs := (List.finRange 8).flatMap fun i =>
    [face w i (bits b i) 0,face w i (bits b i) 1,outsideFace w i,hubFace i]
  ⟨uniformWord,marks b,#[],fs.toArray⟩

def mode (h : DiskCovering.N25.Lower.B16.Wheel.Energy.Header) : Shape := fun i => if h.ears.contains i.val then 1 else 0

theorem aligned (h : DiskCovering.N25.Lower.B16.Wheel.Energy.Header) : Compatible (mode h) (requests h true) := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (show p∈(List.finRange 8).map
    (fun i => (i,if h.ears.contains i.val then 1 else 0)) from hp)
  rfl

def isTwo (h : DiskCovering.N25.Lower.B16.Wheel.Energy.Header) : Bool := Finset.univ.checkAll (fun i : Fin 8 => decide (word h i=2))

structure Entry where
  mask : Nat
  proof : DiskCovering.N25.Lower.B16.Wheel.Circuit.Proof

def Entry.check (r : Entry) : Bool :=
  let h := pathHeader r.mask
  isTwo h && (headerCheck h true && r.proof.check h)

def readEntry : Reader Entry := fun c => do
  let (mask,c) ← readNat c
  let (p,c) ← DiskCovering.N25.Lower.B16.Wheel.Circuit.readProof c
  return (⟨mask,p⟩,c)

def finalSource (i : Fin 13) : Fin 600 := ⟨587+i.val,by have := i.isLt; omega⟩

theorem verified : Finset.univ.checkAll (fun i : Fin 13 =>
    let h := EnergyBlocks.Energy.source (finalSource i)
    isTwo h && headerCheck h true)=true := by native_decide

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16) (A : Ordered C hB)
variable (T : CatalogPlacement C hB) (wheel : T.row=21) (flat : ∀i,A.steps i=2) (m : CyclicMap 8)

include T wheel flat in
theorem located (h : DiskCovering.N25.Lower.B16.Wheel.Energy.Header) (two : isTwo h=true) (licensed : headerCheck h true=true)
    (placed : mode h=step m (digit C hB A)) : DiskCovering.N25.Lower.B16.Wheel.Energy.FaceOccurs C hB h (phase C hB A m) (core m) := by
  apply DiskCovering.N25.Lower.B16.Wheel.Refined.occurs C hB A m T wheel h true (mode h)
  · rw [placed]; exact measured C hB A T flat m
  · funext i
    exact (show word h i=2 from of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp two i
      (Finset.mem_univ _))).trans (flat (rim m i)).symm
  · exact aligned h
  · exact licensed

include T wheel flat in
theorem by_paths (r : Entry) (ok : r.check=true) (placed : mode (pathHeader r.mask)=step m (digit C hB A)) : False := by
  change (isTwo (pathHeader r.mask) &&
    (headerCheck (pathHeader r.mask) true && r.proof.check (pathHeader r.mask))) = true at ok
  obtain ⟨two,other⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨license,proof⟩ := Bool.and_eq_true_iff.mp other
  have hits := located C hB A T wheel flat m _ two license placed
  obtain ⟨S⟩ := DiskCovering.N25.Lower.B16.Wheel.Energy.of_faces C hB (pathHeader r.mask) _ _ hits
  exact DiskCovering.N25.Lower.B16.Wheel.Circuit.impossible S C.cover.1 C.radius_lt r.proof proof

include T wheel flat in
theorem by_energy (j : Fin 13) (placed : mode (EnergyBlocks.Energy.source (finalSource j))=step m (digit C hB A)) : False := by
  obtain ⟨two,license⟩ := Bool.and_eq_true_iff.mp
    ((Finset.checkAll_eq_true _ _).mp verified j (Finset.mem_univ _))
  exact rejected C hB (finalSource j) (phase C hB A m) (core m)
    (located C hB A T wheel flat m _ two license placed)

end DiskCovering.N25.Lower.B16.Wheel.UniformEars
