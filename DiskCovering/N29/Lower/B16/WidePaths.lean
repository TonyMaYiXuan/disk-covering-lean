module

public import DiskCovering.N29.Lower.B16.WideReading
public import DiskCovering.N29.Lower.B15.FullMark

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open B15.Classification.OwnerAnnulus.Fifteen.Paths (travel bits incidence local_paths)
open scoped Classical BigOperators
variable {m : ℕ} [NeZero m]

def fiber (T : Frame m) (i : O) := Finset.univ.filter (fun e => T.port e=i)
structure Local (T : Frame m) where
  tokens : O→List (Fin m)
  path : ∀ i,travel (T.side (i-1)) (tokens i)=some (T.side i)
  paid : ∀ i e,(tokens i).count e=if T.port e=i then 1 else 0

theorem «local» (size : m=10 ∨ m=11 ∨ m=12) (T : Frame m) (even : Balanced T) : Nonempty (Local T) := by
  have make (i : O) : ∃ l : List (Fin m),travel (T.side (i-1)) l=some (T.side i) ∧
      ∀ e,l.count e=if e∈fiber T i then 1 else 0 := by
    apply local_paths size
    intro j
    have eq : (({i-1,i}:Finset O).filter (fun a => T.side a=j)).card=bits (T.side (i-1)) (T.side i) j := by
      have ne := (by decide : ∀ i : O,i-1≠i) i
      by_cases h : T.side (i-1)=j <;> by_cases g : T.side i=j <;>
        simp [bits,Finset.filter_insert,Finset.filter_singleton,h,g,ne]
    have inner : ((fiber T i).filter (fun e => j=e ∨ j=e+1))=
        Finset.univ.filter (fun e => T.port e=i ∧ (j=e ∨ j=e+1)) := by ext e;simp [fiber]
    simpa only [incidence,inner,eq] using even j i
  choose words step counts using make
  exact ⟨⟨words,step,fun i e => by simpa [fiber] using counts i e⟩⟩

end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths
