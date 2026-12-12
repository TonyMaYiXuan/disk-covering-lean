module

public import DiskCovering.N29.Lower.B16.OuterWordFaces
public import DiskCovering.N29.Lower.B16.OuterSampleData
public import DiskCovering.N29.Lower.B16.WideWindow

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer
open Geometry.Radial (sqDist_swap)
open Leaf.Classification.SixteenLeaf.Trace.RunBook OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide
open scoped BigOperators Classical Fin.NatCast
variable {k:ℕ} [NeZero k]

def shellRow (g:Fin k→ℕ) (j:Fin k) : Finset (Fin (k+16)):=
  {shellSite j,shellSite (j+1),ownerSite ((OwnerAnnulus.Sixteen.Wide.Paths.startAt g j.val+g j:ℕ):O)}
def ownerRow (g:Fin k→ℕ) (j:Fin k) (t:ℕ) : Finset (Fin (k+16)):=
  let a:=((OwnerAnnulus.Sixteen.Wide.Paths.startAt g j.val+t:ℕ):O)
  {shellSite j,ownerSite a,ownerSite (a+1)}
noncomputable def location {r:ℝ} {g:Fin k→ℕ} (C:OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r) (i:Fin (k+16)):=
  if h:i.val<k then C.inner ⟨i.val,h⟩ else C.outer ⟨i.val-k,by omega⟩
@[simp] theorem inner_loc {r:ℝ} {g:Fin k→ℕ} (C:OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r) (j:Fin k) :
    location C (shellSite j)=C.inner j:=by simp [location,shellSite,j.isLt]
@[simp] theorem outer_loc {r:ℝ} {g:Fin k→ℕ} (C:OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r) (i:O) :
    location C (ownerSite i)=C.outer i:=by simp [location,ownerSite,show ¬k+i.val<k by omega]

def Owns (g:Fin k→ℕ) (rows:Finset (Fin (k+16))) : Prop:=
  ∃ j,rows=shellRow g j ∨ ∃ t:Fin 4,t.val<g j ∧ rows=ownerRow g j t.val
instance (g:Fin k→ℕ) (rows:Finset (Fin (k+16))) : Decidable (Owns g rows):=by unfold Owns;infer_instance

theorem actual_row {r:ℝ} {g:Fin k→ℕ} (C:OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r) {rows:Finset (Fin (k+16))}
    (seen:Owns g rows) : ∃ w,∀ b∈rows,sqDist (location C b) w≤r^2 := by
    obtain ⟨j,sh|⟨t,active,ow⟩⟩:=seen
    · obtain ⟨w,hw⟩:=C.shell j
      refine ⟨w,?_⟩;rw [sh];intro x hx
      rw [sqDist_swap]
      apply hw
      rcases (show x=shellSite j ∨ x=shellSite (j+1) ∨ x=ownerSite ((OwnerAnnulus.Sixteen.Wide.Paths.startAt g j.val+g j:ℕ):O) by simpa [shellRow] using hx) with rfl|rfl|rfl <;> simp
    · obtain ⟨w,hw⟩:=C.rim j t.val active
      refine ⟨w,?_⟩;rw [ow];intro x hx
      rw [sqDist_swap];apply hw
      let a:=((OwnerAnnulus.Sixteen.Wide.Paths.startAt g j.val+t.val:ℕ):O)
      rcases (show x=shellSite j ∨ x=ownerSite a ∨ x=ownerSite (a+1) by simpa [ownerRow,a] using hx) with rfl|rfl|rfl <;> simp [a]
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer
