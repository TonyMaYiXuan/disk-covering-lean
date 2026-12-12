module

public import DiskCovering.Geometry.CentralPatch.CentralPatchLinkDegree

@[expose] public section

/-!
Propagation through the original central face family.  The connected
restricted links connect all faces incident to one vertex; connectedness
of the original central block then connects the whole face family.
The formulation works for any property stable across a shared real edge.
-/

namespace DiskCovering.Geometry.CentralPatch.CentralPatchFacePropagation

open DiskCovering.Geometry.UnitDiskVoronoi Radial.RadialNormalization UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchLink
open scoped Classical
noncomputable section

theorem incident {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
    (P : VoronoiFace c → Prop)
    (hpair : ∀ f : VoronoiFace c, f.val ⊆ originalBlock root →
      ∀ g : VoronoiFace c, g.val ⊆ originalBlock root →
      ∀ v a : Fin n, v ≠ a → v ∈ f.val → a ∈ f.val →
        v ∈ g.val → a ∈ g.val → P f → P g)
    {v : Fin n} (hv : v ∈ originalBlock root)
    (f g : VoronoiFace c) (hfQ : f.val ⊆ originalBlock root)
    (hgQ : g.val ⊆ originalBlock root) (hvf : v ∈ f.val) (hvg : v ∈ g.val)
    (hf : P f) : P g := by
  obtain ⟨a, haf, hav, _⟩ := face_exists_third_label f v v
  obtain ⟨b, hbg, hbv, _⟩ := face_exists_third_label g v v
  have hva : VoronoiAdjacent c v a := ⟨hav.symm, f.witness,
    f.witness_mem h.no_three_collinear _ hvf,
    f.witness_mem h.no_three_collinear _ haf⟩
  have hvb : VoronoiAdjacent c v b := ⟨hbv.symm, g.witness,
    g.witness_mem h.no_three_collinear _ hvg,
    g.witness_mem h.no_three_collinear _ hbg⟩
  obtain ⟨p⟩ := original_link_reachable h root hroot hdeep hv
    (hfQ haf) (hgQ hbg) hva hvb
  have along : ∀ {a b : Fin n}, (link c (originalBlock root) v).Walk a b →
      v ≠ a → ∀ f : VoronoiFace c, f.val ⊆ originalBlock root →
      v ∈ f.val → a ∈ f.val → ∀ g : VoronoiFace c,
      g.val ⊆ originalBlock root → v ∈ g.val → b ∈ g.val → P f → P g := by
    intro a b q
    induction q with
    | @nil u =>
      intro hva f hfQ hvf haf g hgQ hvg hag hf
      exact hpair f hfQ g hgQ v u hva hvf haf hvg hag hf
    | @cons a t b hat q ih =>
      intro hva f hfQ hvf haf g hgQ hvg hbg hf
      obtain ⟨_, _, htv, k, hvk, hak, htk, hkQ⟩ := hat
      have hk : P k := hpair f hfQ k hkQ v a hva hvf haf hvk hak hf
      exact ih htv.symm k hkQ hvk htk g hgQ hvg hbg hk
  exact along p hav.symm f hfQ hvf haf g hgQ hvg hbg hf

theorem all_faces {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
    (hcard : 3 ≤ (originalBlock root).card)
    (P : VoronoiFace c → Prop)
    (hpair : ∀ f : VoronoiFace c, f.val ⊆ originalBlock root →
      ∀ g : VoronoiFace c, g.val ⊆ originalBlock root →
      ∀ v a : Fin n, v ≠ a → v ∈ f.val → a ∈ f.val →
        v ∈ g.val → a ∈ g.val → P f → P g)
    (f g : VoronoiFace c) (hfQ : f.val ⊆ originalBlock root)
    (hgQ : g.val ⊆ originalBlock root) (hf : P f) : P g := by
  let Q := originalBlock root
  let x : ↥Q := ⟨f.labels 0, hfQ (f.labels_mem 0)⟩
  let y : ↥Q := ⟨g.labels 0, hgQ (g.labels_mem 0)⟩
  obtain ⟨p⟩ := (DiskCovering.Geometry.CentralPatch.CentralBlockGraph.connected root).preconnected x y
  have along : ∀ {x y : ↥Q}, (DiskCovering.Geometry.CentralPatch.CentralBlockGraph.graph c Q).Walk x y →
      ∀ f : VoronoiFace c, f.val ⊆ Q → x.val ∈ f.val →
      ∀ g : VoronoiFace c, g.val ⊆ Q → y.val ∈ g.val → P f → P g := by
    intro x y q
    induction q with
    | @nil u =>
      intro f hfQ hxf g hgQ hxg hf
      exact incident h root hroot hdeep P hpair u.property
        f g hfQ hgQ hxf hxg hf
    | @cons x t y hxt q ih =>
      intro f hfQ hxf g hgQ hyg hf
      obtain ⟨k, hxk, htk, hkQ⟩ := original_edge_has_face h root hroot hdeep hcard
        x.property t.property hxt
      have hk : P k := incident h root hroot hdeep P hpair x.property
        f k hfQ hkQ hxf hxk hf
      exact ih k hkQ htk g hgQ hyg hk
  exact along p f hfQ (f.labels_mem 0) g hgQ (g.labels_mem 0) hf


end
end DiskCovering.Geometry.CentralPatch.CentralPatchFacePropagation
