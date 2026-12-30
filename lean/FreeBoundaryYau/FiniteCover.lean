-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# Covering spaces with finitely many sheets

They are Hausdorff or compact if the base is.  The connected components of a finite covering space of a compact connected manifold are
covering spaces themselves.
-/

@[expose] public section

open Set Filter Topology

noncomputable section

namespace FreeBoundaryYau

variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M] {p : N → M}

/-- A covering space of a Hausdorff space is a Hausdorff space. -/
theorem t2Space_of_isCoveringMap [T2Space M] (hp : IsCoveringMap p) : T2Space N := by
  refine ⟨fun u w huw => ?_⟩
  by_cases h : p u = p w
  · exact hp.isSeparatedMap u w h huw
  · obtain ⟨V, V', hV, hV', hu, hw, hd⟩ := t2_separation h
    exact ⟨p ⁻¹' V, p ⁻¹' V', hV.preimage hp.continuous, hV'.preimage hp.continuous, hu, hw, hd.preimage p⟩

/-- A covering space with finite nonempty fibers of a compact Hausdorff space is compact. -/
theorem compactSpace_of_isCoveringMap [T2Space M] [CompactSpace M] (hp : IsCoveringMap p)
    (hfin : ∀ y, Finite (p ⁻¹' {y})) (hne : ∀ y, (p ⁻¹' {y}).Nonempty) : CompactSpace N := by
  have key : ∀ y : M, ∃ K ∈ 𝓝 y, IsCompact (p ⁻¹' K) := by
    intro y
    have hev := hp y
    haveI := hev.1
    haveI := hfin y
    haveI := (hne y).to_subtype
    let t := hev.toTrivialization
    obtain ⟨K, hK, hKt, hKc⟩ := local_compact_nhds (t.open_baseSet.mem_nhds hev.mem_toTrivialization_baseSet)
    refine ⟨K, hK, ?_⟩
    have h1 : p ⁻¹' K = t.toOpenPartialHomeomorph.symm '' (K ×ˢ univ) := by
      ext u
      constructor
      · intro hu
        have h2 : u ∈ t.source := t.mem_source.2 (hKt hu)
        refine ⟨t u, ⟨?_, mem_univ _⟩, t.toOpenPartialHomeomorph.left_inv h2⟩
        rw [t.coe_fst h2]
        exact hu
      · rintro ⟨⟨z, g⟩, ⟨hz, -⟩, rfl⟩
        have h2 : (z, g) ∈ t.target := t.mem_target.2 (hKt hz)
        change p (t.toOpenPartialHomeomorph.symm (z, g)) ∈ K
        rw [t.proj_symm_apply h2]
        exact hz
    rw [h1]
    refine (hKc.prod isCompact_univ).image_of_continuousOn (t.toOpenPartialHomeomorph.continuousOn_symm.mono ?_)
    rintro ⟨z, g⟩ ⟨hz, -⟩
    exact t.mem_target.2 (hKt hz)
  choose K hK hKc using key
  obtain ⟨F, hF⟩ := CompactSpace.elim_nhds_subcover K hK
  refine ⟨?_⟩
  have h1 : (univ : Set N) = ⋃ y ∈ F, p ⁻¹' K y := by
    refine (eq_univ_of_forall fun u => ?_).symm
    have h2 : p u ∈ ⋃ y ∈ F, K y := by rw [hF]; trivial
    simpa using h2
  rw [h1]
  exact F.isCompact_biUnion fun y _ => hKc y

/-- The connected components of a covering space of a locally connected space are open. -/
theorem isOpen_connectedComponent_of_isCoveringMap [LocallyConnectedSpace M] (hp : IsCoveringMap p) (u₀ : N) :
    IsOpen (connectedComponent u₀) := by
  rw [isOpen_iff_mem_nhds]
  intro u hu
  obtain ⟨φ, hφ, hpφ⟩ := hp.isLocalHomeomorph u
  obtain ⟨V, hVt, hV, huV, hVc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› (φ u) φ.target
    (φ.open_target.mem_nhds (φ.map_source hφ))
  have h1 : IsOpen (φ.symm '' V) := φ.symm.isOpen_image_of_subset_source hV hVt
  have h2 : IsPreconnected (φ.symm '' V) := hVc.isPreconnected.image _ (φ.continuousOn_symm.mono hVt)
  have h3 : u ∈ φ.symm '' V := ⟨φ u, huV, φ.left_inv hφ⟩
  rw [connectedComponent_eq hu]
  exact mem_of_superset (h1.mem_nhds h3) (h2.subset_connectedComponent h3)

/-- Each connected component of a finite covering space of a compact connected space, locally connected and Hausdorff, is a covering space. -/
theorem isCoveringMap_connectedComponent [T2Space M] [CompactSpace M] [ConnectedSpace M] [LocallyConnectedSpace M]
    (hp : IsCoveringMap p) (hfin : ∀ y, Finite (p ⁻¹' {y})) (hne : ∀ y, (p ⁻¹' {y}).Nonempty) (u₀ : N) :
    IsCoveringMap (fun u : connectedComponent u₀ => p u) ∧ ∀ y, ∃ u ∈ connectedComponent u₀, p u = y := by
  have : T2Space N := t2Space_of_isCoveringMap hp
  have : CompactSpace N := compactSpace_of_isCoveringMap hp hfin hne
  have ho := isOpen_connectedComponent_of_isCoveringMap hp u₀
  have hc : IsCompact (connectedComponent u₀) := isClosed_connectedComponent.isCompact
  have : CompactSpace (connectedComponent u₀) := isCompact_iff_compactSpace.1 hc
  refine ⟨isLocalHomeomorph_iff_isCoveringMap.1 (hp.isLocalHomeomorph.comp ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph), ?_⟩
  have h1 : IsClopen (p '' connectedComponent u₀) := ⟨(hc.image hp.continuous).isClosed, hp.isLocalHomeomorph.isOpenMap _ ho⟩
  have h2 : p '' connectedComponent u₀ = univ := h1.eq_univ ⟨p u₀, u₀, mem_connectedComponent, rfl⟩
  intro y
  have h3 : y ∈ p '' connectedComponent u₀ := by rw [h2]; trivial
  exact h3

end FreeBoundaryYau
