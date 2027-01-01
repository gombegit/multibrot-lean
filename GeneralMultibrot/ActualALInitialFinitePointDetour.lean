/- Remove the finite true old vertices from the open
avoiding domain before the finite-ray crossing selection.
Preserve the actual completed endpoints by joining inside
the true open middle component minus the finite points
and retaining both original cut-free endpoint tails.
Recovered source pending fresh checking. -/
module
public import GeneralMultibrot.ActualALFiniteRankSimplePath
public import GeneralMultibrot.TauCeti.Geometry.Manifold.Connected

@[expose] public section
open Set Filter Topology Function unitInterval
open GeneralMultibrot
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2200000

theorem actual_AL_finite_point_detour {D X:Set ℂ}(hD:IsOpen D)(hX:X.Finite)
    {p q:ℂ}(γ:Path p q)(hne:p≠q)(hp:p∉X)(hq:q∉X)
    (hγ:∀t∈Ioo (0:I) 1,γ t∈D):
    ∃δ:Path p q,Injective δ∧∀t∈Ioo (0:I) 1,δ t∈(D \ X):=by
  obtain ⟨s,t,hs,hst,ht,h0,h1⟩:=actual_AL_endpoint_cut_tails γ hX.isClosed hp hq
  let O:=connectedComponentIn D (γ s)
  have hOs:IsOpen O:=hD.connectedComponentIn
  have hOp:IsPreconnected O:=isPreconnected_connectedComponentIn
  have hsD:γ s∈D:=hγ s ⟨hs,hst.trans ht⟩
  have hS:γ s∈O:=mem_connectedComponentIn hsD
  have hMD:γ '' Icc s t⊆D:=by
    rintro _ ⟨u,hu,rfl⟩
    exact hγ u ⟨hs.trans_le hu.1,hu.2.trans_lt ht⟩
  have hMO:γ '' Icc s t⊆O:=(isPreconnected_Icc.image _ γ.continuous.continuousOn).subset_connectedComponentIn
    ⟨s,⟨le_rfl,hst.le⟩,rfl⟩ hMD
  have hT:γ t∈O:=hMO ⟨t,⟨hst.le,le_rfl⟩,rfl⟩
  have hS':γ s∈(O \ X):=⟨hS,h0 s ⟨s.2.1,le_rfl⟩⟩
  have hT':γ t∈(O \ X):=⟨hT,h1 t ⟨le_rfl,t.2.2⟩⟩
  have hO':IsOpen ((O \ X)):=hOs.sdiff hX.isClosed
  have hP':IsPreconnected ((O \ X)):=
    TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank (E:=ℂ)
      (by simp [Complex.rank_real_complex]) hOs hOp hX.isClosed hX.isDiscrete
  have hPath:IsPathConnected ((O \ X)):=hO'.isConnected_iff_isPathConnected.mp ⟨⟨_,hS'⟩,hP'⟩
  obtain ⟨ν,hν⟩:=hPath.joinedIn _ hS' _ hT'
  let μ₀:Path p (γ s):=(γ.subpath 0 s).cast γ.source.symm rfl
  let μ₁:Path (γ t) q:=(γ.subpath t 1).cast rfl γ.target.symm
  let ω:=μ₀.trans (ν.trans μ₁)
  have hPieces(u:I):(∃v,ω u=μ₀ v)∨(∃v,ω u=ν v)∨∃v,ω u=μ₁ v:=by
    rcases GeneralMultibrot.PrimitivePathArcs.trans_mem μ₀ (ν.trans μ₁) u with h|⟨v,hv⟩
    · exact Or.inl h
    · rcases GeneralMultibrot.PrimitivePathArcs.trans_mem ν μ₁ v with ⟨w,hw⟩|⟨w,hw⟩
      · exact Or.inr (Or.inl ⟨w,hv.trans hw⟩)
      · exact Or.inr (Or.inr ⟨w,hv.trans hw⟩)
  have hRange:range ω⊆((D \ X))∪{p,q}:=by
    rintro z ⟨v,rfl⟩
    rcases hPieces v with ⟨w,hw⟩|⟨w,hw⟩|⟨w,hw⟩
    · have he:μ₀ w∈range (γ.subpath 0 s):=⟨w,rfl⟩
      rw [Path.range_subpath_of_le _ _ _ (unitInterval.nonneg s)] at he
      obtain ⟨r,hr,heq⟩:=he
      rw [hw,←heq]
      by_cases e:r=0
      · right;rw [e,γ.source];simp
      · left;exact ⟨hγ r ⟨lt_of_le_of_ne hr.1 (Ne.symm e),hr.2.trans_lt (hst.trans ht)⟩,h0 r hr⟩
    · left;rw [hw]
      exact ⟨connectedComponentIn_subset _ _ (hν w).1,(hν w).2⟩
    · have he:μ₁ w∈range (γ.subpath t 1):=⟨w,rfl⟩
      rw [Path.range_subpath_of_le _ _ _ (unitInterval.le_one t)] at he
      obtain ⟨r,hr,heq⟩:=he
      rw [hw,←heq]
      by_cases e:r=1
      · right;rw [e,γ.target];simp
      · left;exact ⟨hγ r ⟨(hs.trans hst).trans_le hr.1,lt_of_le_of_ne hr.2 e⟩,h1 r hr⟩
  obtain ⟨δ,hδ,hδRange⟩:=actual_AL_arc_of_completed_path ω hne
  refine ⟨δ,hδ,?_⟩
  intro u hu
  rcases hRange (hδRange (mem_range_self u)) with h|h
  · exact h
  · simp only [mem_insert_iff,mem_singleton_iff] at h
    rcases h with h|h
    · exact False.elim (hu.1.ne' (hδ (h.trans δ.source.symm)))
    · exact False.elim (hu.2.ne (hδ (h.trans δ.target.symm)))

end GeneralMultibrot.ActualALMeasuredSelection
