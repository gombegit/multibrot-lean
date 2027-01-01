/-
Private general-degree Multibrot DL5. A true added compact
obstacle component need not be path connected. Its continued
actual sector lift plus its ONE genuine real attachment is a
compact preconnected subset of the closed ideal strip. This
gives genuine planar crossing against free slits without using
local connectivity of the Julia set.
-/
module
public import GeneralMultibrot.ActualDLPhysicalAttachmentLabels

@[expose] public section
open Set Filter Topology Function
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1600000

/-- Relative connected components are closed in their actual
relative domain; proved directly using the standard subtype
component closure rather than an ambient local-connectivity
assertion. -/
theorem actual_relative_component_closure {X:Type*}[TopologicalSpace X]
    {F:Set X}{a b:X}(ha:a∈F)(hb:b∈F)
    (hcl:b∈closure (connectedComponentIn F a)):
    b∈connectedComponentIn F a:=by
  rw [connectedComponentIn_eq_image ha] at hcl⊢
  have hb':(⟨b,hb⟩:F)∈closure (connectedComponent (⟨a,ha⟩:F)):=
    closure_subtype.mpr hcl
  rw [isClosed_connectedComponent.closure_eq] at hb'
  exact ⟨⟨b,hb⟩,hb',rfl⟩

/-- Actual compact added component, lifted through its genuine
sector and completed at its actual precise real attachment. It
is a true preconnected physical continuum, not an arbitrarily
chosen connecting path. Every nonideal point in it lies in the
actual lifted added obstacle T\K. -/
theorem actual_lifted_attachment_compact_continuum {T K Y:Set ℂ}{θ P:ℂ→ℂ}{h:ℝ}
    {R:ReflectedOrdinaryEnd θ P h}(D:LiftedAttachment T K Y θ P h R)
    (hTc:IsCompact T){w:ℂ}(hw:w∈D.region)(hTw:P w∈T\K):
    ∃ C:Set ℂ,IsCompact C∧IsPreconnected C∧w∈C∧(D.mark:ℂ)∈C∧
      C⊆insert (D.mark:ℂ) (S h∩P⁻¹'(T\K)):=by
  obtain ⟨hPwB,hLw⟩:=D.region_project hw
  let Z:=connectedComponentIn (T\K) (P w)
  obtain ⟨hZB,hpZ⟩:=D.sector.components _ ⟨hPwB,hTw⟩
  have hZsub:Z⊆T\K:=connectedComponentIn_subset _ _
  have hZT:closure Z⊆T:=closure_minimal (hZsub.trans sdiff_subset) hTc.isClosed
  have hCl:closure Z=insert D.sector.p Z:=by
    apply subset_antisymm ?_ (insert_subset hpZ subset_closure)
    intro y hy
    by_cases hyK:y∈K
    · exact Or.inl (D.sector.unique y (closure_mono hZB hy) hyK)
    · exact Or.inr (actual_relative_component_closure hTw ⟨hZT hy,hyK⟩ hy)
  have hZc:IsCompact (closure Z):=hTc.of_isClosed_subset isClosed_closure hZT
  have hZpre:IsPreconnected (closure Z):=isPreconnected_connectedComponentIn.closure
  classical
  let F:ℂ→ℂ:=fun z=>if z=D.sector.p then (D.mark:ℂ) else D.L z
  have hFp:F D.sector.p=(D.mark:ℂ):=if_pos rfl
  have hFZ:∀z∈Z,F z=D.L z:=by
    intro z hz
    dsimp [F]
    exact if_neg (fun (he:z=D.sector.p)=>(hZsub hz).2 (he.symm ▸ D.sector.contact))
  have hFc:ContinuousOn F (closure Z):=by
    rw [hCl]
    intro z hz
    by_cases hp:z=D.sector.p
    · subst z
      apply ContinuousWithinAt.insert
      rw [ContinuousWithinAt,hFp]
      have hLim:Tendsto D.L (𝓝[Z] D.sector.p) (𝓝 (D.mark:ℂ)):=
        (D.realLimit.mono_left (nhdsWithin_mono _ hZB)).mono_right nhdsWithin_le_nhds
      refine hLim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy using (hFZ y hy).symm
    · have hzZ:z∈Z:=hz.resolve_left hp
      apply ContinuousWithinAt.insert'
      exact ((D.cont.continuousWithinAt (hZB hzZ)).mono hZB).congr_of_mem hFZ hzZ
  let C:=F '' closure Z
  refine ⟨C,hZc.image_of_continuousOn hFc,hZpre.image _ hFc,?_ ,?_ ,?_⟩
  · have hy:P w∈Z:=mem_connectedComponentIn hTw
    exact ⟨P w,subset_closure hy,(hFZ _ hy).trans hLw⟩
  · exact ⟨D.sector.p,hpZ,hFp⟩
  · rintro _ ⟨y,hy,rfl⟩
    rw [hCl] at hy
    rcases hy with he|hy
    · subst y;rw [hFp];exact mem_insert _ _
    · refine Or.inr ?_
      rw [hFZ _ hy]
      exact ⟨D.maps (hZB hy),by change P (D.L y)∈T\K;rw [D.proj _ (hZB hy)];exact hZsub hy⟩

end GeneralMultibrot.ActualDLRealAttachment
