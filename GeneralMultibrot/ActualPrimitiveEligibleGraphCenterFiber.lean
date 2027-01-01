/- The actual compact OO/Weak eligibility graph has at model zero
only genuinely linked original defining-period centers. Re-type its
literal graph to model-first fibers, preserving the original
parameter, all physical marks, and compactness. No surrogate
center/root count is used. -/
module
public import GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
public import GeneralMultibrot.ActualPrimitiveCompactLinkedModelCensus
public import GeneralMultibrot.ActualPrimitiveFinitePunctureRank
public import GeneralMultibrot.ActualFineIslandLocalDegree
public import GeneralMultibrot.ActualLittleFillProperties

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualFineIslandLocalDegree
open GeneralMultibrot.ActualPrimitiveFinitePunctureRank
namespace GeneralMultibrot.ActualPrimitiveEligibleGraphCenterFiber
set_option autoImplicit false
set_option maxHeartbeats 4500000

def modelFirstGraph (Γ:Set (ℂ × ℂ))(Y:Set ℂ):Set (Y × ℂ):=
  {p|(p.2,p.1.val)∈Γ}

theorem actual_model_first_graph_compact {Γ:Set (ℂ × ℂ)}{Y:Set ℂ}
    (hΓ:IsCompact Γ)(hY:∀p∈Γ,p.2∈Y):IsCompact (modelFirstGraph Γ Y):=by
  letI:CompactSpace Γ:=isCompact_iff_compactSpace.1 hΓ
  let f:Γ→Y × ℂ:=fun z=>(⟨z.val.2,hY z.val z.2⟩,z.val.1)
  have hf₁:Continuous (fun z:Γ=>(⟨z.val.2,hY z.val z.2⟩:Y)):=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have hf:Continuous f:=hf₁.prodMk (continuous_fst.comp continuous_subtype_val)
  have he:range f=modelFirstGraph Γ Y:=by
    ext z;constructor
    · rintro ⟨p,rfl⟩;exact p.2
    · intro hz
      refine ⟨⟨(z.2,z.1.val),hz⟩,?_⟩
      apply Prod.ext
      · exact Subtype.ext rfl
      · rfl
  rw[←he]
  exact isCompact_range hf

/-- On the model-zero fiber the true original return takes 0 to 0;
its actual earlier phases are distinct. A physical disk neighborhood
of the very same little fill avoids every earlier original critical
mark and retains the defining-center Linked path. -/
theorem actual_zero_model_eligible_center_linked {d n:ℕ}(hd:2≤d)
    {g:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart g K U)
    (σ:ℂ)(L:ℝ)(Up:Set ℂ)(a:ℂ)(Y:Set ℂ){c:ℂ}
    (hΓ:(c,0)∈ActualEligibleGraph (d:=d) (n:=n) X σ L Up a Y):
    IsCenter d c (n+1)∧∃V:Set ℂ,Linked d (n+1) c V a∧
      Nonempty (ℂ≃ₜ↥V)∧0∈V∧∀i:Fin (n+1),0 < i.val → criticalOrbit d c i.val∉V:=by
  obtain ⟨hY,hClosed,W,R,hRU,hRV,hM,hSep,hLink,J,β,hJ,hJ0,hImg,O,hO,hKO,hConj,hAE⟩:=hΓ
  let f:=criticalIter d c
  let p:=n+1
  let K₀:=littleFill R.L
  have hp:0<p:=Nat.zero_lt_succ n
  have hFix:f^[p] 0=0:=by
    apply J.injective
    have he:=hConj 0 (hKO R.zero)
    simpa[f,p,criticalIter,hJ0,zero_pow (by omega:d≠0)] using he
  have hPer:IsPeriodicPt f p 0:=hFix
  have hpmin:0<Function.minimalPeriod f 0:=hPer.minimalPeriod_pos hp
  have hle:Function.minimalPeriod f 0≤p:=hPer.minimalPeriod_le hp
  have hge:p≤Function.minimalPeriod f 0:=by
    by_contra! hlt
    exact R.skip 0 (littleFill_subset_U R.L R.zero) _ hpmin hlt (Function.iterate_minimalPeriod (f:=f) (x:=0))
  have hc:IsCenter d c p:=⟨hp,le_antisymm hle hge⟩
  have hAvoidK:∀i:Fin p,0 < i.val → criticalOrbit d c i.val∉K₀:=by
    intro i hi hMark
    have hD:=hSep 0 (by omega:n+1>0) i.val i.isLt (by omega:0≠i.val)
    have hK0:criticalOrbit d c i.val∈(criticalIter d c)^[0] ''littleFill R.L:=by
      simpa[K₀] using hMark
    have hKi:criticalOrbit d c i.val∈(criticalIter d c)^[i.val] ''littleFill R.L:=
      mem_image_of_mem _ R.zero
    exact Set.disjoint_left.1 hD hK0 hKi
  let P:=(fun i:Fin p=>criticalOrbit d c i.val) '' {i:Fin p|0 < i.val}
  have hP:P.Finite:=(Set.toFinite _).image _
  have hKO':K₀⊆Pᶜ:=by
    intro z hz
    rintro ⟨i,hi,rfl⟩
    exact hAvoidK i hi hz
  obtain ⟨hK,hKc,hKf,hKn⟩:=actual_little_fill_geometry hd hp R.L R.component R.bounded R.full R.skip R.zero
  obtain ⟨V,hVo,hVc,hVb,hVf,hKV,hVP⟩:=actual_connected_full_neighborhood hK hKc hKf hKn
    hP.isClosed.isOpen_compl hKO'
  have hV0:0∈V:=hKV R.zero
  have hVConn:IsConnected V:=⟨⟨0,hV0⟩,hVc⟩
  have hPlane:=actual_full_domain_plane hVo hVConn hVb hVf
  refine ⟨hc,V,hLink V hVo hKV,hPlane,hV0,?_⟩
  intro i hi hz
  exact hVP hz (mem_image_of_mem _ hi)

end GeneralMultibrot.ActualPrimitiveEligibleGraphCenterFiber
