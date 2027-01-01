/- Actual degree-one marked topological transport under a
global QC hybrid map between the physical compact-hole domains.
The boundary phase map is the true independently marked ordinary
coordinate; lower filter and physical equality are derived. -/
module
public import GeneralMultibrot.ActualALTopologicalEndTransport
public import GeneralMultibrot.ActualALPhysicalMarkedEndSystem
@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualALTopologicalEndTransport GeneralMultibrot.ActualALHybridCircleExtension
open GeneralMultibrot.ActualALClosedExteriorLogDeck GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem
noncomputable section
namespace GeneralMultibrot.ActualALActualHybridEndMap
set_option maxHeartbeats 2800000

theorem actual_hybrid_marked_end_map {K L X Y:Set ℂ}{φ θ ψ ξ P Q:ℂ→ℂ}{h k:ℝ}
    (A:ExteriorPair K φ θ)(B:ExteriorPair L ψ ξ)(hK:IsCompact K)(hL:IsCompact L)
    {J:ℂ≃ₜℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (hJ:NoWanderingDomains.IsQCAnalytic J b)(hImg:J '' K=L)
    {a:ℂ}(ha:a≠0)(hNorm:Tendsto (fun z:ℂ=>J z/z) (cobounded ℂ) (𝓝 a))
    (U:UniversalEnd X (𝓝ˢ K) θ P h)(V:UniversalEnd Y (𝓝ˢ L) ξ Q k)
    (R:ReflectedOrdinaryEnd θ P h)(R':ReflectedOrdinaryEnd ξ Q k)
    (hY:IsOpen Y)(hXout:X⊆Kᶜ)(hYout:Y⊆Lᶜ)(hXY:MapsTo J X Y):
    ∃C:OrdinaryCircleTransport (ξ∘J∘φ) (θ∘J.symm∘ψ),∃T:TopologicalEndTransport P Q J h k,
      ∀x:ℝ,R'.axisPhase (T.b x)=C.b (R.axisPhase x):=by
  obtain ⟨C⟩:=actual_hybrid_ordinary_circle_extension A B hK hL hJ hImg
  obtain ⟨u,hu,hU⟩:=actual_hybrid_exterior_normalization A B hL ha hNorm
  have hMaps:MapsTo (J∘φ) exterior Lᶜ:=fun z hz he=>by
    obtain ⟨w,hw,h⟩:=hImg.symm ▸ he
    exact A.phi_maps hz (J.injective h ▸ hw)
  have hG:MapsTo (ξ∘J∘φ) exterior exterior:=B.theta_maps.comp hMaps
  have hGc:ContinuousOn (ξ∘J∘φ) exterior:=B.theta_diff.continuousOn.comp
    (J.continuous.comp_continuousOn A.phi_diff.continuousOn) hMaps
  obtain ⟨log,hLog,hGz,hAxis,hPer⟩:=actual_closed_exterior_log_deck C hGc hG hu hU
  have hEnd:∀O∈𝓝ˢ L,∃δ>0,∀z∈S h,z.im<δ→J (P z)∈O:=by
    intro O hO
    have hPre:J⁻¹'O∈𝓝ˢ K:=by
      rw[mem_nhdsSet_iff_forall]
      intro z hz
      exact J.continuous.continuousAt (mem_nhdsSet_iff_forall.mp hO _ (hImg ▸ mem_image_of_mem J hz))
    exact U.af.low _ hPre
  have hOrd:∀z∈S h,ξ (J (P z))=(ξ∘J∘φ) (θ (P z)):=by
    intro z hz
    change ξ (J (P z))=ξ (J (φ (θ (P z))))
    rw[A.right _ (hXout (U.af.maps hz))]
  obtain ⟨T,hT⟩:=actual_marked_topological_end_transport (F:=J) hY U V R R'
    J.continuous.continuousOn hXY hEnd hOrd C hLog hGz hAxis hPer
  exact ⟨C,T,hT⟩

/-- A global homeomorphic comparison of the complete punctured
domains has injective lifted end maps, by constructing the
true reverse covering lift pinned at the physical image of a
single source point. Not merely peripheral deck injectivity. -/
theorem actual_homeomorphic_end_lift_inj {X Y:Set ℂ}{N N':Filter ℂ}
    {P Q:ℂ→ℂ}{h k:ℝ}{J:ℂ≃ₜℂ}
    (A:AF X N P h)(B:AF Y N' Q k)
    (hX:IsOpen X)(hYX:MapsTo J.symm Y X)
    (T:TopologicalEndTransport P Q J h k):InjOn T.T (S h):=by
  let z₀:ℂ:=(h/2:ℝ)*I
  have hz₀:z₀∈S h:=by simp[z₀,S,A.h_pos]
  let W:=S k
  let a:W:=⟨T.T z₀,T.maps hz₀⟩
  haveI:ContractibleSpace W:=(GeneralMultibrot.CanonicalStripAutomorphism.convex_S k).contractibleSpace ⟨a,a.2⟩
  haveI:LocallyPathConnectedSpace W:=(isOpen_S k).locallyPathConnectedSpace
  let g:C(W,X):=⟨fun z=>⟨J.symm (Q z),hYX (B.maps z.2)⟩,
    (continuousOn_iff_continuous_domRestrict.mp (J.symm.continuous.comp_continuousOn B.diff.continuousOn)).subtype_mk _⟩
  obtain ⟨L,⟨hL₀,hL⟩,_⟩:=(A.actual_cover hX).existsUnique_continuousMap_lifts g a ⟨z₀,hz₀⟩
    (Subtype.ext (by change P z₀=J.symm (Q (T.T z₀));rw[T.phys _ hz₀,J.symm_apply_apply]))
  classical
  let R:ℂ→ℂ:=fun z=>if hz:z∈W then (L ⟨z,hz⟩:ℂ) else z₀
  have hVal(z:ℂ)(hz:z∈W):R z=L ⟨z,hz⟩:=dif_pos hz
  have hR:ContinuousOn R W:=by
    rw[continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp L.continuous).congr (fun z=>(hVal _ z.2).symm)
  have hRm:MapsTo R W (S h):=fun z hz=>by rw[hVal z hz];exact (L _).2
  have hRphys(z:ℂ)(hz:z∈W):P (R z)=J.symm (Q z):=by
    rw[hVal z hz];exact congrArg Subtype.val (congrFun hL ⟨z,hz⟩)
  have hId:∀z∈S h,R (T.T z)=z:=A.uniq
    (GeneralMultibrot.CanonicalStripAutomorphism.convex_S h).isPreconnected
    (hR.comp T.cont T.maps) continuousOn_id (hRm.comp T.maps)
    (fun z hz=>by rw[hRphys _ (T.maps hz),T.phys _ hz,J.symm_apply_apply])
    hz₀ (by rw[hVal _ (T.maps hz₀)];exact congrArg Subtype.val hL₀)
  intro z hz w hw he
  rw[←hId z hz,←hId w hw,he]

end GeneralMultibrot.ActualALActualHybridEndMap
