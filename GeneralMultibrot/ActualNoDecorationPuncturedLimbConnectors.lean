/- Compact continuum-wise connectedness of the actual punctured
limb, deriving it from the actual whole-wake satellite decomposition.
Use only the true center's closed multiplier disk radial paths
and compact connected actual child limbs; neither original root
nor any other point is silently discarded. -/
module
public import GeneralMultibrot.ActualNoDecorationWholeWake
public import GeneralMultibrot.ActualPrimitivePuncturedCopyConnected
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualNoDecorationWholeWake
open GeneralMultibrot.ActualNoDecorationLowChamber GeneralMultibrot.ActualNoDecorationCenterCut
open GeneralMultibrot.ActualPrimitivePuncturedCopyConnected GeneralMultibrot.ActualNarrowRetainedCutExport
open GeneralMultibrot.ActualSatelliteClosedLimb GeneralMultibrot.ActualNarrowGateCore
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.PreperiodicParameterLanding GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualWakeHyperbolicSupport
open GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualNoDecorationSameParent GeneralMultibrot.ActualNoDecorationLocalChamber
namespace GeneralMultibrot.ActualNoDecorationPuncturedLimbConnectors
set_option maxHeartbeats 3500000

theorem actual_punctured_limb_compact_connectors
    {d p:ℕ}(hd:2≤d)(hp:2≤p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a r:ℂ}(ha:IsCenter d a p)
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hrPar:r∈parabolicReturnParameters d p)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)(hBP:(phaseAngle B)^(d^p)=phaseAngle B)
    (hA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>]0) (𝓝 r))
    (hB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>]0) (𝓝 r))
    (haW:a∈Wake E A B r (parameterStrip E (1,(A+B)/2))):
    let K:=Limb E A B r (parameterStrip E (1,(A+B)/2))
    ∀x∈K\{r},∃C:Set ℂ,IsCompact C∧IsPreconnected C∧C⊆K\{r}∧a∈C∧x∈C:=by
  let K:=Limb E A B r (parameterStrip E (1,(A+B)/2))
  let W:=Wake E A B r (parameterStrip E (1,(A+B)/2))
  let G:=Cut E A B r
  let H:=connectedComponentIn (hyperbolicLocus d) a
  let S:=closure H
  have hp₀:0<p:=by omega
  have haH:a∈hyperbolicLocus d:=ha.hasAttractingCycle hd
  have haP:a∈attractingPeriodLocus d p:=⟨0,ha,by rw[ha.multiplier_zero hd,norm_zero];norm_num⟩
  have hLine:CutTopology.Line (multibrotSet d) G r:=actual_parameter_closed_pair_line hd E
    (parameterStrip_lands_phase hd E hA) (parameterStrip_lands_phase hd E hB)
  obtain ⟨hK,hKC,hKM,hrK⟩:=actual_closed_limb hd E hA hB (a:=parameterStrip E (1,(A+B)/2))
  have hrNot:r∉H:=by intro he;exact hyperbolic_not_parabolicReturn hd (connectedComponentIn_subset _ _ he) hrPar
  have hHM:H⊆multibrotSet d:=subset_closure.trans (hyperbolicComponent_closure_subset_multibrot hd a)
  have hHW:H⊆W:=fun x hx=>(actual_hyperbolic_component_inside_wake hd E haH hrPar hA hB haW hx).1
  have hHK:H⊆K:=fun x hx=>⟨hHM hx,Or.inl (hHW hx)⟩
  have hSK:S⊆K:=closure_minimal hHK hK.isClosed
  obtain ⟨M⟩:=hyperbolicComponent_biholomorphic_multiplier_chart hd haP
  have hMCenter:M.center=a:=by
    symm;apply M.center_unique hd (mem_connectedComponentIn haH)
    rw[attractingMultiplier_eq_of_exact_attracting hd ha (by rw[ha.multiplier_zero hd,norm_zero];norm_num),ha.multiplier_zero hd]
  have hBase(x:ℂ)(hx:x∈S)(hne:x≠r):
      ∃C:Set ℂ,IsCompact C∧IsPreconnected C∧C⊆K\{r}∧a∈C∧x∈C:=by
    obtain ⟨Q,hQ⟩:=actual_hyperbolic_center_to_closure_path hd haP M hx
    have hQH(t:unitInterval)(ht:t≠1):Q t∈H:=hQ t ht
    have hQK:range Q⊆K\{r}:=by
      rintro _ ⟨t,rfl⟩
      by_cases ht:t=1
      · subst t;rw[Q.target];exact ⟨hSK hx,hne⟩
      · exact ⟨hHK (hQH t ht),fun he=>hrNot (he ▸ hQH t ht)⟩
    exact ⟨range Q,isCompact_range Q.continuous,isPreconnected_range Q.continuous,hQK,
      ⟨0,Q.source.trans hMCenter⟩,⟨1,Q.target⟩⟩
  change ∀x∈K\{r},∃C:Set ℂ,IsCompact C∧IsPreconnected C∧C⊆K\{r}∧a∈C∧x∈C
  intro x hx
  by_cases hs:x∈S
  · exact hBase x hs hx.2
  · have hxW:x∈W:=hx.1.2.resolve_right fun hg=>
      hx.2 (mem_singleton_iff.1 (hLine.2 ▸ ⟨hKM hx.1,hg⟩))
    obtain ⟨q,hq,s,c,z,C,D,hCD,hD1,hLink,hz,hPrim,hsH,hsC,hsr,hC,hD,hcW,hxC,hChild⟩:=
      actual_no_irrational_decorations_whole_wake hd hp E hE ha hr hrPar hAB hB1 hAP hBP hA hB
        haW (hKM hx.1) hxW hs
    let T:=Limb E C D s (parameterStrip E (1,(C+D)/2))
    obtain ⟨hT,hTC,hTM,hsT⟩:=actual_closed_limb hd E hC.2.2 hD.2.2 (a:=parameterStrip E (1,(C+D)/2))
    have hTK:T⊆K\{r}:=by
      intro v hv
      refine ⟨⟨hTM hv,Or.inl (hChild hv)⟩,?_⟩
      intro he
      have hrG:r∈G:=Or.inl ⟨0,le_rfl,by simp[completedParameterRay,GeneralMultibrot.ActualDynamicalSectorSeparation.extendLanding]⟩
      have hrW:r∈W:=he ▸ hChild hv
      have hrNotG:r∈Gᶜ:=connectedComponentIn_subset _ _ hrW
      exact hrNotG hrG
    obtain ⟨J,hJc,hJ,hJK,haJ,hsJ⟩:=hBase s hsH hsr
    have hxT:x∈T:=⟨hKM hx.1,Or.inl hxC⟩
    exact ⟨J∪T,hJc.union hT,hJ.union s hsJ hsT hTC.isPreconnected,union_subset hJK hTK,Or.inl haJ,Or.inr hxT⟩

/-- Fully literal canonical narrow-copy caller: no extra
punctured connectivity or no-decoration proposition is supplied.
The defining center is the same a in the original narrow copy,
and the original root r and phase pair come from that genuinely
marked center's actual characteristic wake. -/
theorem actual_punctured_canonical_narrow_copy_connected
    {d p:ℕ}(hd:2≤d)(hp:2≤p){r a q₀:ℂ}{A B:ℝ}{P₀ V₀:Set ℂ}
    (ha:IsCenter d a p)(G₀:Gate (n:=p) hd a q₀ A B 1 P₀ V₀)
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hPar:r∈parabolicReturnParameters d p)
    (hAB:A<B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)(hBP:(phaseAngle B)^(d^p)=phaseAngle B)
    (hRA:Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) (phaseAngle A)) (𝓝[>]0) (𝓝 r))
    (hRB:Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) (phaseAngle B)) (𝓝[>]0) (𝓝 r))
    (haW:a∈Wake (canonicalExteriorData d hd) A B r (parameterStrip (canonicalExteriorData d hd) (1,(A+B)/2)))
    (hPortrait:∀c∈multibrotSet d,c∈Wake (canonicalExteriorData d hd) A B r
      (parameterStrip (canonicalExteriorData d hd) (1,(A+B)/2))→
      ∃q:ℂ,∃P V:Set ℂ,Gate (n:=p) hd c q A B 1 P V∧1<‖cycleMultiplier d c q p‖)
    {jA jB:ℤ}(hjA:(d:ℝ)^p*A=A+jA)(hjB:(d:ℝ)^p*B=B+jB)
    (haN:a∈actualNarrowCopy hd (canonicalExteriorData d hd) p A B r\{r}):
    IsConnected (actualNarrowCopy hd (canonicalExteriorData d hd) p A B r\{r}):=by
  let E:=canonicalExteriorData d hd
  have hp₀:0<p:=by omega
  have hE:∀c,E.chart c=parameterPhi d hd c:=canonicalExteriorData_eq d hd
  have hRoot:∃N:ℕ,0<N∧∃b:ℂ,orbitPoint d r b N=b∧cycleMultiplier d r b N=1:=by
    obtain ⟨b,hb,hμ⟩:=hPar
    exact ⟨p,hp₀,b,hb.2,hμ⟩
  obtain ⟨hNK,hSep⟩:=actual_narrow_copy_cut_separators_from_gate_profile hd G₀ hRoot hRA hRB haW hPortrait hjA hjB
  obtain ⟨_,_,hKM,_⟩:=actual_closed_limb hd E hRA hRB (a:=parameterStrip E (1,(A+B)/2))
  exact punctured_copy_connected_from_compact_connectors hKM hNK haN
    (actual_punctured_limb_compact_connectors hd hp E hE ha hr hPar hAB hB1 hAP hBP hRA hRB haW) hSep

end GeneralMultibrot.ActualNoDecorationPuncturedLimbConnectors
