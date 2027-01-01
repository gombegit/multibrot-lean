/-
Private general-degree Multibrot. Genuine global universal-cover
inclusion of one actual normalized star disk; its local lower flower
marks transfer to ordinary finite HP marks of the SAME chosen global
lift, pinned by exact physical covering equality.
-/
module
public import GeneralMultibrot.ActualStarOrdinaryPhaseLimit
public import GeneralMultibrot.CanonicalOrdinarySideClass

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.ActualStarDiskIdealArcs GeneralMultibrot.ActualStarOrdinaryPhaseLimit
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.SatelliteTwoCoords (chi)
open GeneralMultibrot.ActualDiskRectangleExistence (real_add_I_ne)
open GeneralMultibrot.ActualDiskMarkedWidth (disk)
noncomputable section
namespace GeneralMultibrot.ActualStarGlobalCoverMark
set_option maxHeartbeats 2400000

/-- Choose one exact global cover sheet at the actual star's center;
the entire normalized Δ_x disk embeds there holomorphically. -/
theorem actual_star_global_cover_embedding {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(base:ι){D:Set ℂ}(hD:IsOpen D)(hDY:D⊆Y)
    {ψ:ℂ→ℂ}{x:ℂ}(hψ:TauCeti.IsNormalizedRiemannMapOn ψ D x) :
    ∃ L:ℂ→ℂ,DifferentiableOn ℂ L disk∧MapsTo L disk (S (h base))∧
      (∀z∈D,P base (L (ψ z))=z)∧
      DifferentiableOn ℂ (chi ∘ se (h base) ∘ L) disk∧
      MapsTo (chi ∘ se (h base) ∘ L) disk disk∧InjOn (chi ∘ se (h base) ∘ L) disk := by
  obtain ⟨hInv,hInvd⟩:=CanonicalQuadCore.inv_holo hD hψ.differentiableOn hψ.bijOn.injOn
  let inv:=invFunOn ψ D
  have hψI:ψ '' D=disk:=hψ.bijOn.image_eq
  have hId:DifferentiableOn ℂ inv disk:=hψI ▸ hInvd
  have hIm:MapsTo inv disk D:=fun z hz=>(hInv z (hψI.symm ▸ hz)).1
  have hInvX:inv 0=x:=by
    have he:inv (ψ x)=x:=hψ.bijOn.injOn.leftInvOn_invFunOn hψ.base_mem
    rwa [hψ.map_base] at he
  obtain ⟨a,ha,he⟩:=(H.af base).surj x (hDY hψ.base_mem)
  obtain ⟨L,hLd,hLm,hLP,hL0⟩:=(H.af base).lift disk isOpen_ball (convex_ball _ _) inv hId (fun z hz=>hDY (hIm hz))
    0 (mem_ball_self one_pos) a ha (by rw [hInvX];exact he)
  have hLz:∀z∈D,P base (L (ψ z))=z:=fun z hz=>(hLP _ (hψ.mapsTo hz)).trans
    (hψ.bijOn.injOn.leftInvOn_invFunOn hz)
  let G:=chi ∘ se (h base) ∘ L
  have hSmap:MapsTo (se (h base) ∘ L) disk upperHP:=(se_maps (H.pos base)).comp hLm
  have hGm:MapsTo G disk disk:=fun z hz=>SatelliteTwoCoords.chi_mem (hSmap hz)
  have hGd:DifferentiableOn ℂ G disk:=SatelliteTwoCoords.chi_diff.comp ((se_diff (h base)).differentiableOn.comp hLd hLm) hSmap
  have hGi:InjOn G disk:=by
    intro z hz w hw he
    have hse:se (h base) (L z)=se (h base) (L w):=SatelliteTwoCoords.chi_inj (hSmap hz) (hSmap hw) he
    have hL:L z=L w:=by
      rw [←sl_se (H.pos base) (hLm hz),←sl_se (H.pos base) (hLm hw),hse]
    have hE:=congrArg (P base) hL
    rw [hLP _ hz,hLP _ hw] at hE
    exact ((hInv z (hψI.symm ▸ hz)).2).symm.trans ((congrArg ψ hE).trans (hInv w (hψI.symm ▸ hw)).2)
  exact ⟨L,hLd,hLm,hLz,hGd,hGm,hGi⟩

/-- Every actual selected lower flower-side point of the star disk
maps to a true finite global ordinary HP mark. The global end
transition is pinned by one interior physical point and is forced
by covering uniqueness on a genuine connected low collar.
The full within-disk ideal limit follows from the actual reflected
side germ, not continuity of an entire physical boundary. -/
theorem actual_star_sector_global_mark {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(base e:ι)
    {D K Ω:Set ℂ}{ψ φ θ R L:ℂ→ℂ}{x:ℂ}{r a b s:ℝ}
    (hψ:TauCeti.IsNormalizedRiemannMapOn ψ D x)
    (hLd:DifferentiableOn ℂ L disk)(hLm:MapsTo L disk (S (h base)))
    (hLz:∀z∈D,P base (L (ψ z))=z)
    (E:ExteriorPair K φ θ)(hYK:Y⊆Kᶜ)
    (U:ReflectedOrdinaryEnd θ (P e) (h e))
    (A:AnnularStripCover r (Ω\K) R)
    (hLow:∀O∈𝓝ˢ K,∃ε>0,∀z∈verticalStrip r,z.re<ε→R z∈O)
    (hRD:R '' cutSector r a b⊆D)
    (hs:s∈Ioo a b) (SG:SideGerm (ψ ∘ R) r a b s) :
    ∃ T T':ℂ→ℂ,∃ W:Lift (P e) (P base) (h e) (h base) T T',∃v:ℝ,
      Tendsto (chi ∘ se (h base) ∘ L) (𝓝[disk] (SG.F ((s:ℂ)*I)))
        (𝓝 (chi ((hpEndMark H W v:ℝ):ℂ))) := by
  let V:=cutSector r a b
  let q:=((s:ℂ)*I)
  obtain ⟨u,hu,hUlim⟩:=actual_sector_exterior_phase_limit E A (hs.1.trans hs.2) hLow hs
  obtain ⟨v,hv⟩:=U.axisPhase_onto_sphere hu
  obtain ⟨ε,hε,k,hkc,hkv,_,_,hkP⟩:=actual_local_ordinary_mark_inverse E hYK (H.af e) U v
  rw [hv] at hkc hkv hkP
  have hNear:(θ ∘ R) ⁻¹' ball u ε∈𝓝[V] q:=hUlim (ball_mem_nhds u hε)
  obtain ⟨W,hW,hWV⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hNear
  obtain ⟨δ,hδ,hBall⟩:=Metric.mem_nhds_iff.1 hW
  let Z:=ball q δ∩V
  have hZconn:IsPreconnected Z:=((convex_ball q δ).inter (cutSector_convex r a b)).isPreconnected
  have hZne:Z.Nonempty:=by
    obtain ⟨z,hz,hzV⟩:=mem_closure_iff_nhds.1 (sector_side_mem_closure A.pos hs) _ (ball_mem_nhds q hδ)
    exact ⟨z,hz,hzV⟩
  have hθnear:MapsTo (θ ∘ R) Z (ball u ε):=fun z hz=>hWV ⟨hBall hz.1,hz.2⟩
  have hRK:MapsTo R V Kᶜ:=fun z hz=>(A.maps hz.1).2
  let f:=k ∘ θ ∘ R
  let g:=L ∘ ψ ∘ R
  have hfm:MapsTo f Z (S (h e)):=fun z hz=>(hkP _ (hθnear hz) (E.theta_maps (hRK hz.2))).1
  have hfP:∀z∈Z,P e (f z)=R z:=fun z hz=>
    (hkP _ (hθnear hz) (E.theta_maps (hRK hz.2))).2.trans (E.right _ (hRK hz.2))
  have hRZ:DifferentiableOn ℂ R Z:=A.holo.mono (fun _ hz=>hz.2.1)
  have hRZK:MapsTo R Z Kᶜ:=fun _ hz=>hRK hz.2
  have hfC:ContinuousOn f Z:=hkc.comp (E.theta_diff.continuousOn.comp hRZ.continuousOn hRZK) hθnear
  have hψR:MapsTo (ψ ∘ R) V disk:=fun z hz=>hψ.mapsTo (hRD ⟨z,hz,rfl⟩)
  have hgm:MapsTo g Z (S (h base)):=fun z hz=>hLm (hψR hz.2)
  have hgP:∀z∈Z,P base (g z)=R z:=fun z hz=>hLz _ (hRD ⟨z,hz.2,rfl⟩)
  have hRZD:MapsTo R Z D:=fun z hz=>hRD ⟨z,hz.2,rfl⟩
  have hgC:ContinuousOn g Z:=hLd.continuousOn.comp
    (hψ.differentiableOn.continuousOn.comp hRZ.continuousOn hRZD) (fun _ hz=>hψR hz.2)
  obtain ⟨z₀,hz₀⟩:=hZne
  obtain ⟨T,T',L',hT0⟩:=(H.af e).exists_lift (H.af base) (hfm hz₀) (hgm hz₀) ((hfP z₀ hz₀).trans (hgP z₀ hz₀).symm)
  have hEq:∀z∈Z,T (f z)=g z:=(H.af base).uniq hZconn
    (L'.d.continuousOn.comp hfC hfm) hgC (L'.m.comp hfm)
    (fun z hz=>by rw [L'.c _ (hfm hz),hfP z hz,hgP z hz]) hz₀ hT0
  have hZevent:∀ᶠ z in 𝓝[V] q,z∈Z:=Filter.inter_mem
    (nhdsWithin_le_nhds (ball_mem_nhds q hδ)) self_mem_nhdsWithin
  have hfLim:Tendsto f (𝓝[V] q) (𝓝[S (h e)] (v:ℂ)):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,hZevent.mono hfm⟩
    have he:Tendsto k (𝓝 u) (𝓝 (v:ℂ)):=hkv ▸ (hkc.continuousAt (ball_mem_nhds u hε)).tendsto
    exact he.comp hUlim
  have hTlim:=((hpEndOrdinaryPoint H L' v).lim).comp hfLim
  have hChi:ContinuousAt chi ((hpEndMark H L' v:ℝ):ℂ):=by
    unfold chi;fun_prop (disch:=exact real_add_I_ne _)
  have hWhole:Tendsto (chi ∘ se (h base) ∘ L ∘ ψ ∘ R) (𝓝[V] q) (𝓝 (chi ((hpEndMark H L' v:ℝ):ℂ))):=
    (hChi.tendsto.comp hTlim).congr' (hZevent.mono fun z hz=>by
      change chi (se (h base) (T (f z)))=chi (se (h base) (g z))
      rw [hEq z hz])
  refine ⟨T,T',L',v,?_⟩
  exact sideGerm_pull_limit_to_disk SG hWhole

end GeneralMultibrot.ActualStarGlobalCoverMark
