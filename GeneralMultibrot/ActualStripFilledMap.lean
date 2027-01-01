/-
Private general-degree Multibrot. Actual strip lift induces a genuine
holomorphic map between the two complete filled peripheral disks.
All low-end matching is obtained from the true two-sided collar
filters and the marked strip limit, then the local physical inverse
cap charts sew the map across the designated compact continua.
-/
module
public import GeneralMultibrot.ActualFilledEndFilter
public import GeneralMultibrot.ActualFilledLiftSew

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualClosedAnnularQuotient
open GeneralMultibrot.ActualAnnularInterpolationMap (normalizedLog_open)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualFilledLiftSew
noncomputable section
namespace GeneralMultibrot.ActualStripFilledMap
set_option maxHeartbeats 1600000

/-- A true periodic holomorphic function on an entire strip descends
holomorphically through the normalized exponential. No continuity of
the representative logarithm is used. -/
theorem actual_periodic_holomorphic_descent {h:ℝ}{g:ℂ→ℂ}
    (hgd:DifferentiableOn ℂ g (verticalStrip h))
    (hgp:∀z∈verticalStrip h,g (z+I)=g z):
    ∃ A:ℂ→ℂ,DifferentiableOn ℂ A (roundAnnulus h)∧
      ∀z∈verticalStrip h,A (annularExp z)=g z:=by
  let A:=g ∘ normalizedLog
  have hEq:∀z∈verticalStrip h,A (annularExp z)=g z:=by
    intro z hz
    have he:annularExp (normalizedLog (annularExp z))=annularExp z:=annularExp_normalizedLog (exp_ne_zero (2*(Real.pi:ℂ)*z))
    obtain ⟨n,hn⟩:=annularExp_eq_imp_deck he.symm
    change g (normalizedLog (annularExp z))=g z
    rw [hn,peripheral_period_int hz hgp n]
  refine ⟨A,?_,hEq⟩
  intro w hw
  let z:=normalizedLog w
  have hw0:w≠0:=norm_pos_iff.mp (zero_lt_one.trans hw.1)
  have hz:annularExp z=w:=annularExp_normalizedLog hw0
  have hzS:z∈verticalStrip h:=normalizedLog_open hw
  have hA₀:AnalyticAt ℂ annularExp z:=by unfold annularExp;fun_prop
  obtain ⟨L,hLa,hL0,hLd,_,hRight⟩:=GeneralMultibrot.UnboundedPLYLin.exists_local_inverse
    hA₀ hz (annularExp_deriv z).differentiableAt.hasDerivAt (annularExp_deriv_ne z)
  have hLS:∀ᶠ v in 𝓝 w,L v∈verticalStrip h:=
    hLd.differentiableAt.continuousAt.eventually_mem
      (hL0 ▸ (GeneralMultibrot.BoundedLocalBranches.strip_open h).mem_nhds hzS)
  have hAE:A=ᶠ[𝓝 w] (g ∘ L):=by
    filter_upwards [hLS,hRight] with v hv he
    exact (congrArg A he.symm).trans (hEq _ hv)
  have hgAt:DifferentiableAt ℂ g (L w):=by
    rw [hL0]
    exact hgd.differentiableAt ((GeneralMultibrot.BoundedLocalBranches.strip_open h).mem_nhds hzS)
  exact ((hgAt.comp w hLd.differentiableAt).congr_of_eventuallyEq hAE).differentiableWithinAt

/-- Actual map of round annuli descended from an actual signed deck
equivariant holomorphic strip lift. -/
theorem actual_strip_annular_map {h k:ℝ}{T:ℂ→ℂ}{e:ℤ}
    (hT:DifferentiableOn ℂ T (verticalStrip h))
    (hTm:MapsTo T (verticalStrip h) (verticalStrip k))
    (hPer:∀z∈verticalStrip h,T (z+I)=T z+(e:ℂ)*I):
    ∃ A:ℂ→ℂ,DifferentiableOn ℂ A (roundAnnulus h)∧
      MapsTo A (roundAnnulus h) (roundAnnulus k)∧
      ∀z∈verticalStrip h,A (annularExp z)=annularExp (T z):=by
  let g:=annularExp ∘ T
  have hg:DifferentiableOn ℂ g (verticalStrip h):=
    (show Differentiable ℂ annularExp from fun z=>(annularExp_deriv z).differentiableAt).differentiableOn.comp
      hT (fun _ _=>mem_univ _)
  have hgP:∀z∈verticalStrip h,g (z+I)=g z:=by
    intro z hz
    change annularExp (T (z+I))=annularExp (T z)
    rw [hPer z hz,GeneralMultibrot.ActualLogCollarCone.annular_period_int]
  obtain ⟨A,hAd,hEq⟩:=actual_periodic_holomorphic_descent hg hgP
  refine ⟨A,hAd,?_,hEq⟩
  intro w hw
  let z:=normalizedLog w
  have hz:annularExp z=w:=annularExp_normalizedLog (norm_pos_iff.mp (zero_lt_one.trans hw.1))
  rw [←hz,hEq _ (normalizedLog_open hw)]
  exact annularExp_maps (hTm (normalizedLog_open hw))

/-- A bona fide marked strip lift, with actual lower-end transport,
induces the full holomorphic filled map. Both source and target are
complete actual filled charts, with their true inner physical inverse
and exterior annular coordinates. -/
theorem actual_strip_filled_map
    {D D' C C' K K' V V':Set ℂ}{Q Q' F J J' T:ℂ→ℂ}{H H':ℂ≃ₜℂ}{h k:ℝ}{e:ℤ}
    (hDo:IsOpen D)(hD'o:IsOpen D')(hCc:IsClosed C)
    (hHC:H '' K=C)(hHC':H' '' K'=C')
    (hKV:K⊆V)(hKV':K'⊆V')
    (hVo:IsOpen V)(hV'o:IsOpen V')
    (hHD:H '' V⊆D)(hHD':H' '' V'⊆D')
    (hH'D:DifferentiableOn ℂ H' V')
    (hQ:DifferentiableOn ℂ Q D)
    (hQH:EqOn (Q ∘ H) id V)(hQH':EqOn (Q' ∘ H') id V')
    (hF:DifferentiableOn ℂ F V)(hFK:MapsTo F K K')
    (hJd:DifferentiableOn ℂ J (roundAnnulus h))(hJb:BijOn J (roundAnnulus h) (D\C))
    (hJ'd:DifferentiableOn ℂ J' (roundAnnulus k))(hJ'b:BijOn J' (roundAnnulus k) (D'\C'))
    (hT:DifferentiableOn ℂ T (verticalStrip h))(hTm:MapsTo T (verticalStrip h) (verticalStrip k))
    (hPer:∀z∈verticalStrip h,T (z+I)=T z+(e:ℂ)*I)
    (hRel:∀z∈verticalStrip h,Q' (J' (annularExp (T z)))=F (Q (J (annularExp z))))
    (hTlow:∀η>0,∃ε>0,∀z∈verticalStrip h,z.re<ε→(T z).re<η)
    (hSrcOnto:∀t>0,∃O∈𝓝ˢ C,O∩(D\C)⊆(J ∘ annularExp) '' verticalStrip (min t h))
    (hTgtLow:∀O∈𝓝ˢ C',∃ε>0,∀z∈verticalStrip k,z.re<ε→J' (annularExp z)∈O):
    ∃ G:ℂ→ℂ,DifferentiableOn ℂ G D∧MapsTo G D D'∧MapsTo G C C'∧
      (∀w∈D,Q' (G w)=F (Q w))∧
      ∀z∈verticalStrip h,G (J (annularExp z))=J' (annularExp (T z)):=by
  obtain ⟨A,hAd,hAm,hAeq⟩:=actual_strip_annular_map hT hTm hPer
  let L:=invFunOn J (roundAnnulus h)
  have hLd:DifferentiableOn ℂ L (D\C):=by
    have h:=DifferentiableOn.invFunOn hJd (round_annulus_open h) hJb.injOn
    rw [hJb.image_eq] at h
    exact h
  have hLm:MapsTo L (D\C) (roundAnnulus h):=hJb.surjOn.mapsTo_invFunOn
  let g:=J' ∘ A ∘ L
  have hgd:DifferentiableOn ℂ g (D\C):=hJ'd.comp (hAd.comp hLd hLm) (hAm.comp hLm)
  have hgm:MapsTo g (D\C) (D'\C'):=hJ'b.mapsTo.comp (hAm.comp hLm)
  have hGmark:∀z∈verticalStrip h,g (J (annularExp z))=J' (annularExp (T z)):=by
    intro z hz
    change J' (A (L (J (annularExp z))))=_
    rw [show L (J (annularExp z))=annularExp z from hJb.injOn.leftInvOn_invFunOn (annularExp_maps hz),
      hAeq _ hz]
  have hGrel:∀w∈D\C,Q' (g w)=F (Q w):=by
    intro w hw
    obtain ⟨u,hu,rfl⟩:=hJb.surjOn hw
    obtain ⟨z,hz,rfl⟩:u∈annularExp '' verticalStrip h:=by rwa [annularExp_image]
    rw [hGmark z hz]
    exact hRel z hz
  have hcap':H' '' V'∈𝓝ˢ C':=(H'.isOpenMap _ hV'o).mem_nhdsSet.mpr
    (by rw [←hHC'];exact image_mono hKV')
  obtain ⟨η,hη,hηcap⟩:=hTgtLow (H' '' V') hcap'
  obtain ⟨ε,hε,hεT⟩:=hTlow η hη
  obtain ⟨O,hO,hOS⟩:=hSrcOnto ε hε
  obtain ⟨O₀,hO₀o,hCO₀,hO₀O⟩:=mem_nhdsSet_iff_exists.mp hO
  let W:=(V∩F ⁻¹' V')∩H ⁻¹' O₀
  have hWo:IsOpen W:=(hF.continuousOn.isOpen_inter_preimage hVo hV'o).inter
    (hO₀o.preimage H.continuous)
  have hKW:K⊆W:=by
    intro x hx
    have hxC:H x∈C:=hHC ▸ mem_image_of_mem H hx
    exact ⟨⟨hKV hx,hKV' (hFK hx)⟩,hCO₀ hxC⟩
  have hWV:W⊆V:=fun x hx=>hx.1.1
  have hFW:MapsTo F W V':=fun x hx=>hx.1.2
  have hTW:MapsTo g ((H '' W)\C) (H' '' V'):=by
    intro w hw
    have hwD:w∈D:=hHD ((image_mono hWV) hw.1)
    have hwO:w∈O:=by
      obtain ⟨x,hx,rfl⟩:=hw.1
      exact hO₀O hx.2
    obtain ⟨z,hz,rfl⟩:=hOS ⟨hwO,hwD,hw.2⟩
    have hzH:z∈verticalStrip h:=⟨hz.1,hz.2.trans_le (min_le_right _ _)⟩
    rw [Function.comp_apply,hGmark z hzH]
    exact hηcap (T z) (hTm hzH) (hεT z hzH (hz.2.trans_le (min_le_left _ _)))
  obtain ⟨G,hG,hGm,hGA,hGC,hGcomm⟩:=actual_holomorphic_filled_lift hDo hD'o hCc hHC hHC' hKV hKV'
    hVo hV'o hHD hHD' hH'D hQ hQH hQH' hF hFK hgd hgm hGrel ⟨W,hWo,hKW,hWV,hFW,hTW⟩
  exact ⟨G,hG,hGm,hGC,hGcomm,fun z hz=>(hGA (hJb.mapsTo (annularExp_maps hz))).trans (hGmark z hz)⟩

end GeneralMultibrot.ActualStripFilledMap
