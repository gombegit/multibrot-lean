/- Exact normalized OWN filled-bush ring. The original physical
funnel parametrization is retained literally in its normalized disk
by constructing the complete annular cover of the sewn disk. -/
module
public import GeneralMultibrot.ActualFilledNormalizedRingLinkLow
public import GeneralMultibrot.ActualDLFilledExteriorLift
public import GeneralMultibrot.ActualNormalizedFilledEnd
public import GeneralMultibrot.UnboundedPunctureCharts
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualLowEndPositiveDeck
namespace GeneralMultibrot.ActualB10BoundedPathClass
set_option maxHeartbeats 4000000

theorem actual_normalized_physical_own_ring {Y K:Set ℂ}(A:FilledEnd Y K)
    (hKc:IsPreconnected K)(hKn:K.Nontrivial){b:ℂ}(hb:b∈A.C)
    (D:DiskCoordinates A.D b):
    ∃ R:RingCoordinates (ball (0:ℂ) 1) (D.ψ '' A.C),
      R.h=A.h∧
      (∀z∈S R.h,R.P z=D.ψ (A.J (annularExp (-I*z))))∧
      (∀z∈S R.h,A.Q (D.φ (R.P z))=A.P z)∧
      (A.Q∘D.φ) '' (D.ψ '' A.C)=K∧
      IsCompact (D.ψ '' A.C)∧IsPreconnected (D.ψ '' A.C)∧
      (D.ψ '' A.C).Nontrivial∧D.ψ '' A.C⊆ball (0:ℂ) 1∧(0:ℂ)∈D.ψ '' A.C:=by
  obtain ⟨R₀,hR₀,hCc,hCco,hCn,hCD,h0⟩:=actual_normalized_filled_end A hKc hKn hb D
  let U:=ball (0:ℂ) 1
  let C:=D.ψ '' A.C
  let J:=D.ψ∘A.J
  let P:=fun z:ℂ=>J (annularExp (-I*z))
  have hh:=A.U.af.h_pos
  have hψRing:BijOn D.ψ (A.D\A.C) (U\C):=by
    refine ⟨?_,D.ψb.injOn.mono sdiff_subset,?_⟩
    · intro z hz
      exact ⟨D.ψb.mapsTo hz.1,fun h=>by
        obtain ⟨w,hw,he⟩:=h
        have hzw:=D.ψb.injOn hz.1 (A.CD hw) he.symm
        exact hz.2 (hzw.symm ▸ hw)⟩
    · intro z hz
      obtain ⟨w,hw,hwe⟩:=D.ψb.surjOn hz.1
      exact ⟨w,⟨hw,fun h=>hz.2 ⟨w,h,hwe⟩⟩,hwe⟩
  have hJd:DifferentiableOn ℂ J (roundAnnulus A.h):=D.ψd.comp A.Jdiff (A.Jbij.mapsTo.mono_right sdiff_subset)
  have hJb:BijOn J (roundAnnulus A.h) (U\C):=hψRing.comp A.Jbij
  have hJne:∀w∈roundAnnulus A.h,deriv J w≠0:=fun w hw=>
    ProperExterior.deriv_ne_zero_of_injOn (roundAnnulus_open A.h) hJd hJb.injOn hw
  obtain ⟨V,hVf⟩:=strip_cover_of_conformal_annulus hh hJd hJne hJb
  let rot:S A.h→verticalStrip A.h:=fun z=>⟨-I*(z:ℂ),rotate_to_vertical z.2⟩
  let r:S A.h≃ₜverticalStrip A.h:=
    ⟨⟨rot,fun z=>⟨I*(z:ℂ),rotate_to_horizontal z.2⟩,
      fun z=>Subtype.ext (by change I*(-I*(z:ℂ))=z;linear_combination (-z:ℂ)*I_sq),
      fun z=>Subtype.ext (by change -I*(I*(z:ℂ))=z;linear_combination (-z:ℂ)*I_sq)⟩,
      ((continuous_const.mul continuous_subtype_val).subtype_mk _),
      ((continuous_const.mul continuous_subtype_val).subtype_mk _)⟩
  have hPd:DifferentiableOn ℂ P (S A.h):=V.holo.comp (by fun_prop) rotate_to_vertical
  have hPm:MapsTo P (S A.h) (U\C):=V.maps.comp rotate_to_vertical
  have hCov:IsCoveringMap hPm.restrict:=V.cover.comp_homeomorph r
  have hCV:Cov P (S A.h) (U\C):=⟨isOpen_S _,hPd,IsCoveringMapOn.of_isCoveringMap_subtype
    (isOpen_ball.sdiff hCc.isClosed) (fun z=>hPm z.2) hCov⟩
  have hPper:∀z∈S A.h,P (z+1)=P z:=by
    intro z hz
    dsimp[P]
    rw[show -I*(z+1)= -I*z-I by ring]
    have H:=V.period (-I*z-I) (by have H:=rotate_to_vertical hz;simpa [verticalStrip,sub_re,I_re] using H)
    rw[sub_add_cancel] at H
    exact H.symm
  have hPs:∀w∈U\C,∃z∈S A.h,P z=w:=by
    intro w hw
    obtain ⟨u,hu,hur⟩:=hJb.surjOn hw
    have hu':u∈annularExp '' verticalStrip A.h:=annularExp_image A.h ▸ hu
    obtain ⟨z,hz,hze⟩:=hu'
    refine ⟨I*z,rotate_to_horizontal hz,?_⟩
    dsimp[P]
    rw[show -I*(I*z)=z by linear_combination (-z)*I_sq,hze,hur]
  have hPf:∀z∈S A.h,∀w∈S A.h,P z=P w→∃n:ℤ,w=z+n:=by
    intro z hz w hw he
    obtain ⟨n,hn⟩:=hVf _ (rotate_to_vertical hz) _ (rotate_to_vertical hw) he
    refine ⟨-n,?_⟩
    push_cast
    linear_combination I*hn+(w-z+(n:ℂ))*I_sq
  have hPLow:∀O∈𝓝ˢ C,∃δ>0,∀z∈S A.h,z.im<δ→P z∈O:=by
    intro O hO
    obtain ⟨W,hW,hCW,hWO⟩:=mem_nhdsSet_iff_exists.1 hO
    let V':=A.D∩D.ψ⁻¹'W
    have hVo:IsOpen V':=D.ψd.continuousOn.isOpen_inter_preimage A.Dopen hW
    have hAV:A.C⊆V':=fun w hw=>⟨A.CD hw,hCW (mem_image_of_mem _ hw)⟩
    obtain ⟨δ,hδ,hAδ⟩:=A.low V' (hVo.mem_nhdsSet.2 hAV)
    refine ⟨δ,hδ,fun z hz hzi=>hWO ?_⟩
    exact (hAδ (-I*z) (rotate_to_vertical hz) (by simpa[mul_re] using hzi)).2
  have hPonto:∀t>0,∃O∈𝓝ˢ C,O∩(U\C)⊆P '' S (min t A.h):=by
    intro t ht
    obtain ⟨O,hO,hOsub⟩:=A.onto t ht
    obtain ⟨W,hW,hAW,hWO⟩:=mem_nhdsSet_iff_exists.1 hO
    let O':=U∩D.φ⁻¹'W
    have hO'o:IsOpen O':=D.φd.continuousOn.isOpen_inter_preimage isOpen_ball hW
    have hCO:C⊆O':=by
      rintro _ ⟨w,hw,rfl⟩
      exact ⟨D.ψb.mapsTo (A.CD hw),by change D.φ (D.ψ w)∈W;rw[D.left _ (A.CD hw)];exact hAW hw⟩
    refine ⟨O',hO'o.mem_nhdsSet.2 hCO,?_⟩
    intro z hz
    have hDφ:D.φ z∈A.D:=D.φb.mapsTo hz.2.1
    have hNC:D.φ z∉A.C:=fun H=>hz.2.2 ⟨D.φ z,H,D.right _ hz.2.1⟩
    obtain ⟨v,hv,he⟩:=hOsub ⟨hWO hz.1.2,⟨hDφ,hNC⟩⟩
    refine ⟨I*v,rotate_to_horizontal hv,?_⟩
    dsimp[P,J]
    rw[show -I*(I*v)=v by linear_combination (-v)*I_sq]
    change D.ψ (A.J (annularExp v))=z
    rw[show A.J (annularExp v)=D.φ z from he,D.right _ hz.2.1]
  have hAF:AF (U\C) (𝓝ˢ C) P A.h:=⟨hh,hPd,hPm,fun z hz=>hCV.deriv_ne hz (hPm hz),
    hPper,hPs,fun T hTo hTc f hfd hfm y hy a ha he=>hCV.lift hTo hTc hfd hfm hy ha he,
    hPLow,⟨1,one_pos,fun z hz w hw _ _ he=>hPf z hz w hw he⟩⟩
  obtain ⟨ξ,e,ξd,ξm,ξe,ξp,ξlow⟩:=actual_periodic_low_strip_lift hh R₀.chart.af R₀.chart.onto hPd hPm hPper hPLow
  have he:0<e:=actual_horizontal_lower_positive_deck hh ξd ξm ξp ξlow
  have hBound:=actual_horizontal_strip_degree_bound hh he ξd ξm ξp
  rw[hR₀] at hBound
  have he1:e=1:=by
    have hE:(e:ℝ)≤1:=by
      by_contra! H
      nlinarith [mul_pos (sub_pos.2 H) hh]
    have hE':e≤1:=by exact_mod_cast hE
    omega
  obtain ⟨l,ld,le,lp⟩:=R₀.chart.log_mark
  have hMark:∃L:ℂ→ℂ,DifferentiableOn ℂ L (S A.h)∧
      (∀z∈S A.h,exp (L z)=R₀.theta (P z))∧
      ∀ z∈S A.h,L (z+1)=L z-2*π*I:=by
    refine ⟨l∘ξ,ld.comp ξd ξm,fun z hz=>?_,fun z hz=>?_⟩
    · change exp (l (ξ z))=R₀.theta (P z)
      rw[le _ (ξm hz),ξe _ hz]
    · change l (ξ (z+1))=l (ξ z)-2*π*I
      rw[ξp _ hz,he1,Int.cast_one,lp _ (ξm hz)]
  let R:RingCoordinates U C:=⟨R₀.phi,R₀.theta,P,A.h,R₀.exteriorPair,⟨hAF,hPonto,hMark⟩,hPf⟩
  refine ⟨R,rfl,fun _ _=>rfl,?_,?_,hCc,hCco,hCn,hCD,h0⟩
  · intro z hz
    have hJ:=A.Jbij.mapsTo (annularExp_maps (rotate_to_vertical hz))
    change A.Q (D.φ (D.ψ (A.J (annularExp (-I*z)))))=A.P z
    rw[D.left _ hJ.1,A.Jproj _ (rotate_to_vertical hz)]
    congr 1
    linear_combination (-z)*I_sq
  · rw[image_comp]
    have hIdentity: D.φ '' (D.ψ '' A.C)=A.C:=by
      rw[image_image]
      exact image_congr (fun w hw=>D.left _ (A.CD hw)) |>.trans (image_id _)
    rw[hIdentity,A.Qcap.image_eq]

end GeneralMultibrot.ActualB10BoundedPathClass
