/- Strong physical contact sewing retaining the canonical exterior
holomorphic germ along the actual common marked rays. -/
module
public import GeneralMultibrot.ActualAKLSAnalyticContourGermDescent

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualAKLSPhysicalAccessContour GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.ActualAKLSContactGapAssignment GeneralMultibrot.ActualAKLSContactQuotientGeometry
open GeneralMultibrot.ActualAKLSContactContourNesting GeneralMultibrot.ActualAKLSBandContactPatch
open GeneralMultibrot.ActualAKLSReverseMultiplierQuotient GeneralMultibrot.ActualAKLSPhysicalDescendedMatches
open GeneralMultibrot.ActualAKLSFiniteEquivariantQuotientSewCollars
open GeneralMultibrot.ActualAKLSLiftedQuotientPhaseSew GeneralMultibrot.ActualAKLSContactQuotientSew
open GeneralMultibrot.ActualAKLSContactAnalyticRayGerm GeneralMultibrot.ActualAKLSAnalyticContourGermDescent
namespace GeneralMultibrot.ActualAKLSContactCanonicalSew
set_option maxHeartbeats 6000000
variable {d:ℕ}{hd:2≤d}{a b x y:ℂ}{n q:ℕ}
  {Ca:ContactCoordinate d hd a x n}{Cb:ContactCoordinate d hd b y n}

theorem actual_finite_contact_quotient_sew_canonical (Da:ContactFan Ca q)(Db:ContactFan Cb q)
    (hn:0<n)(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {βa βb:NoWanderingDomains.BeltramiCoeff}
    (hCa:NoWanderingDomains.IsQCAnalytic Ca.ψ βa)
    (hCb:NoWanderingDomains.IsQCAnalytic Cb.ψ βb)
    (βA βB:ℕ→NoWanderingDomains.BeltramiCoeff)
    (hA:∀j≤q,NoWanderingDomains.IsQCAnalytic (Da.F j) (βA j))
    (hB:∀j≤q,NoWanderingDomains.IsQCAnalytic (Db.F j) (βB j))
    (hLA:(Da.R q).L=(Da.R 0).L)(hLB:(Db.R q).L=(Db.R 0).L)
    (hSA:(Da.R q).shift=(Da.R 0).shift+1)(hSB:(Db.R q).shift=(Db.R 0).shift+1)
    (hLabels:∀j≤q,(Da.R j).angle=(Db.R j).angle)
    (s:Set (Fin q))(I:∀i:Fin q,i∈s→BandInput Da Db i):
    ∃H:ℂ→ℂ,∃bH:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H bH∧H x=y∧
      (∀j≤q,∃T:ℝ,∀t≤T,H (realRayTime d hd a (phaseAngle (Da.R j).angle) n t)=
        realRayTime d hd b (phaseAngle (Db.R j).angle) n t)∧
      (∀j≤q,∃T:ℝ,∀t≤T,H=ᶠ[𝓝 (realRayTime d hd a (phaseAngle (Da.R j).angle) n t)]
        (fun z=>globalChi d hd b (globalPhi d hd a z)))∧
      ∀i (hi:i∈s),∃δ>0,∀z∈((I i hi).K\{x})∩ball x δ,H=ᶠ[𝓝 z](I i hi).H:=by
  classical
  have hP(i:Fin q)(hi:i∈s):Nonempty (BandPatch (I i hi)):=
    actual_physical_band_patch Da Db hn ha hb hCa hCb i (I i hi)
  let P(i:Fin q)(hi:i∈s):BandPatch (I i hi):=Classical.choice (hP i hi)
  obtain ⟨βI,hI⟩:=qc_affine (one_ne_zero: (1:ℂ)≠0) 0
  have hId:NoWanderingDomains.IsQCAnalytic (fun z:ℂ=>z) βI:=by simpa using hI
  let zeroPatch(i:Fin q):QuotientPatch Da Db i:=
    {W:=∅,Q:=id,LL:=id,βQ:=βI,hW:=isCompact_empty,hQ:=hId,hQ0:=rfl,hLLc:=continuous_id,
      hLLE:=fun _=>rfl,hWA:=empty_subset _,hWB:=by simp}
  let D(i:Fin q):QuotientPatch Da Db i:=if h:i∈s then (P i h).toQuotientPatch else zeroPatch i
  have hD(i:Fin q)(hi:i∈s):D i=(P i hi).toQuotientPatch:=by simp [D,hi]
  have haNorm:‖transverse Ca.v‖<1:=(transverse_norm_lt_one Ca.vpos).2
  have hbNorm:‖transverse Cb.v‖<1:=(transverse_norm_lt_one Cb.vpos).2
  have haExp:exp (transverseLog Ca.v)=transverse Ca.v:=rfl
  have hbExp:exp (transverseLog Cb.v)=transverse Cb.v:=rfl
  obtain ⟨G,bG,hG,hG0,hGmul,hGCollar,N,bN,hN,_,hNE,hND,hNT,hNL,hPatch⟩:=
    actual_finite_lifted_quotient_equivariant_sew_collars q Da.qpos haNorm hbNorm haExp hbExp
      (fun j=>Da.F j) (fun j=>Db.F j) βA βB hA hB
      Da.nest Db.nest (fan_last_0 Da) (fan_last_0 Db) (fan_last_scale Da) (fan_last_scale Db)
      (fanLog Da) (fanLog Db) (fun j _=>fanLog_continuous Da j) (fun j _=>fanLog_continuous Db j)
      (fun j _=>fanLog_exp Da j) (fun j _=>fanLog_exp Db j)
      (fanLog_last Da hLA hSA) (fanLog_last Db hLB hSB)
      (fun i=>(D i).W) (fun i=>(D i).hW)
      (fun i=>(D i).Q) (fun i=>(D i).βQ) (fun i=>(D i).hQ) (fun i=>(D i).hQ0)
      (fun i=>(D i).LL) (fun i=>(D i).hLLc) (fun i=>(D i).hLLE)
      (fun i=>(D i).hWA) (fun i=>(D i).hWB)
  obtain ⟨F,bF,hF,hF0,hFE,hFhom⟩:=actual_reverse_multiplier_quotient hG hG0 N.continuous hNE Ca.vpos Cb.vpos hNT
  obtain ⟨bC,hCi⟩:=hCb.inverse_isQCAnalytic
  have hInv:NoWanderingDomains.IsQCAnalytic Cb.ψ.symm bC:=by
    have he:Cb.ψ.symm=(hCb.1.1.homeomorph Cb.ψ).symm:=by
      ext w;apply Cb.ψ.injective;rw [Cb.ψ.apply_symm_apply]
      exact ((hCb.1.1.homeomorph Cb.ψ).apply_symm_apply _).symm
    exact he.symm ▸ hCi
  obtain ⟨βFC,hFC⟩:=qc_comp hF hCa
  obtain ⟨βH,hH⟩:=qc_comp hInv hFC
  let H:=Cb.ψ.symm∘F∘Ca.ψ
  have hxY:H x=y:=by
    change Cb.ψ.symm (F (Ca.ψ x))=y
    rw [Ca.ψ0,hF0,←Cb.ψ0,Cb.ψ.symm_apply_apply]
  have hu:Ca.v≠0:=fun he=>by have h:=Ca.vpos;rw [he,zero_re] at h;exact (lt_irrefl _ h)
  have hv:Cb.v≠0:=fun he=>by have h:=Cb.vpos;rw [he,zero_re] at h;exact (lt_irrefl _ h)
  have hLR(j:ℕ)(hj:j≤q)(t:ℝ)(ht:t≤min (Da.R j).T (Db.R j).T):
      F (Ca.ψ (realRayTime d hd a (phaseAngle (Da.R j).angle) n t))=
      Cb.ψ (realRayTime d hd b (phaseAngle (Db.R j).angle) n t):=by
    have hta:t≤(Da.R j).T:=ht.trans (min_le_left _ _)
    have htb:t≤(Db.R j).T:=ht.trans (min_le_right _ _)
    have hM:=actual_reverse_ray_time_match hu hv hFE hNT (hNL j hj t)
    rw [(Da.R j).LE t hta,(Db.R j).LE t htb] at hM
    exact hM
  have hRay(j:ℕ)(hj:j≤q)(t:ℝ)(ht:t≤min (Da.R j).T (Db.R j).T):
      H (realRayTime d hd a (phaseAngle (Da.R j).angle) n t)=
      realRayTime d hd b (phaseAngle (Db.R j).angle) n t:=by
    change Cb.ψ.symm (F (Ca.ψ (realRayTime d hd a (phaseAngle (Da.R j).angle) n t)))=_
    rw [hLR j hj t ht,Cb.ψ.symm_apply_apply]
  refine ⟨H,βH,hH,hxY,fun j hj=>⟨_,hRay j hj⟩,?_,?_⟩
  · intro j hj
    obtain ⟨U,hU,hUS,hUeq⟩:=hGCollar j hj
    have hGc:∀ζ∈sphere (0:ℂ) 1,AnalyticAt ℂ G ((Da.R j).F ζ):=
      fun ζ hζ=>actual_literal_contour_match_analytic (Da.R j) (Db.R j) hU hUS hUeq hζ
    obtain ⟨Ta,hTa⟩:=eventually_atBot.1 (((Da.R j).real_lands hn).eventually (ball_mem_nhds x Ca.Rpos))
    obtain ⟨Tb,hTb⟩:=eventually_atBot.1 (((Db.R j).real_lands hn).eventually (ball_mem_nhds y Cb.Rpos))
    let T:=min (min Ta Tb) (min (Da.R j).T (Db.R j).T)
    refine ⟨T-1,?_⟩
    intro t ht
    have htT:t<T:=by linarith
    have htAB:t≤min (Da.R j).T (Db.R j).T:=htT.le.trans (min_le_right _ _)
    have hta:t≤Ta:=htT.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have htb:t≤Tb:=htT.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hHol:AnalyticAt ℂ H (realRayTime d hd a (phaseAngle (Da.R j).angle) n t):=
      actual_descended_contour_ray_analytic (Da.R j) (Db.R j) N.continuous hNE hFE (hLR j hj) hGc htAB (hTa _ hta) (hTb _ htb)
    have hT':t<min (Da.R j).T (Db.R j).T:=htT.trans_le (min_le_right _ _)
    apply actual_canonical_exterior_ray_germ hd hn ha hb (norm_phaseAngle _) hT' hHol
    intro s hs
    have hr:=hRay j hj s hs
    rw [←hLabels j hj] at hr
    exact hr
  · intro i hi
    obtain ⟨O,hO,hWO,_,_,hNO⟩:=hPatch i
    rw [hD i hi] at hWO hNO
    exact (P i hi).recover F N hFhom hFE O hO hWO hNO

end GeneralMultibrot.ActualAKLSContactCanonicalSew
