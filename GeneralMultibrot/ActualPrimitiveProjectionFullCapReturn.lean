/- The ALREADY chosen fixed-label projector has a holomorphic model
return throughout its entire declared Green cap h, not just its
Banach observation W. Interior part uses actual retained inner room;
outer strip uses the exact physical interpolation, high exterior
map, and true input return. This recovers the full-cap property even
though old Projection omitted the principal Tower field. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
namespace GeneralMultibrot.ActualPrimitiveProjectionFullCapReturn
set_option autoImplicit false
set_option maxHeartbeats 290000

theorem actual_projection_full_cap_return
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d){H:ℂ≃ₜℂ}
    {X:Set ℂ}(hX:IsOpen X){q₀:Tan d X}
    (hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    {ξ a' a h b c e:ℝ}(ha':0<a')(haa:a'<a)(hah:a<h)
    (hhb:h<b)(hbc:b<c)(hcξ:c<ξ)(had:a<c/(d:ℝ))
    (hce:c/(d:ℝ)<e)(heh:e<h)(hCap:cap d y H ξ⊆X)
    {χ:ℂ→ℝ}(hPlateau:∀z,matedGreen d y H z∈Icc a b→χ z=1)
    (hHigh:∀z,c≤matedGreen d y H z→χ z=0)
    (P:Projection d y H X q₀ a' a h b c e χ)
    {q:Tan d X}(hq:q∈ball q₀ P.ε):
    DifferentiableOn ℂ (conjugateIter d y (P.J q)) ((P.J q) '' {z|greenPotential d y z<h}):=by
  let t:=greenPotential d y
  let J:=P.J q
  let L:=P.L q
  let G:=conjugateIter d y J
  let s:=c/(d:ℝ)
  let V:=J '' {z:ℂ|s<t z}
  let O:=J '' {z:ℂ|t z∈Ioo s h}
  have ht:Continuous t:=by
    have pair:=(show Continuous (fun _ : ℂ => y) from continuous_const).prodMk (show Continuous (@id ℂ) from continuous_id)
    have hg:=(continuous_greenPotential d hd).comp pair
    exact hg
  have hVo:IsOpen V:=J.isOpenMap _ (isOpen_lt continuous_const ht)
  have hO:IsOpen O:=J.isOpenMap _ (isOpen_Ioo.preimage ht)
  have hOV:O⊆V:=image_mono fun z hz=>hz.1
  have hLinv:DifferentiableOn ℂ L.symm (L '' V):=by
    have he:=DifferentiableOn.invFunOn (P.Lhol q hq) hVo L.injective.injOn
    refine he.congr ?_
    rintro _ ⟨z,hz,rfl⟩
    rw[L.symm_apply_apply,L.injective.injOn.leftInvOn_invFunOn hz]
  have hPoint:∀z,t z∈Ioo s h→
      L (J z)∈X∧fn q (L (J z))=L (J (criticalIter d y z))∧
      J (criticalIter d y z)∈V:=by
    intro z hz
    have hτ:matedGreen d y H (H z)=t z:=by simp[matedGreen,t]
    have hS:matedGreen d y H (H z)∈Icc a' c:=by
      rw[hτ]
      exact ⟨(haa.trans (had.trans hz.1)).le,(hz.2.trans (hhb.trans hbc)).le⟩
    have hPlat:matedGreen d y H (H z)∈Icc a b:=by
      rw[hτ];exact ⟨(had.trans hz.1).le,(hz.2.trans hhb).le⟩
    have hM:=P.matching q hq (H z) hS
    have hEq:L (J z)=P.M (q,H z):=by
      rw[P.Leq q hq,P.Φeq q hq,hPlateau _ hPlat,one_smul]
      ring
    have hXz:L (J z)∈X:=by
      rw[hEq]
      apply P.disk _ hS
      exact mem_closedBall.2 ((mem_ball.1 hM.1).trans_le (by linarith[P.rpos])).le
    have hHz:H z∈X:=hCap (by change matedGreen d y H (H z)<ξ;rw[show matedGreen d y H (H z)=t z from hτ];exact hz.2.trans (hhb.trans (hbc.trans hcξ)))
    have hStep:t (criticalIter d y z)=(d:ℝ)*t z:=greenPotential_step d hd y z
    have hdR:0<(d:ℝ):=by positivity
    have hcStep:c<t (criticalIter d y z):=by
      rw[hStep,mul_comm]
      exact (div_lt_iff₀ hdR).1 hz.1
    have hτStep:matedGreen d y H (H (criticalIter d y z))=t (criticalIter d y z):=by simp[matedGreen,t]
    have hEnd:L (J (criticalIter d y z))=H (criticalIter d y z):=by
      rw[P.Leq q hq,P.Φeq q hq,hHigh _ (by rw[hτStep];exact hcStep.le),zero_smul,add_zero]
    have hc0:0<c:=ha'.trans (haa.trans (hah.trans (hhb.trans hbc)))
    have hsC:s≤c:=by
      apply (div_le_iff₀ hdR).2
      exact le_mul_of_one_le_right hc0.le (by exact_mod_cast (show 1≤d by omega))
    refine ⟨hXz,?_,mem_image_of_mem J (hsC.trans_lt hcStep)⟩
    rw[hEq,hM.2.1,hBase hHz,hEnd]
    simp[conjugateIter]
  have hMap:MapsTo L O X:=by
    rintro _ ⟨z,hz,rfl⟩
    exact (hPoint z hz).1
  have hOut:MapsTo (fn q∘ L) O (L '' V):=by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨J (criticalIter d y z),(hPoint z hz).2.2,(hPoint z hz).2.1.symm⟩
  have hOuterHol:DifferentiableOn ℂ G O:=by
    have he:=hLinv.comp (((fn_diff q).1).comp ((P.Lhol q hq).mono hOV) hMap) hOut
    apply he.congr
    rintro _ ⟨z,hz,rfl⟩
    change J (criticalIter d y (J.symm (J z)))=L.symm (fn q (L (J z)))
    rw[J.symm_apply_apply,(hPoint z hz).2.1,L.symm_apply_apply]
  intro w hw
  obtain ⟨z,hz,rfl⟩:=hw
  let i:ℝ:=(c/(d:ℝ)+e)/2
  by_cases hi:t z ≤ i
  · have hIn:J z∈cap d y H e:=P.inner q hq ⟨z,hi,rfl⟩
    have he:EqOn G (fn (P.proj q)) (cap d y H e):=
      fun z hz=>(P.ret q hq z (subset_closure hz)).symm
    have hInHol:DifferentiableOn ℂ G (cap d y H e):=((fn_diff (P.proj q)).1).congr he
    have ho:IsOpen (cap d y H e):=isOpen_lt (matedGreen_continuous hd y H) continuous_const
    exact (hInHol.differentiableAt (ho.mem_nhds hIn)).differentiableWithinAt
  · have hsi:s < i:=by dsimp[s,i];linarith
    have hOut':J z∈O:=mem_image_of_mem J ⟨hsi.trans (lt_of_not_ge hi),hz⟩
    exact (hOuterHol.differentiableAt (hO.mem_nhds hOut')).differentiableWithinAt
end GeneralMultibrot.ActualPrimitiveProjectionFullCapReturn
