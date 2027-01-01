/- Physical central primitive funnel: recover a genuine polynomial-like
return with a period-independent annular height from the actual marked
peripheral height. Exact physical source and target fibers, the strict
holomorphic pullback gain and finite cover height are proved separately.
No boundary local connectivity or tuning is used. -/
module
public import GeneralMultibrot.ActualPrimitiveCoverCoordinate
public import GeneralMultibrot.ActualPrimitiveFunnelRingHeight
public import GeneralMultibrot.ActualPrimitiveSourceCollar
public import GeneralMultibrot.ActualPrimitiveCycleNeighborhoods
public import GeneralMultibrot.ActualPrimitiveInnerCollarTransport
public import GeneralMultibrot.ActualGRLocalReturnShrink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.PrimitivePeripheralWidth
open GeneralMultibrot.ActualPrimitiveStripGain GeneralMultibrot.ActualPrimitiveCoverCoordinate
open GeneralMultibrot.ActualPrimitiveFixedHeightCollar GeneralMultibrot.ActualPrimitiveFunnelRingHeight
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualPrimitiveInnerCollarTransport
open GeneralMultibrot.ActualPrimitiveSourceCollar
open GeneralMultibrot.ActualPrimitiveReturnScale GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualPrimitiveCycleNeighborhoods
open GeneralMultibrot.PrimitiveExteriorAccess.ExteriorStrip (shifted_fundamental)
namespace GeneralMultibrot.ActualPrimitiveCentralFunnel
set_option maxHeartbeats 5000000

/-- The physical whole level of an integer-periodic annular projection
is exactly its fundamental-circle image. -/
theorem physical_level_mem {Y:Set ℂ}{N:Filter ℂ}{P:ℂ→ℂ}{h y:ℝ}
    (A:AF Y N P h){z:ℂ}(hz:z∈S h)(hy:z.im=y):
    P z∈(fun t:ℝ=>P ((t:ℂ)+(y:ℂ)*I)) '' Icc 0 1:=by
  obtain ⟨n,hn,hn'⟩:=shifted_fundamental 0 z.re
  let t:=z.re-(n:ℝ)
  have ht:t∈Icc (0:ℝ) 1:=by dsimp [t];push_cast at hn hn';constructor<;>linarith
  refine ⟨t,ht,?_⟩
  have he:(t:ℂ)+(y:ℂ)*I=z+(-n:ℤ):=by apply Complex.ext <;> simp [t,hy,sub_eq_add_neg]
  change P ((t:ℂ)+(y:ℂ)*I)=P z
  rw [he,A.per hz]

/-- A true uniformly high marked target end and its actual degree-d
covering source give a genuine recovered return with the SAME trapped
set. The source's strict potential expansion prevents additional
filled points; its closure lies strictly below the target circle. -/
theorem actual_central_funnel_return_apriori
    {d p:ℕ}(hd:2≤d)(hp:0<p){c:ℂ}(O:MarkedReturnData d p c)
    {Y K:Set ℂ}(hK:K=littleFill O.L)
    (hKc:IsCompact K)(hKco:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hY:Y⊆Kᶜ)(hYo:IsOpen Y)(hNo:∀ i : ℕ, 0 < i → i ≤ p → criticalOrbit d c i ∉ Y)
    {φ θ P Q:ℂ→ℂ}{h k s:ℝ}(E:ExteriorPair K φ θ)
    (A:UniversalEnd Y (𝓝ˢ K) θ P h)
    (B:UniversalEnd (((criticalIter d c)^[p])⁻¹' Y) (𝓝ˢ K) θ Q k)
    (hXY:((criticalIter d c)^[p])⁻¹'Y⊆Y)
    (hCov:IsCoveringMap (show MapsTo ((criticalIter d c)^[p]) (((criticalIter d c)^[p])⁻¹' Y) Y from fun _ hz=>hz).restrict)
    (hDer:∀z∈((criticalIter d c)^[p])⁻¹'Y,deriv ((criticalIter d c)^[p]) z≠0)
    (hWidth:h=(d:ℝ)*k)
    (hFib:∀z∈S (h/2),∀w∈S (h/2),P z=P w→∃n:ℤ,w=z+n)
    (hs:0<s)(hsmall:4*s≤h):
    ∃ R:MarkedReturnData d p c,littleFill R.L=K∧
      ∃ C:RingCoordinates R.L.V K,s≤C.h∧
      ∃ C':RingCoordinates R.L.V (closure R.L.U),
        s*((d:ℝ)-1)*Real.exp (-(2*(d:ℝ)/s))/(2*(d:ℝ))≤C'.h:=by
  classical
  let F:ℂ→ℂ:=(criticalIter d c)^[p]
  let X:=F⁻¹' Y
  have hFd:Differentiable ℂ F:=LittleCycleDynamics.iterate_holo d c p
  have hFc:Continuous F:=hFd.continuous
  have hXo:IsOpen X:=hYo.preimage hFc
  have hXK:X⊆Kᶜ:=hXY.trans hY
  have hFK:MapsTo F K K:=by rw [hK];exact fun _ hz=>littleFill_return_invariant O.L hz
  have h0:(0:ℂ)∈K:=hK.symm ▸ O.zero
  obtain ⟨T,R,e,he,Td,Rd,Tm,Rm,hComm,hComm',hRT,hTR,Tp,Tlow⟩:=
    actual_cover_low_peripheral_equiv B.af A hXo hFd.differentiableOn hDer (show MapsTo F X Y from fun _ hz=>hz) hCov
      (actual_physical_cover_end_approach B.af hFc hFK)
  have heD:e=(d:ℤ):=by
    have h:=exact_cover_height B.af.h_pos A.af.h_pos he Td Rd Tm Rm hRT hTR Tp
    rw [hWidth] at h
    have hh:(e:ℝ)=(d:ℝ):=mul_right_cancel₀ B.af.h_pos.ne' h.symm
    exact_mod_cast hh
  have hTIm(z:ℂ)(hz:z∈S k):(T z).im=(d:ℝ)*z.im:=by
    have h:=actual_horizontal_cover_height_scaling B.af.h_pos A.af.h_pos he Td Rd Tm Rm hRT hTR Tp Tlow z hz
    simpa [heD] using h
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hd2:2≤(d:ℝ):=by exact_mod_cast hd
  have hkEq:k=h/(d:ℝ):=by rw [hWidth,mul_comm,mul_div_cancel_right₀ _ hdR.ne']
  have hy:0<s/(d:ℝ):=div_pos hs hdR
  have hsH:s<h/2:=by linarith
  have hsK:s/(d:ℝ)<k/2:=by
    apply (div_lt_iff₀ hdR).2
    rw [show k/2*(d:ℝ)=h/2 by rw [hWidth];ring]
    exact hsH
  have Rlow:=cover_inverse_low B.af.h_pos he Td Tm Rm hRT hTR Tp Tlow
  have Tper:∀z∈S k,∀n:ℤ,T (z+n)=T z+(e*n:ℤ):=by
    intro z hz n;rw [actual_peripheral_lift_int_shift Tp z hz n];push_cast;ring
  have hQFib:∀z∈S (k/2),∀w∈S (k/2),Q z=Q w→∃n:ℤ,w=z+n:=by
    intro z hz w hw heq
    have hz':z∈S k:=S_mono (by linarith [B.af.h_pos]) hz
    have hw':w∈S k:=S_mono (by linarith [B.af.h_pos]) hw
    have hTZ(v:ℂ)(hv:v∈S (k/2))(hv':v∈S k):T v∈S (h/2):=by
      rw [show h/2=(d:ℝ)*(k/2) by rw [hWidth];ring]
      exact ⟨(Tm hv').1,by rw [hTIm v hv'];exact mul_lt_mul_of_pos_left hv.2 hdR⟩
    exact actual_return_cover_half_fibers B.af A.af hXo hFd.differentiableOn hDer Td Rd Tm Rm hRT hTR hComm Tper Tlow Rlow hFib hz' hw' (hTZ z hz hz') (hTZ w hw hw') heq
  obtain ⟨_,_,_,_,V,VJ,hVex,hVfr,_⟩:=actual_complete_fixed_Jordan_collar hKc hKco hKn.nonempty hY E A hs (hsH.trans (half_lt_self A.af.h_pos)) hsH
    (fun z hz w hw hz' hw' he=>hFib z ⟨hz.1,hz'⟩ w ⟨hw.1,hw'⟩ he)
  obtain ⟨_,_,_,_,U,UJ,hUex,hUfr,_⟩:=actual_complete_fixed_Jordan_collar hKc hKco hKn.nonempty hXK E B hy (hsK.trans (half_lt_self B.af.h_pos)) hsK
    (fun z hz w hw hz' hw' he=>hQFib z ⟨hz.1,hz'⟩ w ⟨hw.1,hw'⟩ he)
  obtain ⟨J,Jd,Jm,Jcomm,Jp,b,b',κ,_,_,_,_,_,Jlim,_,_⟩:=actual_ordinary_marked_lift E hXK hY B A
    (J:=id) differentiableOn_id hXY (O:=univ) Filter.univ_mem (fun _ _=>rfl)
  have Jlow:=actual_reflected_inverse_low (h:=h) (k:=k) (e:=1) (by norm_num)
    (by simpa using Jp) (fun x=>⟨κ x,Jlim x⟩)
  let G:ℂ→ℂ:=fun z=>-I*J (I*z)
  have hG:EndMap G (h/(d:ℝ)):=by rw [←hkEq];exact rotate_horizontal_endMap Jd Jm Jp Jlow
  have hGTop:∀z∈verticalStrip (h/(d:ℝ)),(G z).re<h:=by
    intro z hz
    have hhz:I*z∈S k:=by rw [hkEq];simpa [verticalStrip,S] using hz
    simpa [G,Complex.mul_re] using (Jm hhz).2
  let β:ℝ:=(d:ℝ)-((d:ℝ)-1)*Real.exp (-(2*(d:ℝ)/s))/2
  have hβd:β<(d:ℝ):=by dsimp [β];linarith [mul_pos (by linarith:0<(d:ℝ)-1) (Real.exp_pos (-(2*(d:ℝ)/s)))]
  have hβ:0<β:=by
    dsimp [β]
    have hq:=Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity:0≤2*(d:ℝ)/s))
    have he:=mul_le_mul_of_nonneg_left hq (by linarith:0≤(d:ℝ)-1)
    linarith
  have hJgain(z:ℂ)(hz:z∈S k)(hzs:z.im≤s/(d:ℝ)):(J z).im≤β*z.im:=by
    have hR:(-I)*z∈verticalStrip (h/(d:ℝ)):=by rw [←hkEq];simpa [verticalStrip,S] using hz
    have h:= (actual_critical_strip_gain hd hs hsmall hG hGTop (z:=(-I)*z)
      (by simpa using hz.1) (by simpa using hzs)).2
    change (-I*J (I*(-I*z))).re≤β*((-I)*z).re at h
    rw [show I*(-I*z)=z by linear_combination (-z)*I_sq] at h
    simpa [Complex.mul_re] using h
  have hJlt(z:ℂ)(hz:z∈S k)(hzs:z.im≤s/(d:ℝ)):(J z).im<s:=by
    calc _≤β*z.im:=hJgain z hz hzs
      _≤β*(s/(d:ℝ)):=mul_le_mul_of_nonneg_left hzs hβ.le
      _<(d:ℝ)*(s/(d:ℝ)):=mul_lt_mul_of_pos_right hβd hy
      _=s:=by field_simp
  have hSourceV:U⊆V:=by
    intro z hz
    by_cases hzK:z∈K
    · exact VJ.inner hzK
    · obtain ⟨u,hu,rfl⟩:=hUex.symm ▸ (show z∈U\K from ⟨hz,hzK⟩)
      have hu':u∈S k:=S_mono (by linarith [hsK,B.af.h_pos]) hu
      have hJ':J u∈S s:=⟨(Jm hu').1,hJlt u hu' hu.2.le⟩
      have h:=hVex ▸ (mem_image_of_mem P hJ':P (J u)∈P '' S s)
      exact ((Jcomm u hu') ▸ h).1
  have hBound:frontier U⊆V:=by
    intro z hz
    obtain ⟨t,ht,rfl⟩:=hUfr ▸ hz
    let u:ℂ:=(t:ℂ)+(s/(d:ℝ):ℝ)*I
    have hu:u∈S k:=by simp [u,S,hy,hsK.trans (half_lt_self B.af.h_pos)]
    have hJ':J u∈S s:=⟨(Jm hu).1,hJlt u hu (by simp [u])⟩
    have h:=hVex ▸ (mem_image_of_mem P hJ':P (J u)∈P '' S s)
    exact ((Jcomm u hu) ▸ h).1
  have hClosure:closure U⊆V:=by
    intro z hz
    by_cases hu:z∈U
    · exact hSourceV hu
    · exact hBound (UJ.jordan.isOpen.frontier_eq.symm ▸ ⟨hz,hu⟩)
  have hFmap:MapsTo F U V:=by
    intro z hz
    by_cases hzK:z∈K
    · exact VJ.inner (hFK hzK)
    · obtain ⟨u,hu,rfl⟩:=hUex.symm ▸ (show z∈U\K from ⟨hz,hzK⟩)
      have hu':u∈S k:=S_mono (by linarith [hsK,B.af.h_pos]) hu
      have hTu:T u∈S s:=⟨(Tm hu').1,by rw [hTIm u hu'];simpa [mul_comm] using (lt_div_iff₀ hdR).1 hu.2⟩
      have h:=hVex ▸ (mem_image_of_mem P hTu:P (T u)∈P '' S s)
      exact ((hComm u hu') ▸ h).1
  have hFr:∀z∈frontier U,F z∉V:=by
    intro z hz
    obtain ⟨t,ht,rfl⟩:=hUfr ▸ hz
    let u:ℂ:=(t:ℂ)+(s/(d:ℝ):ℝ)*I
    have hu:u∈S k:=by simp [u,S,hy,hsK.trans (half_lt_self B.af.h_pos)]
    have hT:(T u).im=s:=by rw [hTIm _ hu];simp only [u,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,I_re,I_im,mul_one,mul_zero,add_zero,zero_add];field_simp
    have hF:F (Q u)∈frontier V:=by rw [←hComm u hu,hVfr];exact physical_level_mem A.af (Tm hu) hT
    rw [VJ.jordan.isOpen.frontier_eq] at hF
    exact hF.2
  have hZeroU:(0:ℂ)∈U:=UJ.inner h0
  have hSkip:∀ z ∈ U, ∀ i : ℕ, 0 < i → i < p → (criticalIter d c)^[i] z ≠ 0:=by
    intro z hz i hi hip hzero
    by_cases hzK:z∈K
    · exact O.skip z (littleFill_subset_U O.L (hK ▸ hzK)) i hi hip hzero
    · obtain ⟨u,hu,rfl⟩:=hUex.symm ▸ (show z∈U\K from ⟨hz,hzK⟩)
      have hu':u∈S k:=S_mono (by linarith [hsK,B.af.h_pos]) hu
      have hzX:Q u∈X:=B.af.maps hu'
      have hEq:F (Q u)=criticalOrbit d c (p-i):=by
        change (criticalIter d c)^[p] (Q u)=(criticalIter d c)^[p-i] 0
        rw [←hzero,←iterate_add_apply,Nat.sub_add_cancel hip.le]
      have hzFY:F (Q u)∈Y:=hzX
      exact hNo _ (by omega) (by omega) (hEq ▸ hzFY)
  let L:LittleReturn d c p:=⟨U,V,UJ.jordan.isOpen,VJ.jordan.isOpen,UJ.jordan.isBounded.isCompact_closure,
    hClosure,hFmap,hFr,fun z hz hne=>by
      by_cases hzK:z∈K
      · exact O.L.noncritical z (littleFill_subset_U O.L (hK ▸ hzK)) hne
      · obtain ⟨u,hu,rfl⟩:=hUex.symm ▸ (show z∈U\K from ⟨hz,hzK⟩)
        exact hDer _ (B.af.maps (S_mono (by linarith [hsK,B.af.h_pos]) hu))⟩
  have hLU:littleFill L⊆K:=by
    intro z hz
    by_contra hzn
    have hNot:∀j:ℕ,F^[j] z∉K:=by
      intro j;induction j with
      |zero=>exact hzn
      |succ j ih=>
        rw [iterate_succ_apply']
        have hj:F^[j] z∈U\K:=⟨hz j,ih⟩
        obtain ⟨u,hu,he⟩:=hUex.symm ▸ hj
        have hU':u∈S k:=S_mono (by linarith [hsK,B.af.h_pos]) hu
        have hX:Q u∈X:=B.af.maps hU'
        rw [←he]
        exact hY hX
    choose w hw hwz using fun j:ℕ=>show F^[j] z∈Q '' S (s/(d:ℝ)) from hUex.symm ▸ ⟨hz j,hNot j⟩
    have hwk(j:ℕ):w j∈S k:=S_mono (by linarith [hsK,B.af.h_pos]) (hw j)
    have hGrow(j:ℕ):(d:ℝ)/β*(w j).im≤(w (j+1)).im:=by
      have hh:(d:ℝ)*(w j).im<s:=by
        rw [mul_comm]
        exact (lt_div_iff₀ hdR).1 (hw j).2
      have hT:T (w j)∈S (h/2):=⟨(Tm (hwk j)).1,by rw [hTIm _ (hwk j)];exact hh.trans hsH⟩
      have hJ:J (w (j+1))∈S (h/2):=⟨(Jm (hwk _)).1,(hJlt _ (hwk _) (hw _).2.le).trans hsH⟩
      have he:P (T (w j))=P (J (w (j+1))):=by rw [hComm _ (hwk j),Jcomm _ (hwk _),id_eq,hwz j,hwz (j+1),iterate_succ_apply']
      obtain ⟨n,hn⟩:=hFib _ hT _ hJ he
      have him:=congrArg Complex.im hn
      simp only [Complex.add_im,Complex.intCast_im,add_zero] at him
      rw [hTIm _ (hwk j)] at him
      have hh:=hJgain (w (j+1)) (hwk (j+1)) (hw (j+1)).2.le
      rw [him] at hh
      rw [div_mul_eq_mul_div,div_le_iff₀ hβ]
      nlinarith
    let a:ℝ:=(d:ℝ)/β
    have ha:1<a:=(one_lt_div hβ).2 hβd
    have hPow:∀j:ℕ,a^j*(w 0).im≤(w j).im:=by
      intro j;induction j with
      |zero=>simp
      |succ j ih=>rw [pow_succ',mul_assoc];exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans (hGrow j)
    obtain ⟨j,hj⟩:=pow_unbounded_of_one_lt (s/(d:ℝ)/(w 0).im) ha
    have he: s/(d:ℝ)<a^j*(w 0).im:=(div_lt_iff₀ (hw 0).1).1 hj
    exact (not_lt_of_ge ((hPow j).trans (hw j).2.le)) he
  have hUL:K⊆littleFill L:=fun z hz j=>UJ.inner (hFK.iterate j hz)
  have hEq:littleFill L=K:=hLU.antisymm hUL
  have hComp:U=connectedComponentIn (F⁻¹' V) 0:=by
    apply subset_antisymm (UJ.jordan.isSimplyConnected.isPathConnected.isConnected.isPreconnected.subset_connectedComponentIn hZeroU hFmap)
    have h0V:F 0∈V:=hFmap hZeroU
    apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset UJ.jordan.isOpen ⟨0,mem_connectedComponentIn h0V,hZeroU⟩
    intro w hw
    by_contra hne
    exact hFr w (UJ.jordan.isOpen.frontier_eq.symm ▸ ⟨hw.1,hne⟩) (show F w∈V from connectedComponentIn_subset (F⁻¹'V) 0 hw.2)
  have hVf:IsPreconnected Vᶜ:=bounded_simplyConnected_full VJ.jordan.isOpen VJ.jordan.isSimplyConnected VJ.jordan.isBounded
  let R':MarkedReturnData d p c:=⟨L,hComp,VJ.jordan.isSimplyConnected.isPathConnected.isConnected.isPreconnected,VJ.jordan.isBounded,hVf,hSkip,hEq.symm ▸ h0⟩
  obtain ⟨C,hC⟩:=actual_funnel_ring_height hKc hKco hKf hKn hY E A hs (by linarith) VJ.jordan VJ.inner hVex
    (fun z hz w hw he=>hFib z ⟨hz.1,hz.2.trans hsH⟩ w ⟨hw.1,hw.2.trans hsH⟩ he)
  have hAs:β*(s/(d:ℝ))<s:=by
    calc _<(d:ℝ)*(s/(d:ℝ)):=mul_lt_mul_of_pos_right hβd hy
      _=s:=by field_simp
  have hGainAll:∀z∈S k,z.im≤s/(d:ℝ)→(J z).im≤β*(s/(d:ℝ)):=fun z hz hzs=>
    (hJgain z hz hzs).trans (mul_le_mul_of_nonneg_left hzs hβ.le)
  obtain ⟨C',hC'⟩:=actual_source_closure_ring_from_low_gain hKn hY E A UJ.jordan VJ.jordan
    hClosure UJ.inner hUex hUfr hVex hFib Jm Jcomm hy (hsK.trans (half_lt_self B.af.h_pos))
    (mul_nonneg hβ.le hy.le) hAs hsH hGainAll
  have hGap:s-β*(s/(d:ℝ))=s*((d:ℝ)-1)*Real.exp (-(2*(d:ℝ)/s))/(2*(d:ℝ)):=by
    dsimp [β]
    field_simp <;> ring
  rw [hGap] at hC'
  exact ⟨R',hEq,C,hC,C',hC'⟩

/-- Existing target-to-fill collar statement, now derived from the
stronger actual source-to-target polynomial-like modulus. -/
theorem actual_central_funnel_return
    {d p:ℕ}(hd:2≤d)(hp:0<p){c:ℂ}(O:MarkedReturnData d p c)
    {Y K:Set ℂ}(hK:K=littleFill O.L)
    (hKc:IsCompact K)(hKco:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hY:Y⊆Kᶜ)(hYo:IsOpen Y)(hNo:∀ i : ℕ, 0 < i → i ≤ p → criticalOrbit d c i ∉ Y)
    {φ θ P Q:ℂ→ℂ}{h k s:ℝ}(E:ExteriorPair K φ θ)
    (A:UniversalEnd Y (𝓝ˢ K) θ P h)
    (B:UniversalEnd (((criticalIter d c)^[p])⁻¹' Y) (𝓝ˢ K) θ Q k)
    (hXY:((criticalIter d c)^[p])⁻¹'Y⊆Y)
    (hCov:IsCoveringMap (show MapsTo ((criticalIter d c)^[p]) (((criticalIter d c)^[p])⁻¹' Y) Y from fun _ hz=>hz).restrict)
    (hDer:∀z∈((criticalIter d c)^[p])⁻¹'Y,deriv ((criticalIter d c)^[p]) z≠0)
    (hWidth:h=(d:ℝ)*k)
    (hFib:∀z∈S (h/2),∀w∈S (h/2),P z=P w→∃n:ℤ,w=z+n)
    (hs:0<s)(hsmall:4*s≤h):
    ∃ R:MarkedReturnData d p c,littleFill R.L=K∧∃ C:RingCoordinates R.L.V K,s≤C.h:=by
  obtain ⟨R,hR,C,hC,_,_⟩:=actual_central_funnel_return_apriori hd hp O hK hKc hKco hKf hKn hY hYo hNo E A B hXY hCov hDer hWidth hFib hs hsmall
  exact ⟨R,hR,C,hC⟩

end GeneralMultibrot.ActualPrimitiveCentralFunnel
