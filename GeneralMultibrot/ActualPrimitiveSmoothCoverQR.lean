/- The actual universal-strip lift and its inverse of a smooth
finite physical cover have the same real quasiconformal factor.
All derivative maps are the actual local covering branches. -/
module
public import GeneralMultibrot.ActualPrimitiveSmoothPseudoDerivatives
public import GeneralMultibrot.ActualPrimitiveTopologicalStripCover
public import GeneralMultibrot.ActualPrimitiveSignedStripHeight
public import GeneralMultibrot.ActualPrimitiveSignedDeckFibers
public import GeneralMultibrot.ActualPrimitiveConfinedDegrees
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.ActualPrimitiveSmoothLocalLift
open GeneralMultibrot.ActualPrimitiveSmoothPseudoDerivatives
open GeneralMultibrot.ActualPrimitiveTopologicalStripCover GeneralMultibrot.ActualPrimitiveSignedStripHeight
open GeneralMultibrot.ActualPrimitiveSignedDeckFibers GeneralMultibrot.ActualPrimitiveConfinedDegrees
open GeneralMultibrot.ActualPrimitiveConfinedNeighborhood
namespace GeneralMultibrot.ActualPrimitiveSmoothCoverQR
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option autoImplicit false

theorem actual_physical_smooth_cover_strips_QR {Y Y':Set ℂ}{N N':Filter ℂ}
    {P Q F θ ξ:ℂ→ℂ}{h k κ:ℝ}(hκ:0<κ)
    (A:UniversalEnd Y N θ P h)(B:UniversalEnd Y' N' ξ Q k)
    (hY:IsOpen Y)(hY':IsOpen Y')(Fc:ContDiffOn ℝ 1 F Y)(Fm:MapsTo F Y Y')
    (hF:∀y∈Y,∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt F (E:ℂ→L[ℝ]ℂ) y∧QR κ (E:ℂ→L[ℝ]ℂ))
    (hCov:IsCoveringMap Fm.restrict)
    (hEnd:∀O∈N',∃δ>0,∀z∈S h,z.im<δ→F (P z)∈O):
    ∃e:ℤ,∃T R:ℂ→ℂ,e≠0∧ContDiffOn ℝ 1 T (S h)∧ContDiffOn ℝ 1 R (S k)∧
      (∀z∈S h,QR κ (fderiv ℝ T z))∧(∀z∈S k,QR κ (fderiv ℝ R z))∧
      MapsTo T (S h) (S k)∧MapsTo R (S k) (S h)∧
      (∀z∈S h,Q (T z)=F (P z))∧(∀z∈S k,F (P (R z))=Q z)∧
      (∀z∈S h,R (T z)=z)∧(∀z∈S k,T (R z)=z)∧
      (∀z∈S h,T (z+1)=T z+e)∧
      (∀η>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<η)∧
      ∀η>0,∃δ>0,∀z∈S k,z.im<δ→(R z).im<η:=by
  obtain ⟨e,T,R,he,Tc,Rc,Tm,Rm,Te,Re,hRT,hTR,Tp,Tlow,Rlow⟩:=
    actual_topological_cover_strips A B hY hY' Fc.continuousOn Fm hCov hEnd
  let G:=F∘P
  have hPa:AnalyticOnNhd ℝ P (S h):=(A.af.diff.analyticOnNhd (isOpen_S h)).restrictScalars
  have hQa:AnalyticOnNhd ℝ Q (S k):=(B.af.diff.analyticOnNhd (isOpen_S k)).restrictScalars
  have hPc:ContDiffOn ℝ 1 P (S h):=hPa.contDiffOn_of_completeSpace
  have hQc:ContDiffOn ℝ 1 Q (S k):=hQa.contDiffOn_of_completeSpace
  have hD:ContDiffOn ℝ 1 G (S h):=Fc.comp hPc A.af.maps
  have hQ:∀z∈S k,∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt Q (E:ℂ→L[ℝ]ℂ) z∧QR 1 (E:ℂ→L[ℝ]ℂ):=
    fun z hz=>actual_holomorphic_real_QR_equiv (B.af.diff.differentiableAt ((isOpen_S k).mem_nhds hz)) (B.af.deriv_ne z hz)
  have hG:∀z∈S h,∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt G (E:ℂ→L[ℝ]ℂ) z∧QR κ (E:ℂ→L[ℝ]ℂ):=by
    intro z hz
    obtain ⟨E,hE,hEQR⟩:=actual_holomorphic_real_QR_equiv (A.af.diff.differentiableAt ((isOpen_S h).mem_nhds hz)) (A.af.deriv_ne z hz)
    obtain ⟨J,hJ,hJQR⟩:=hF (P z) (A.af.maps hz)
    refine ⟨E.trans J,hJ.comp z hE,?_⟩
    change QR κ ((J:ℂ→L[ℝ]ℂ).comp (E:ℂ→L[ℝ]ℂ))
    simpa using hJQR.comp hEQR
  have hGQR:∀z∈S h,QR κ (fderiv ℝ G z):=by
    intro z hz;obtain ⟨E,hE,hQ⟩:=hG z hz;rw[hE.fderiv];exact hQ
  have hQQR:∀z∈S k,QR 1 (fderiv ℝ Q z):=by
    intro z hz;obtain ⟨E,hE,hQ⟩:=hQ z hz;rw[hE.fderiv];exact hQ
  obtain ⟨hT,hTQR⟩:=actual_smooth_lift_QR (zero_lt_one:0<(1:ℝ)) (isOpen_S h) (isOpen_S k)
    hQc hQ hD hGQR Tc Tm Te
  obtain ⟨hR,hRQR⟩:=actual_smooth_lift_QR hκ (isOpen_S k) (isOpen_S h) hD hG hQc hQQR Rc Rm Re
  exact ⟨e,T,R,he,hT,hR,by simpa using hTQR,by simpa using hRQR,Tm,Rm,Te,Re,hRT,hTR,Tp,Tlow,Rlow⟩

theorem actual_smooth_confined_degree_strips {Y Y' K L E:Set ℂ}
    {P Q F θ ξ:ℂ→ℂ}{h k κ:ℝ}(hκ:0<κ)
    (A:UniversalEnd Y (𝓝ˢ K) θ P h)(B:UniversalEnd Y' (𝓝ˢ L) ξ Q k)
    (hY:IsOpen Y)(hY':IsOpen Y')(Fc:Continuous F)(Fd:ContDiffOn ℝ 1 F Y)
    (Fm:MapsTo F Y Y')(hFullSource:F⁻¹'Y'=Y)
    (hF:∀y∈Y,∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt F (E:ℂ→L[ℝ]ℂ) y∧QR κ (E:ℂ→L[ℝ]ℂ))
    (hCov:IsCoveringMap Fm.restrict)(hKL:MapsTo F K L)(hAvoid:Disjoint Y' E)
    {m:ℕ}(hm:0<m)(D:LocalDegree F K L E m):
    ∃e:ℤ,∃T R:ℂ→ℂ,(e=(m:ℤ)∨e=-(m:ℤ))∧ContDiffOn ℝ 1 T (S h)∧ContDiffOn ℝ 1 R (S k)∧
      (∀z∈S h,QR κ (fderiv ℝ T z))∧(∀z∈S k,QR κ (fderiv ℝ R z))∧
      MapsTo T (S h) (S k)∧MapsTo R (S k) (S h)∧
      (∀z∈S h,Q (T z)=F (P z))∧(∀z∈S k,F (P (R z))=Q z)∧
      (∀z∈S h,R (T z)=z)∧(∀z∈S k,T (R z)=z)∧
      (∀z∈S h,T (z+1)=T z+e)∧
      (∀η>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<η)∧
      ∀η>0,∃δ>0,∀z∈S k,z.im<δ→(R z).im<η:=by
  obtain ⟨e,T,R,he,hT,hR,hTQR,hRQR,Tm,Rm,Te,Re,hRT,hTR,Tp,Tlow,Rlow⟩:=
    actual_physical_smooth_cover_strips_QR hκ A B hY hY' Fd Fm hF hCov
      (actual_physical_cover_end_approach A.af Fc hKL)
  have heNat:0<e.natAbs:=Int.natAbs_pos.2 he
  have hSign:e=(e.natAbs:ℤ)∨e=-(e.natAbs:ℤ):=Int.natAbs_eq e
  obtain ⟨τ₀,hτ₀,hWlow⟩:=A.af.low D.W (D.openW.mem_nhdsSet.2 D.coreW)
  obtain ⟨τ,hτ,hτh,hττ₀,δ,hδ,hC⟩:=actual_signed_peripheral_deck_eq_physical_fiber heNat hSign A.af B.af
    Tm Rm hRT hTR Te Re Tp Tlow Rlow τ₀ hτ₀
  obtain ⟨O,hO,hOLow⟩:=A.onto τ hτ
  have hOLow':O∩Y⊆P '' S τ:=by simpa[min_eq_left hτh.le] using hOLow
  obtain ⟨V,hV,hCon⟩:=confined_local_preimage Fc D.boundedW D.confined hO
  obtain ⟨δ',hδ',hQlow⟩:=B.af.low (D.V∩V) (inter_mem (D.openV.mem_nhdsSet.2 D.coreV) hV)
  let η:=min k (min δ δ')/2
  have hη0:0<η:=half_pos (lt_min B.af.h_pos (lt_min hδ hδ'))
  have hηk:η<k:=(half_lt_self (lt_min B.af.h_pos (lt_min hδ hδ'))).trans_le (min_le_left _ _)
  have hηδ:η<δ:=(half_lt_self (lt_min B.af.h_pos (lt_min hδ hδ'))).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hηδ':η<δ':=(half_lt_self (lt_min B.af.h_pos (lt_min hδ hδ'))).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let w:ℂ:=(η:ℂ)*I
  have hw:w∈S k:=by simp[w,S,hη0,hηk]
  have hQV:=hQlow w hw (by simpa[w] using hηδ')
  have hQY:=B.af.maps hw
  have hSet:{z:ℂ|z∈P '' S τ∧F z=Q w}={z:ℂ|z∈D.W∧F z=Q w}:=by
    ext z;constructor
    · rintro ⟨⟨u,hu,rfl⟩,hEq⟩
      have hu':u∈S h:=⟨hu.1,hu.2.trans hτh⟩
      exact ⟨hWlow u hu' (hu.2.trans hττ₀),hEq⟩
    · rintro ⟨hzW,hEz⟩
      have hzO:=hCon z hzW (hEz.symm▸hQV.2)
      have hzY:z∈Y:=by
        rw[←hFullSource]
        change F z∈Y'
        rw[hEz]
        exact hQY
      exact ⟨hOLow' ⟨hzO,hzY⟩,hEz⟩
  have hCount:=hC w hw (by simpa[w] using hηδ)
  rw[hSet,D.degree _ ⟨hQV.1,fun hE=>disjoint_left.1 hAvoid hQY hE⟩] at hCount
  have hmE:m=e.natAbs:=hCount
  exact ⟨e,T,R,by rw[hmE];exact hSign,hT,hR,hTQR,hRQR,Tm,Rm,Te,Re,hRT,hTR,Tp,Tlow,Rlow⟩

theorem actual_smooth_confined_degree_width {Y Y' K L E:Set ℂ}
    {P Q F θ ξ:ℂ→ℂ}{h k κ:ℝ}(hκ:0<κ)
    (A:UniversalEnd Y (𝓝ˢ K) θ P h)(B:UniversalEnd Y' (𝓝ˢ L) ξ Q k)
    (hY:IsOpen Y)(hY':IsOpen Y')(Fc:Continuous F)(Fd:ContDiffOn ℝ 1 F Y)
    (Fm:MapsTo F Y Y')(hFullSource:F⁻¹'Y'=Y)
    (hF:∀y∈Y,∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt F (E:ℂ→L[ℝ]ℂ) y∧QR κ (E:ℂ→L[ℝ]ℂ))
    (hCov:IsCoveringMap Fm.restrict)(hKL:MapsTo F K L)(hAvoid:Disjoint Y' E)
    {m:ℕ}(hm:0<m)(D:LocalDegree F K L E m):
    k≤κ*(m:ℝ)*h∧(m:ℝ)*h≤κ*k:=by
  obtain ⟨e,T,R,he,hT,hR,hTQR,hRQR,Tm,Rm,Te,Re,hRT,hTR,Tp,Tlow,Rlow⟩:=
    actual_smooth_confined_degree_strips hκ A B hY hY' Fc Fd Fm hFullSource hF hCov hKL hAvoid hm D
  exact actual_smooth_signed_cover_height A.af.h_pos B.af.h_pos hκ.le hm
    he hT hR Tm Rm hRT hTR Tp hTQR hRQR

end GeneralMultibrot.ActualPrimitiveSmoothCoverQR
