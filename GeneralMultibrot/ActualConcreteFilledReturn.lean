/-
Private all-degree Multibrot AL1.1. Build the true proper filled
peripheral return from an ACTUAL physical covering and actual
marked compact end data, not from a hypothetical prescribed strip
map. Reflection supplies the genuine inverse lower filter; rotation
passes the checked horizontal lifts to the filled vertical convention.
-/
module
public import GeneralMultibrot.ActualMarkedFilledReturn
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualClosedAnnularQuotient GeneralMultibrot.ActualMarkedFilledReturn
noncomputable section
namespace GeneralMultibrot.ActualConcreteFilledReturn
set_option maxHeartbeats 1800000

/-- Actual physical regular cover lifts to a true proper analytic
filled return of exact positive peripheral degree. Both actual
filled charts may have noninjective physical projections outside
their own marked inner caps. -/
theorem actual_concrete_filled_proper_return {Y Y' D D' C C' K K' V V':Set ℂ}
    {P P' Q Q' J J' F θ θ':ℂ→ℂ}{H H':ℂ≃ₜℂ}{h k:ℝ}
    (hY:IsOpen Y)(Fd:Differentiable ℂ F)(Fder:∀z∈Y,deriv F z≠0)
    (Fm:MapsTo F Y Y')(Fc:IsCoveringMap Fm.restrict)(hFK:MapsTo F K K')
    (A:UniversalEnd Y (𝓝ˢ K) θ P h)(B:UniversalEnd Y' (𝓝ˢ K') θ' P' k)
    (hD:IsOpen D)(hD':IsOpen D')(hDb:IsBounded D)
    (hC:IsCompact C)(hC':IsCompact C')(hCD:C⊆D)(hC'D':C'⊆D')
    (hHC:H '' K=C)(hHC':H' '' K'=C')(hKV:K⊆V)(hKV':K'⊆V')
    (hVo:IsOpen V)(hV'o:IsOpen V')(hHD:H '' V⊆D)(hHD':H' '' V'⊆D')
    (hH'D:DifferentiableOn ℂ H' V')(hQ:DifferentiableOn ℂ Q D)
    (hQH:EqOn (Q∘H) id V)(hQH':EqOn (Q'∘H') id V')
    (hJd:DifferentiableOn ℂ J (roundAnnulus h))(hJb:BijOn J (roundAnnulus h) (D\C))
    (hJ'd:DifferentiableOn ℂ J' (roundAnnulus k))(hJ'b:BijOn J' (roundAnnulus k) (D'\C'))
    (hJRel:∀z∈verticalStrip h,Q (J (annularExp z))=P (I*z))
    (hJ'Rel:∀z∈verticalStrip k,Q' (J' (annularExp z))=P' (I*z))
    (hSrcOnto:∀t>0,∃O∈𝓝ˢ C,O∩(D\C)⊆(J∘annularExp) '' verticalStrip (min t h))
    (hSrcLow:∀O∈𝓝ˢ C,∃ε>0,∀z∈verticalStrip h,z.re<ε→J (annularExp z)∈O)
    (hTgtOnto:∀t>0,∃O∈𝓝ˢ C',O∩(D'\C')⊆(J'∘annularExp) '' verticalStrip (min t k))
    (hTgtLow:∀O∈𝓝ˢ C',∃ε>0,∀z∈verticalStrip k,z.re<ε→J' (annularExp z)∈O):
    ∃ e:ℤ,0<e∧∃ G:ℂ→ℂ,∃ GM:MapsTo G D D',DifferentiableOn ℂ G D∧
      IsProperMap GM.restrict∧MapsTo G C C'∧MapsTo G (D\C) (D'\C')∧
      (∀w∈D,Q' (G w)=F (Q w))∧∀w∈D'\C',{z:ℂ|z∈D∧G z=w}.ncard=e.toNat:=by
  have hEnd:=actual_physical_cover_end_approach A.af Fd.continuous hFK
  obtain ⟨T,R,e,he,Td,Rd,Tm,Rm,Te,Re,hRT,hTR,Tp,Tlow⟩:=actual_cover_low_peripheral_equiv A.af B hY
    Fd.differentiableOn Fder Fm Fc hEnd
  obtain ⟨G,b,Gc,Gd,Gi,GE,Gneg,bc,bm,bp,Gax,hlim⟩:=
    actual_reflected_peripheral_boundary A.af.h_pos he Td Tm
      (fun z hz w hw heq=>by have h:=congrArg R heq;simpa [hRT _ hz,hRT _ hw] using h) Tp Tlow
  have hbs:=actual_periodic_real_cover_surjective he bc bp
  have Rlo:∀x:ℝ,∃y:ℝ,Tendsto R (𝓝[S k] (x:ℂ)) (𝓝 (y:ℂ)):=by
    intro x
    obtain ⟨y,hy⟩:=hbs x
    refine ⟨y,?_⟩
    simpa [hy] using actual_reflected_cover_inverse_mark (k:=k) A.af.h_pos hRT Gd Gi GE Gneg Gax y
  have Rper:=actual_peripheral_reverse_deck Tm Rm hRT hTR Tp
  have Rlow:=actual_reflected_inverse_low (h:=h) he Rper Rlo
  let U:ℂ→ℂ:=fun z=>-I*T (I*z)
  let W:ℂ→ℂ:=fun z=>-I*R (I*z)
  have hUd:DifferentiableOn ℂ U (verticalStrip h):=(Td.comp (by fun_prop) rotate_to_horizontal).const_mul _
  have hWd:DifferentiableOn ℂ W (verticalStrip k):=(Rd.comp (by fun_prop) rotate_to_horizontal).const_mul _
  have hUm:MapsTo U (verticalStrip h) (verticalStrip k):=fun z hz=>rotate_to_vertical (Tm (rotate_to_horizontal hz))
  have hWm:MapsTo W (verticalStrip k) (verticalStrip h):=fun z hz=>rotate_to_vertical (Rm (rotate_to_horizontal hz))
  have hWU:∀z∈verticalStrip h,W (U z)=z:=by
    intro z hz
    have hArg:I*U z=T (I*z):=by dsimp [U];linear_combination (-T (I*z))*I_sq
    dsimp [W];rw [hArg,hRT _ (rotate_to_horizontal hz)];linear_combination (-z)*I_sq
  have hUW:∀z∈verticalStrip k,U (W z)=z:=by
    intro z hz
    have hArg:I*W z=R (I*z):=by dsimp [W];linear_combination (-R (I*z))*I_sq
    dsimp [U];rw [hArg,hTR _ (rotate_to_horizontal hz)];linear_combination (-z)*I_sq
  have hUPer:∀z∈verticalStrip h,U (z+I)=U z+(e:ℂ)*I:=by
    intro z hz
    have hp:=Tp (I*z-1) (by simpa [S] using CanonicalIdeal.add_mem (rotate_to_horizontal hz) (-1:ℤ))
    have hEq:T (I*z-1)=T (I*z)-e:=by rw [sub_add_cancel] at hp;linear_combination -hp
    dsimp [U];rw [show I*(z+I)=I*z-1 by linear_combination I_sq,hEq];ring
  have hURel:∀z∈verticalStrip h,Q' (J' (annularExp (U z)))=F (Q (J (annularExp z))):=by
    intro z hz
    rw [hJ'Rel _ (hUm hz),hJRel z hz,show I*U z=T (I*z) by dsimp [U];linear_combination (-T (I*z))*I_sq]
    exact Te _ (rotate_to_horizontal hz)
  have hULow:∀η>0,∃δ>0,∀z∈verticalStrip h,z.re<δ→(U z).re<η:=by
    intro η hη
    obtain ⟨δ,hδ,hNear⟩:=Tlow η hη
    exact ⟨δ,hδ,fun z hz h=>by simpa [U] using hNear _ (rotate_to_horizontal hz) (by simpa using h)⟩
  have hWLow:∀η>0,∃δ>0,∀z∈verticalStrip k,z.re<δ→(W z).re<η:=by
    intro η hη
    obtain ⟨δ,hδ,hNear⟩:=Rlow η hη
    exact ⟨δ,hδ,fun z hz h=>by simpa [W] using hNear _ (rotate_to_horizontal hz) (by simpa using h)⟩
  obtain ⟨G',GM,hGd,hGprop,hGC,hGann,hGrel,_,hGdeg⟩:=actual_marked_filled_proper_return hD hD' hDb hC hC'
    hCD hC'D' hHC hHC' hKV hKV' hVo hV'o hHD hHD' hH'D hQ hQH hQH' Fd.differentiableOn hFK
    hJd hJb hJ'd hJ'b hUd hUm hWm hWd.continuousOn hWU hUW he hUPer hURel hULow hWLow hSrcOnto hSrcLow hTgtOnto hTgtLow
  exact ⟨e,he,G',GM,hGd,hGprop,hGC,hGann,hGrel,hGdeg⟩

end GeneralMultibrot.ActualConcreteFilledReturn
