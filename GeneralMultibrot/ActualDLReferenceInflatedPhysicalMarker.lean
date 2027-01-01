/- Exact selected physical H4 inflated bush and its zero-bin
marker, transported from the FULL normalized inverse bush.
Both physical noncut and old-bush-exterior membership are
consequences of the actual saturated old phase and the shared
model outside sector. -/
module
public import GeneralMultibrot.ActualDLReferenceModelBushTransport
public import GeneralMultibrot.ActualDLReferenceModelFlower
public import GeneralMultibrot.ActualDLContextFiniteConjugacy
public import GeneralMultibrot.ActualDLZeroMarkerAttachment
@[expose] public section
open Set Function Topology Complex
open GeneralMultibrot
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLContextFiniteConjugacy
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLZeroMarkerAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1550000

theorem actual_H4_inflated_physical_marker {d p q s:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a)(M:LittleReturn d c (p*q))(L:LittleReturn d a q)
    (hSub:littleFill M⊆littleFill C.P.L)(hImg:C.J ''littleFill M=littleFill L)
    (hRet:(criticalIter d a)^[q] ''littleFill L=littleFill L)
    {T:Set ℂ}(hT:T=C.K∩(((criticalIter d c)^[p])^[s])⁻¹'actualFlower M C.i)
    (hTc:IsPreconnected T)(hBK:actualFlower M C.i⊆C.K)
    (V:ℕ→RaySector hd a){A:ℝ}(hAL:∀t,(V t).A=A/(d:ℝ)^t)
    (hV:∀t,criticalIter d a (V (t+1)).x=(V t).x)
    (hFix:criticalIter d a (V 0).x=(V 0).x)(hNe:(V 0).x≠(V 1).x)
    (hNest:∀t,closure (V (t+1)).reg∩filledJuliaSet d a⊆closure (V t).reg∩filledJuliaSet d a)
    (hs:0<s)
    (hα:(V 0).x∈⋃i:Fin q,(criticalIter d a)^[i.val] ''littleFill L)
    (hOld:(V 1).x∈⋃i:Fin q,(criticalIter d a)^[i.val] ''littleFill L)
    (hDis:Disjoint (⋃i:Fin q,(criticalIter d a)^[i.val] ''littleFill L) (V 1).reg)
    (hNew:(V (s+1)).x∈connectedComponentIn (((criticalIter d a)^[s])⁻¹'(⋃i:Fin q,(criticalIter d a)^[i.val] ''littleFill L)) (V 0).x)
    (hNC:IsPreconnected (connectedComponentIn (((criticalIter d a)^[s])⁻¹'(⋃i:Fin q,(criticalIter d a)^[i.val] ''littleFill L)) (V 0).x\{(V (s+1)).x})):
    C.H.symm (V 1).x∈actualFlower M C.i∧
      C.H.symm (V (s+1)).x∈T\actualFlower M C.i∧(V (s+1)).x∈(V 1).reg∧
      IsPreconnected (T\{C.H.symm (V (s+1)).x}):=by
  let B:=actualFlower M C.i
  let B':Set ℂ:=⋃i:Fin q,(criticalIter d a)^[i.val] ''littleFill L
  let F:=((criticalIter d c)^[p])^[s]
  let g:=criticalIter d a
  have hHB:C.H ''B=B':=actual_H4_context_flower_image C M L hSub hImg hRet
  obtain ⟨W,hW,hKW,hComm⟩:=actual_context_finite_conjugacy C s
  have hHT:C.H ''T=(g^[s])⁻¹'B':=actual_H4_full_model_bush_preimage hd C.H C.Himg hBK hHB
    (fun z hz=>hComm z (hKW hz) s le_rfl) hT
  have hOld':C.H.symm (V 1).x∈B:=by
    have hm:(V 1).x∈B':=hOld
    rw [←hHB] at hm
    obtain ⟨z,hz,he⟩:=hm
    rw [←he,C.H.symm_apply_apply]
    exact hz
  have hαP:g^[s] (V 0).x∈B':=by rw [Function.iterate_fixed hFix];exact hα
  have hNew':(V (s+1)).x∈(g^[s])⁻¹'B':=connectedComponentIn_subset _ _ hNew
  have hNewT:C.H.symm (V (s+1)).x∈T:=by
    obtain ⟨z,hz,he⟩:=hHT.symm ▸ hNew'
    rw [←he,C.H.symm_apply_apply]
    exact hz
  have hNest':∀t,filledJuliaSet d a∩closure (V (t+1)).reg⊆filledJuliaSet d a∩closure (V t).reg:=
    fun t=>by simpa only [inter_comm] using hNest t
  have hAngle:(V (s+1)).A=(V 1).A/(d:ℝ)^s:=by rw [hAL,hAL,pow_one,pow_succ,div_div,mul_comm]
  have hInside: (V (s+1)).x∈(V 1).reg:=(actual_normalized_zero_marker_inside_base C.ha hs V hAL hV hFix hNe hNest' (V (s+1)) hAngle).2
  have hOutside:C.H.symm (V (s+1)).x∉B:=by
    intro h
    have hp:(V (s+1)).x∈B':=hHB ▸ (show (V (s+1)).x∈C.H ''B from ⟨_,h,C.H.apply_symm_apply _⟩)
    exact disjoint_left.1 hDis hp hInside
  exact ⟨hOld',⟨hNewT,hOutside⟩,hInside,actual_H4_model_bush_noncut_transport C.H hTc hHT hαP hNC⟩

end GeneralMultibrot.ActualDLRealAttachment
