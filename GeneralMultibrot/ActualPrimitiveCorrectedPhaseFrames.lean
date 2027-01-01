/- Construct the exact positive all-phase funnel frames from the
actual corrected pseudo-return covering, smooth QR bound, and true
canonical marked physical holes. The finite suffix costs the small
correction once, not by multiplying distortion through p iterates. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPhaseCoverFrames
public import GeneralMultibrot.ActualPrimitiveSignedStripHeight
public import GeneralMultibrot.ActualPrimitiveHorizontalFunnelBounds
public import GeneralMultibrot.ActualPrimitiveAllPhaseFunnelGeometry
public import GeneralMultibrot.ActualPrimitivePseudoLocalQCGerm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitivePseudoCycleMarkData
open GeneralMultibrot.ActualPrimitivePseudoPhaseCoverFrames
open GeneralMultibrot.ActualPrimitiveSignedStripHeight
open GeneralMultibrot.ActualPrimitivePseudoQR
open GeneralMultibrot.ActualPrimitiveHorizontalFunnelBounds
open GeneralMultibrot.ActualPrimitiveAllPhaseFunnelGeometry
open GeneralMultibrot.ActualPrimitivePseudoLocalQCGerm
open GeneralMultibrot.ActualPrimitiveCoverLocalQCGerms
open GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.CanonicalCoreArea (physicalDomain)
namespace GeneralMultibrot.ActualPrimitiveCorrectedPhaseFrames
set_option maxHeartbeats 3800000

theorem actual_small_correction_K {ε:ℝ}(he:0≤ε)(he4:ε≤1/4):
    1≤(1+ε)^2/(1-2*ε)∧(1+ε)^2/(1-2*ε)≤1+10*ε:=by
  have hDen:0<1-2*ε:=by linarith
  constructor
  · apply (le_div_iff₀ hDen).2
    nlinarith[sq_nonneg ε]
  · apply (div_le_iff₀ hDen).2
    nlinarith[mul_nonneg he (sub_nonneg.mpr he4)]

theorem actual_local_QC_injection {F:ℂ→ℂ}{z:ℂ}(h:HasLocalQC F z):
    ∃V:Set ℂ,IsOpen V∧z∈V∧InjOn F V:=by
  obtain ⟨g,b,hg,hEq⟩:=h
  obtain ⟨V,hV,hVo,hzV⟩:=_root_.eventually_nhds_iff.1 hEq
  exact ⟨V,hVo,hzV,fun x hx y hy he=>hg.1.1.injective ((hV x hx).trans (he.trans (hV y hy).symm))⟩

/-- For fixed degree and true common canonical central height, select
uniform physical bands and actual finite positive covering frames for
every corrected phase. The hypothesis ν≤h0 is the separate measured
width law; no substitute for that law is assumed. -/
theorem actual_corrected_phase_frames {d:ℕ}(hd:2≤d){ν:ℝ}(hν:0<ν):
    ∃s γ t ε₀:ℝ,0<s∧0<γ∧γ<s∧0<t∧t<s/(d:ℝ)∧0<ε₀∧ε₀≤1/4∧s<ν/8∧
      ∀{p:ℕ}[NeZero p](hp:0<p){c:ℂ}
      (D:AdmissibleSource d p c){φ:ℂ≃ₜℂ}{bφ:BeltramiCoeff}{q:ℂ→ℂ}{C A O:Set ℂ}
      (T:CycleData d p c φ A)(hφQC:IsQCAnalytic φ bφ)(hφ0:φ 0=0)
      (hC:IsClosed C)(hCE:C⊆D.E)(hq:ContDiff ℝ 1 q)(hφ:∀z,φ z=z+q z)
      (hOff:∀z∉C,φ z=z){ε:ℝ}(hε:0≤ε)(hε₀:ε≤ε₀)(hSmall:∀z,‖fderiv ℝ q z‖≤ε)
      (hOo:IsOpen O)(hOb:IsBounded O)(hOc:IsConnected O)(hOf:IsPreconnected Oᶜ)
      (hKO:∀i:Fin p,((criticalIter d c∘φ)^[i.val]) '' A⊆O)
      (hPre:(criticalIter d c∘φ)⁻¹'O⊆O)(hAllFull:IsPreconnected (⋃i:Fin p,((criticalIter d c∘φ)^[i.val]) '' A)ᶜ),
      let F:=criticalIter d c∘φ
      let K:=fun i:Fin p=>F^[i.val] '' A
      let Y:=physicalDomain O K
      let i₀:Fin p:=⟨0,hp⟩
      ∀{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{φ' θ:Fin p→ℂ→ℂ},
      ν≤h (some i₀)→
      (∀i:Fin p,ExteriorPair (K i) (φ' i) (θ i))→
      (∀i:Fin p,UniversalEnd Y (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))→
      ∀i:Fin p,Nonempty (PhaseFrame (K:=K i) (P:=P (some i₀)) (P':=P (some i))
        (h:=h (some i₀)) (a:=if i.val=0 then s-γ/2 else h (some i)/2) (t:=t) (s:=s)
        (F^[p-i.val]) (θ i) (if i.val=0 then d else 1)):=by
  obtain ⟨s,γ,t,δ,hs,hγ,hγs,ht,htd,hδ,hδ4,hsmall,hGain⟩:=actual_horizontal_QC_funnel_bounds hd hν
  let ε₀:=min (1/4:ℝ) (δ/10)
  have hε₀:0<ε₀:=lt_min (by norm_num) (div_pos hδ (by norm_num))
  refine ⟨s,γ,t,ε₀,hs,hγ,hγs,ht,htd,hε₀,min_le_left _ _,hsmall,?_⟩
  intro p inst hp c D φ bφ q C A O T hφQC hφ0 hC hCE hq hφ hOff ε hε hεle hSmall hOo hOb hOc hOf hKO hPre hAllFull
  let F:=criticalIter d c∘φ
  let K:=fun i:Fin p=>F^[i.val] ''A
  let Y:=physicalDomain O K
  let i₀:Fin p:=⟨0,hp⟩
  dsimp only
  intro P h φ' θ hH E B i
  let n:=p-i.val
  let m:=if i.val=0 then d else 1
  let κ:ℝ:=(1+ε)^2/(1-2*ε)
  have hε4:ε≤1/4:=hεle.trans (min_le_left _ _)
  have hε2:ε<1/2:=hε4.trans_lt (by norm_num)
  obtain ⟨hκ,hκ10⟩:=actual_small_correction_K hε hε4
  have hκδ:κ≤1+δ:=hκ10.trans (by linarith[hεle.trans (min_le_right _ _)])
  have h0:phase (0:ZMod p)=i₀:=by
    apply Fin.ext
    simp[i₀,phase_val]
  obtain ⟨Q,k,U,hNear,hXY,hXo,hYo,hReg,hCov,e,T',R,J,he,T'c,Rc,TQR,RQR,Tm,Rm,Te,Re,hRT,hTR,Tp,Tlow,Rlow,Jd,Jm,Jcomm,Jp,Jlow⟩:=
    actual_pseudo_suffix_phase_cover hd hp D T hφQC hφ0 hC hCE hq hφ hOff hε hε2 hSmall
      hOo hOb hOc hOf hKO hPre hAllFull E B i
  let X:=(F^[n])⁻¹'Y
  have hT0:∀z∈S k,P (some i₀) (T' z)=F^[n] (Q z):=by simpa[h0,n] using Te
  have hR0:∀z∈S (h (some i₀)),F^[n] (Q (R z))=P (some i₀) z:=by simpa[h0,n] using Re
  have hR':ContDiffOn ℝ 1 R (S (h (some i₀))):=by simpa[h0] using Rc
  have hRQR':∀z∈S (h (some i₀)),QR κ (fderiv ℝ R z):=by simpa[h0,κ] using RQR
  have hTm':MapsTo T' (S k) (S (h (some i₀))):=by simpa[h0] using Tm
  have hRm':MapsTo R (S (h (some i₀))) (S k):=by simpa[h0] using Rm
  have hTR':∀z∈S (h (some i₀)),T' (R z)=z:=by simpa[h0] using hTR
  have hRlow':∀η>0,∃δ>0,∀z∈S (h (some i₀)),z.im<δ→(R z).im<η:=by simpa[h0] using Rlow
  have hGerm:∀w∈X,HasLocalQC (F^[n]) w:=fun w hw=>
    actual_pseudo_finite_local_qc_germ hd hφQC hφ0 n (hReg w hw)
  have hLocT:=actual_cover_forward_local_QC_germs U (B i₀) hGerm T'c.continuousOn hTm' hT0
  have hLocR:=actual_cover_inverse_local_QC_germs U (B i₀) hGerm hR'.continuousOn hRm' hR0
  have hm:0<m:=by dsimp[m];split_ifs<;>omega
  have hmD:m≤d:=by dsimp[m];split_ifs<;>omega
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hκpos:0<κ:=zero_lt_one.trans_le hκ
  obtain ⟨hHk,hkH⟩:=actual_smooth_signed_cover_height U.af.h_pos (B i₀).af.h_pos hκpos.le hm he
    T'c hR' hTm' hRm' hRT hTR' Tp TQR hRQR'
  have hkl:h (some i₀)/((m:ℝ)*κ)≤k:=by
    apply (div_le_iff₀ (mul_pos hmR hκpos)).2
    nlinarith[hHk]
  have hku:k≤κ*h (some i₀)/(m:ℝ):=by
    apply (le_div_iff₀ hmR).2
    simpa [m,mul_comm] using hkH
  obtain ⟨hePos,htK,hLow,hCrit,hInner⟩:=hGain hH (B i).af.h_pos hm hmD hκ hκδ hkl hku he
    (T'c.differentiableOn (by norm_num)) (hR'.differentiableOn (by norm_num)) hTm' hRm' hRT hTR' Tp Tlow hRlow'
    TQR hRQR' hLocT hLocR Jd Jm Jp Jlow
  have hTp:∀z∈S k,T' (z+1)=T' z+(m:ℤ):=by simpa[hePos] using Tp
  have hTper:=actual_peripheral_lift_int_shift hTp
  have hRper:=actual_peripheral_reverse_int_deck (actual_peripheral_reverse_deck hTm' hRm' hRT hTR' hTp)
  have hJlo:∀z∈S (h (some i₀)),z.im≤s→J (R z)∈S (if i.val=0 then s-γ/2 else h (some i)/2):=by
    intro z hz hzs
    by_cases hi:i.val=0
    · rw[if_pos hi]
      have hi':i=i₀:=Fin.ext hi
      exact hCrit (by simp[m,hi]) (congrArg (fun j=>h (some j)) hi') z hz hzs
    · rw[if_neg hi]
      exact hLow z hz hzs
  refine ⟨⟨X,Q,k,U,htK,hXo,hXY.trans (fun w hw hKi=>hw.2 (mem_iUnion.2 ⟨i,hKi⟩)),hNear,
    fun w hw=>actual_local_QC_injection (hGerm w hw),
    T',R,J,T'c.continuousOn,hR'.continuousOn,hTm',hRm',hRT,hTR',hT0,
    ?_,?_,Tlow,hRlow',Jcomm,hJlo,hInner⟩⟩
  · intro z hz j
    simpa [m,mul_comm] using hTper z hz j
  · intro z hz j
    simpa [m,mul_comm] using hRper z hz j

end GeneralMultibrot.ActualPrimitiveCorrectedPhaseFrames
