/- True analytic ordinary outer cap of an arbitrary *chosen*
full marked AF on a bounded Green equipotential. The normalized
logarithm is taken only in its genuine sufficiently low collar.
Positive deck is derived by the checked strip theorem and exact
physical local fibers. Reflection yields an actual physical
boundary extension on that collar, not LC of any Julia set.
Reconstructed source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.CanonicalActualOuterGreenFilter
public import GeneralMultibrot.CanonicalOuterTurn
public import GeneralMultibrot.ActualLowEndPositiveDeck
public import GeneralMultibrot.CanonicalReflectedPeripheralCover
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount

@[expose] public section
open Set Filter Topology Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalCoreArea (outerF log_monodromy_of_wind)
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.ActualLowEndPositiveDeck
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4100000

structure OuterGreenMark {d:ℕ}(hd:2≤d)(c:ℂ)(H:ℝ)(P:ℂ→ℂ)(h:ℝ) where
  ρ:ℝ
  pos:0<ρ
  lt:ρ<h
  T:ℂ→ℂ
  G:ℂ→ℂ
  b:ℝ→ℝ
  e:ℤ
  ep:0<e
  Gc:Continuous G
  Gd:DifferentiableOn ℂ G (idealBand ρ)
  Gi:InjOn G (idealBand ρ)
  Eq:EqOn G T (S ρ)
  neg:∀z∈idealBand ρ,z.im<0→(G z).im<0
  bc:Continuous b
  bm:StrictMono b
  bp:∀x,b (x+1)=b x+e
  ax:∀x:ℝ,G (x:ℂ)=(b x:ℂ)
  phys:∀z∈S ρ,P z=globalChi d hd c (exp ((H:ℂ)+2*π*I*T z))

/-- Analytic physical outer marking from the exact chosen AF.
No normalization of the arbitrary given global P is made. -/
theorem actual_AL_outer_green_reflection {d:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈multibrotSet d){H:ℝ}(hH:0<H){Y:Set ℂ}
    (hY:Y⊆{z:ℂ|greenPotential d c z<H}){P:ℂ→ℂ}{h:ℝ}
    (A:AF Y (outerF {z:ℂ|greenPotential d c z<H}) P h):
    Nonempty (OuterGreenMark hd c H P h):=by
  let pot:=greenPotential d c
  let U:={z:ℂ|pot z<H}
  let Q:={z:ℂ|pot z∈Icc 0 (H/2)}
  have hQ:IsCompact Q:=isCompact_greenSet hd c (I:=Icc 0 (H/2)) isCompact_Icc
  have hQU:Q⊆U:=fun z hz=>hz.2.trans_lt (half_lt_self hH)
  obtain ⟨ε,hε,hLow⟩:=A.low Qᶜ (show Qᶜ∈outerF U from ⟨Q,hQU,hQ,subset_rfl⟩)
  obtain ⟨η,hη,hInj⟩:=A.inj
  let r:=min (min ε η) h/2
  have hrMin:0<min (min ε η) h:=lt_min (lt_min hε hη) A.h_pos
  have hr:0<r:=half_pos hrMin
  have hrε:r<ε:=(half_lt_self hrMin).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hrη:r<η:=(half_lt_self hrMin).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hrh:r<h:=(half_lt_self hrMin).trans_le (min_le_right _ _)
  have hSub:S r⊆S h:=fun z hz=>⟨hz.1,hz.2.trans hrh⟩
  have hPot:∀z∈S r,H/2<pot (P z)∧pot (P z)<H:=by
    intro z hz
    have he:=hLow z (hSub hz) (hz.2.trans hrε)
    refine ⟨?_,hY (A.maps (hSub hz))⟩
    by_contra! hn
    exact he ⟨greenPotential_nonneg d hd c _,hn⟩
  have hZero:pot 0=0:=greenPotential_zero_of_mem hd hc
  let Φ:=globalPhi d hd c
  let χ:=globalChi d hd c
  let F:=Φ∘P
  have hDom:∀z∈S r,(c,P z)∈dynamicalDomain d:=by
    intro z hz
    change pot 0<pot (P z)
    rw [hZero]
    exact (half_pos hH).trans (hPot z hz).1
  have Fd:DifferentiableOn ℂ F (S r):=(differentiableOn_globalPhi d hd c).comp (A.diff.mono hSub) hDom
  have hNorm:∀z∈S r,‖F z‖=Real.exp (pot (P z)):=fun z hz=>(globalChart d hd).phi_norm _ (hDom z hz)
  have Fne:∀z∈S r,F z≠0:=fun z hz=>norm_ne_zero_iff.1 (by rw [hNorm z hz];exact (Real.exp_pos _).ne')
  have Fper:∀z∈S r,F (z+1)=F z:=by intro z hz;dsimp[F];rw [A.period _ (hSub hz)]
  obtain ⟨l,ld,le,lper⟩:=log_monodromy_of_wind hr Fd Fper Fne (half_pos hr) (half_lt_self hr)
  have le':∀z∈S r,exp (l z)=F z:=by intro z hz;simpa using le z hz
  let z₀:ℂ:=(r/2:ℝ)*I
  have hz₀:z₀∈S r:=by simp [z₀,S,hr]
  have hz₁:z₀+1∈S r:=by simpa using CanonicalIdeal.add_mem hz₀ (1:ℤ)
  have heExp:exp (l (z₀+1))=exp (l z₀):=by rw [le' _ hz₁,Fper _ hz₀,le' _ hz₀]
  obtain ⟨e,he⟩:=exp_eq_exp_iff_exists_int.mp heExp
  have heWind:2*π*I*wind (fun t:ℝ=>F (t+(r/2:ℝ)*I)) 0=(e:ℂ)*(2*π*I):=by
    have h₀:=lper z₀ hz₀
    rw [h₀] at he
    linear_combination he
  have hDeck:∀z∈S r,l (z+1)=l z+(e:ℂ)*(2*π*I):=by
    intro z hz;rw [lper z hz,heWind]
  have hRe:∀z∈S r,(l z).re=pot (P z):=by
    intro z hz
    apply Real.exp_injective
    rw [←norm_exp,le' z hz,hNorm z hz]
  let T:ℂ→ℂ:=fun z=>(l z-(H:ℂ))/(2*π*I)
  have hπ:0<(2*π:ℝ):=Real.two_pi_pos
  have hπC:((2*π:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.2 hπ.ne'
  have hIm:∀z∈S r,(T z).im=(H-pot (P z))/(2*π):=by
    intro z hz
    dsimp [T]
    rw [show (2:ℂ)*π*I=((2*π:ℝ):ℂ)*I by push_cast;ring,div_mul_eq_div_div]
    rw [show ((l z-(H:ℂ))/((2*π:ℝ):ℂ))/I=((l z-(H:ℂ))/((2*π:ℝ):ℂ))*(-I) by rw [div_eq_mul_inv,inv_I]]
    simp only [mul_im,neg_im,neg_re,I_im,I_re,neg_zero,mul_zero,mul_neg,mul_one,zero_add,add_zero,Complex.div_ofReal_re,sub_re,ofReal_re,hRe z hz]
    ring
  have Td:DifferentiableOn ℂ T (S r):=(ld.sub_const _).div_const _
  have Tm:MapsTo T (S r) (S (H/(2*π))):=by
    intro z hz
    rw [show T z∈S (H/(2*π)) ↔ 0<(T z).im∧(T z).im<H/(2*π) from Iff.rfl,hIm z hz]
    exact ⟨div_pos (sub_pos.mpr (hPot z hz).2) hπ,
      div_lt_div_of_pos_right (by linarith [(hPot z hz).1]) hπ⟩
  have Tper:∀z∈S r,T (z+1)=T z+e:=by
    intro z hz
    dsimp [T];rw [hDeck z hz]
    field_simp [two_pi_I_ne_zero] <;> ring
  have Tlow:∀a>0,∃δ>0,∀z∈S r,z.im<δ→(T z).im<a:=by
    intro a ha
    let s:=min (H/2) (π*a)
    have hs:0<s:=lt_min (half_pos hH) (mul_pos Real.pi_pos ha)
    let C:={z:ℂ|pot z∈Icc 0 (H-s)}
    have hC:IsCompact C:=isCompact_greenSet hd c (I:=Icc 0 (H-s)) isCompact_Icc
    have hCU:C⊆U:=fun z hz=>hz.2.trans_lt (sub_lt_self H hs)
    obtain ⟨δ,hδ,hCavoid⟩:=A.low Cᶜ (show Cᶜ∈outerF U from ⟨C,hCU,hC,subset_rfl⟩)
    refine ⟨δ,hδ,fun z hz hzδ=>?_⟩
    have hAvoid:=hCavoid z (hSub hz) hzδ
    have hP:H-s<pot (P z):=by
      by_contra! hn;exact hAvoid ⟨greenPotential_nonneg d hd c _,hn⟩
    rw [hIm z hz]
    apply (div_lt_iff₀ hπ).2
    have hs':s≤π*a:=min_le_right _ _
    nlinarith [mul_pos Real.pi_pos ha]
  have hep:0<e:=actual_horizontal_lower_positive_deck hr Td Tm Tper Tlow
  have Ti:InjOn T (S r):=by
    intro z hz w hw hEq
    have hl:l z=l w:=by
      have h:=congrArg (fun u:ℂ=>u*(2*π*I)) hEq
      dsimp [T] at h
      rw [div_mul_cancel₀ _ two_pi_I_ne_zero,div_mul_cancel₀ _ two_pi_I_ne_zero] at h
      linear_combination h
    have hF:F z=F w:=by rw [←le' z hz,←le' w hw,hl]
    have hP:P z=P w:=by
      have h₁:χ (F z)=P z:=(globalChart d hd).chi_phi _ (hDom z hz)
      have h₂:χ (F w)=P w:=(globalChart d hd).chi_phi _ (hDom w hw)
      rw [←h₁,←h₂,hF]
    obtain ⟨n,hn⟩:=hInj _ (hSub hz) _ (hSub hw) (hz.2.trans hrη) (hw.2.trans hrη) hP
    have hN:=actual_peripheral_lift_int_shift Tper z hz n
    rw [←hn,←hEq] at hN
    have h0:(n:ℂ)*(e:ℂ)=0:=by linear_combination -hN
    have hne:(e:ℂ)≠0:=by exact_mod_cast hep.ne'
    have hn0:n=0:=by exact_mod_cast (mul_eq_zero.mp h0).resolve_right hne
    simpa [hn0] using hn.symm
  obtain ⟨G,b,Gc,Gd,Gi,GE,Gneg,bc,bm,bp,hAx,hLim⟩:=
    actual_reflected_peripheral_boundary hr hep Td Tm Ti Tper Tlow
  refine ⟨⟨r/2,half_pos hr,(half_lt_self hr).trans hrh,T,G,b,e,hep,Gc,Gd,Gi,GE,Gneg,bc,bm,bp,hAx,?_⟩⟩
  intro z hz
  have hzR:z∈S r:=⟨hz.1,hz.2.trans (half_lt_self hr)⟩
  have hExp:exp ((H:ℂ)+2*π*I*T z)=F z:=by
    rw [←le' z hzR]
    congr 1
    dsimp [T];field_simp [two_pi_I_ne_zero] <;> ring
  rw [hExp]
  exact ((globalChart d hd).chi_phi _ (hDom z hzR)).symm

end GeneralMultibrot.ActualALMeasuredSelection
