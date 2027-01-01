/- A true integer-wrap gap cannot be declared null merely because
its two physical terminal ray points agree. This is a concrete
full-positive-complement obstruction, not an assertion that the
particular adjacent rank gaps in the recursively selected tower
necessarily wrap. -/
module
public import GeneralMultibrot.ActualB13HighArmIntegerTurns
public import GeneralMultibrot.ActualCanonicalExteriorPair
public import GeneralMultibrot.ActualB13ParentOrdinaryLoopObstruction
public import GeneralMultibrot.ActualB13ExactRankGapLoopFactorization
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open scoped Real ComplexConjugate
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.CanonicalWinding GeneralMultibrot.ExteriorWinding
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCanonicalExteriorPair
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 2500000

theorem actual_high_turn_one_wind {d:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d)(ha:a∈filledJuliaSet d c)
    {H A₀:ℝ}(hH:0<H):
    wind (highPhysicalTurn hd c H A₀ 1) a=1:=by
  let E:=actual_global_exterior_pair hd hc
  obtain ⟨lam,hLam,hInf⟩:=E.phi_norm
  obtain ⟨M,hMd,hMe,hMp⟩:=exterior_log_increment E.phi_diff
    (fun u hu h=>E.phi_maps hu (h ▸ ha)) hLam hInf
  let u:ℝ→ℂ:=fun t=>(H:ℂ)+(2*Real.pi*(A₀+t):ℝ)*I
  have huc:Continuous u:=by dsimp[u];fun_prop
  have hu:MapsTo u I₁ half:=by
    intro t ht
    change 0<(u t).re
    simpa[u,add_re,mul_re] using hH
  let L:=M∘u
  have hLc:ContinuousOn L I₁:=hMd.continuousOn.comp huc.continuousOn hu
  have hE:∀t∈I₁,exp (L t)=highPhysicalTurn hd c H A₀ 1 t-a:=by
    intro t ht
    change exp (M (u t))=_
    rw[hMe _ (hu ht)]
    simp[highPhysicalTurn,directPhysicalStrip,rayPt,phaseAngle,u,exp_add,←ofReal_exp]
  have h:=wind_eq hLc hE
  have he:u 1=u 0+2*π*I:=by dsimp[u];push_cast;ring
  have hΔ:L 1-L 0=2*π*I:=by
    change M (u 1)-M (u 0)=_
    rw[he]
    have hp:=hMp _ (hu zI)
    linear_combination hp
  rw[hΔ] at h
  apply mul_left_cancel₀ two_pi_I_ne_zero
  linear_combination -h

theorem actual_full_high_turn_one {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {H A₀:ℝ}(hH:0<H):
    FullPath (positivePostcritical d c)ᶜ
      (directPhysicalStrip hd c (H,A₀)) (directPhysicalStrip hd c (H,A₀))
      (highPhysicalTurn hd c H A₀ 1):=by
  refine ⟨(continuousOn_directPhysicalStrip hd hc).comp
      (show Continuous (fun t:ℝ=>(H,A₀+((1:ℤ):ℝ)*t)) by fun_prop).continuousOn
      (fun _ _=>hH),?_,?_,?_⟩
  · intro t ht he
    have hh:=directPhysicalStrip_green hd hc (q:=(H,A₀+((1:ℤ):ℝ)*t)) hH
    have hz:=greenPotential_zero_of_mem_filled hd (actual_positive_postcritical_in_filled hd hc he)
    change greenPotential d c (highPhysicalTurn hd c H A₀ 1 t)=H at hh
    rw[hh] at hz
    exact hH.ne' hz
  · simp[highPhysicalTurn]
  · simp only [highPhysicalTurn,directPhysicalStrip,mul_one,phaseAngle_add_int]

theorem actual_high_gap_integer_not_null {d:ℕ}(hd:2≤d){c a y:ℂ}
    (hc:c∈multibrotSet d)(ha:a∈positivePostcritical d c)
    (hy:y∉positivePostcritical d c){H A₀ A:ℝ}
    (hH:0<H)(hA:A∈landingAngles d hd c y):
    ¬Lnd (positivePostcritical d c)ᶜ
      (join (highPhysicalArm hd c y H A₀ (A+1))
        (reversePath (highPhysicalArm hd c y H A₀ A)))
      (fun _=>directPhysicalStrip hd c (H,A₀)):=by
  let p:=directPhysicalStrip hd c (H,A₀)
  let T:=highPhysicalTurn hd c H A₀ 1
  let R:=highPhysicalArm hd c y H A₀ A
  let R':=highPhysicalArm hd c y H A₀ (A+1)
  let O:=(positivePostcritical d c)ᶜ
  have hT:FullPath O p p T:=actual_full_high_turn_one hd hc hH
  have hR:FullPath O p y R:=by
    have h:=actual_high_physical_arm_path hd hc (A₀:=A₀) hH hA
    refine ⟨h.1,?_,h.2.2.1,h.2.2.2⟩
    intro t ht
    rcases ht.2.eq_or_lt with he|he
    · rw[he];unfold R;rw[h.2.2.2];exact hy
    · exact h.2.1 ⟨ht.1,he⟩
  have hTR:Lnd O (join T R) R':=by
    simpa[T,R,R',Int.cast_one] using actual_high_physical_turn_arm hd hc (A₀:=A₀) hH hA (1:ℤ)
  have h1:=hTR.symm.cat hR.reverse.refl_class (by
    rw[←hTR.ends.2,join_one,hR.2.2.2,hR.reverse.2.2.1])
  have h2:=actual_landed_concat_assoc hT hR hR.reverse.asLanded
  have h3:=hT.refl_class.cat (actual_full_arm_inverse_cancel hR)
    (by rw[hT.2.2.2,join_zero,hR.2.2.1])
  have hGap:Lnd O (join R' (reversePath R)) T:=
    h1.trans (h2.trans (h3.trans (actual_full_right_const hT)))
  intro hN
  have hTc:Lnd O T (fun _=>p):=hGap.symm.trans hN
  have hp:p∈O:=by
    rw[←hT.2.2.1];exact hT.2.1 zI
  have hW:=actual_closed_landed_class_preserves_wind hTc
    (hT.2.2.1.trans hT.2.2.2.symm) (hT.2.1 oI) (show a∉O from by simpa[O] using ha)
  have hpa:p-a≠0:=sub_ne_zero.2 (fun e=>by
    apply hp;rw[e];exact ha)
  have hz:=wind_eq (J:=fun _=>p) (q:=a) (L:=fun _=>log (p-a))
    continuousOn_const (fun _ _=>exp_log hpa)
  have hz':wind (fun _=>p) a=0:=by
    apply mul_left_cancel₀ two_pi_I_ne_zero
    simpa using hz.symm
  rw[actual_high_turn_one_wind hd hc (actual_positive_postcritical_in_filled hd hc ha) hH,hz'] at hW
  exact one_ne_zero hW

end GeneralMultibrot.ActualNormalizedFilledEnd
