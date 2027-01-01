/- Genuine signed winding invariance of an arbitrary full loop
under an orientation-preserving homeomorphism. The logarithm
deck law is retained on the whole punctured-plane cover, not just
a selected finite sheet. This compares the signs of paired
one-hole characteristic loops without choosing their signs
independently or dropping the exterior integer turns. -/
module
public import GeneralMultibrot.ActualAKLSGeneralPowerLift
public import GeneralMultibrot.UnboundedOuterBoundaryGraph
public import GeneralMultibrot.ActualB13SameDiskCapClass
public import GeneralMultibrot.ActualB13CalibratedOrdinaryQCChart
@[expose] public section
noncomputable section
open Set Filter Topology Function Metric Complex
open scoped Real
open GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.ActualAKLSGeneralPowerLift
open GeneralMultibrot.UnboundedOuterBoundaryGraph (wind_int)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000
local notation "I₁"=>Icc (0:ℝ) 1

theorem actual_full_loop_orientation_wind {F:ℂ→ℂ}
    (hF:NoWanderingDomains.SensePreserving F)
    {g:ℝ→ℂ}{x:ℂ}(hG:ContinuousOn g I₁)(hLoop:g 0=g 1)
    (hAvoid:∀t∈I₁,g t≠x):
    wind (F∘g) (F x)=wind g x:=by
  obtain ⟨L,hL,hE,hPer⟩:=actual_homeomorph_log_winding hF
  obtain ⟨l,hl,hle⟩:=exists_log_path hG hAvoid
  obtain ⟨n,hn⟩:=wind_int hG hLoop hAvoid
  let D:ℂ:=2*(Real.pi:ℂ)*I
  let A:ℂ→ℂ:=fun z=>L (x,z)-z
  have hPeriodic:Function.Periodic A D:=by
    intro z
    dsimp[A,D]
    have e:=hPer x z
    linear_combination e
  have hlStep:l 1=l 0+n • D:=by
    have e:=wind_eq hl hle
    rw[hn] at e
    rw[zsmul_eq_mul]
    dsimp[D]
    linear_combination e
  let m:ℝ→ℂ:=fun t=>L (x,l t)
  have hm:ContinuousOn m I₁:=hL.comp_continuousOn (continuousOn_const.prodMk hl)
  have hme(t:ℝ)(ht:t∈I₁):exp (m t)=(F∘g) t-F x:=by
    dsimp[m]
    rw[hE,hle t ht]
    congr 1
    ring
  have hmStep:m 1=m 0+n • D:=by
    have e: A (l 0+n • D)=A (l 0):=hPeriodic.zsmul n (l 0)
    dsimp[A] at e
    rw[←hlStep] at e
    dsimp[m]
    linear_combination e+hlStep
  have hW:=wind_eq hm hme
  have hD:D≠0:=two_pi_I_ne_zero
  apply mul_left_cancel₀ hD
  change D*wind (F∘g) (F x)=D*wind g x
  rw[hn,←show m 1-m 0=D*wind (F∘g) (F x) from hW,hmStep,add_sub_cancel_left,zsmul_eq_mul]
  ring


/-- The ordinary contour θ winding equals physical winding about
ANY chosen actual point of the whole bush. The true proper chart
is extended strictly inside the contour's positive minimum
ordinary radius, not at the compact core. Its QC orientation
gives the same signed integer, including for nonsmooth loops. -/
theorem actual_ordinary_physical_wind_eq {K:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ){x:ℂ}(hx:x∈K)
    {g:ℝ→ℂ}(hG:ContinuousOn g I₁)(hLoop:g 0=g 1)
    (hOut:MapsTo g I₁ Kᶜ):
    wind (θ∘g) 0=wind g x:=by
  have hθc:ContinuousOn (θ∘g) I₁:=E.theta_diff.continuousOn.comp hG hOut
  obtain ⟨t,ht,hMin⟩:=(isCompact_Icc (a:=0) (b:=1)).exists_isMinOn
    ⟨0,by norm_num⟩ hθc.norm
  let ρ:ℝ:=(1+‖θ (g t)‖)/2
  have hθ:1<‖θ (g t)‖:=E.theta_maps (hOut ht)
  have hρ:1<ρ:=by dsimp[ρ];linarith
  have hρM(s:ℝ)(hs:s∈I₁):ρ≤‖θ (g s)‖:=by
    have e:=hMin hs
    change ‖θ (g t)‖≤‖θ (g s)‖ at e
    dsimp[ρ]
    linarith
  obtain ⟨χ,b,hQC,hχ0,hχ,_,_⟩:=actual_calibrated_ordinary_QC_chart E hx hρ (le_rfl:ρ≤ρ)
  have hAvoid:∀s∈I₁,g s≠x:=fun s hs he=>hOut hs (he.symm ▸ hx)
  have hWind:=actual_full_loop_orientation_wind
    (NoWanderingDomains.SensePreserving.of_orientationPreservingHomeo hQC.1)
    hG hLoop hAvoid
  rw[hχ0] at hWind
  have hχc:ContinuousOn (χ∘g) I₁:=χ.continuous.comp_continuousOn hG
  have hχN:∀s∈I₁,(χ∘g) s≠0:=fun s hs he=>hAvoid s hs (χ.injective (he.trans hχ0.symm))
  obtain ⟨L,hL,hLe⟩:=exists_log_path hχc hχN
  have hρ0:0<ρ:=zero_lt_one.trans hρ
  have hExp(s:ℝ)(hs:s∈I₁):exp (L s+(Real.log ρ:ℂ))=(θ∘g) s-0:=by
    rw[exp_add,hLe s hs,←ofReal_exp,Real.exp_log hρ0,sub_zero,sub_zero]
    change χ (g s)*(ρ:ℂ)=θ (g s)
    rw[hχ _ (hOut hs) (hρM s hs),div_mul_cancel₀ _ (ofReal_ne_zero.2 hρ0.ne')]
  have hW:=wind_eq hL hLe
  have hW':=wind_eq (hL.add_const (Real.log ρ:ℂ)) hExp
  have he:wind (θ∘g) 0=wind (χ∘g) 0:=by
    apply mul_left_cancel₀ two_pi_I_ne_zero
    rw[←hW',←hW]
    ring
  exact he.trans hWind



/-- A literal full based Lnd comparison implies equality of the
signed winding about every omitted point; used here only as an
invariant, never as a multipuncture complete class test. -/
theorem actual_full_lnd_wind_eq {O:Set ℂ}{g h:ℝ→ℂ}(S:Lnd O g h)
    (hEnd:g 1∈O)(hLoop:g 0=g 1){x:ℂ}(hx:x∉O):
    wind g x=wind h x:=by
  obtain ⟨A,hAc,hAm,hAe,hAf⟩:=S.full_square hEnd
  let B:ℂ→ℂ:=fun z=>A (z.re,z.im)
  have hB:FreeHtpy O g h:=by
    refine ⟨B,hAc.comp (by fun_prop) (fun z hz=>⟨hz.1,hz.2⟩),
      fun z hz=>hAm ⟨hz.1,hz.2⟩,?_,?_,?_⟩
    · intro t ht
      simpa[B] using (hAe t ht).1
    · intro t ht
      simpa[B] using (hAe t ht).2
    · intro t ht
      simpa[B] using ((hAf t ht).1.trans (hLoop.trans (hAf t ht).2.symm)).symm
  exact hB.wind_eq hx

/-- A single calibrated orientation-preserving F matching the
actual paired class also matches their ordinary signed integers,
when the two actual full bush coordinates and their corresponding
interior points are used. This is enough for one-bush reflection
after the actual native stem has been matched. -/
theorem actual_paired_ordinary_signed_turn_eq
    {K K' O':Set ℂ}{φ θ φ' θ' F:ℂ→ℂ}
    (E:ExteriorPair K φ θ)(E':ExteriorPair K' φ' θ')
    (hF:NoWanderingDomains.SensePreserving F)
    {x:ℂ}(hx:x∈K)(hx':F x∈K')(hOff:F x∉O')
    {a a':ℂ}{g h:ℝ→ℂ}
    (G:FullPath Kᶜ a a g)(H:FullPath (K'ᶜ∩O') a' a' h)
    (S:Lnd O' (F∘g) h)(hEnd:(F∘g) 1∈O'):
    wind (θ∘g) 0=wind (θ'∘h) 0:=by
  have hG0:g 0=g 1:=G.2.2.1.trans G.2.2.2.symm
  have hH0:h 0=h 1:=H.2.2.1.trans H.2.2.2.symm
  have hAvoid:∀t∈I₁,g t≠x:=fun t ht he=>G.2.1 ht (he.symm ▸ hx)
  calc
    wind (θ∘g) 0=wind g x:=actual_ordinary_physical_wind_eq E hx G.1 hG0 G.2.1
    _=wind (F∘g) (F x):=(actual_full_loop_orientation_wind hF G.1 hG0 hAvoid).symm
    _=wind h (F x):=actual_full_lnd_wind_eq S hEnd (congrArg F hG0) hOff
    _=wind (θ'∘h) 0:=(actual_ordinary_physical_wind_eq E' hx' H.1 hH0
      (fun t ht=>(H.2.1 ht).1)).symm


end GeneralMultibrot.ActualNormalizedFilledEnd
