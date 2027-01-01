/-
General actual hybrid return conjugacy preserves the entire class of
all-repelling infinite-critical-orbit connected polynomials. This is
needed for each genuine repeated satellite straightening.
-/
module
public import GeneralMultibrot.ActualHybridRepellingTransfer
public import GeneralMultibrot.RepellingLandingMotion

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.RepellingMovingInverse
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
set_option maxHeartbeats 2500000

/-- True open-chart dynamical conjugacy of arbitrary actual returns
preserves repelling multipliers, by uniform contraction of inverse
iterates on a topological model neighborhood and actual Schwarz. -/
theorem actual_repelling_iterate_transfers_open_conjugacy {d n m:ℕ} {c a b:ℂ}
    (hFix:orbitPoint d c b n=b) (hRep:1<‖cycleMultiplier d c b n‖)
    {J:ℂ→ℂ} {V V0:Set ℂ} (hVo:IsOpen V) (hV0o:IsOpen V0) (hb:b∈V0) (hV0V:V0⊆V)
    (hJc:ContinuousOn J V) (hOpen:∀W:Set ℂ,IsOpen W→W⊆V→IsOpen (J '' W))
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=((criticalIter d a)^[m]) (J z))
    (hNoncrit:cycleMultiplier d a (J b) m≠0) :
    1<‖cycleMultiplier d a (J b) m‖ := by
  let F:=(criticalIter d c)^[n]
  let f:=((criticalIter d a)^[m])
  let y:=J b
  let lam:=cycleMultiplier d a y m
  have hlam:lam≠0 := hNoncrit
  have hfb:f y=y := by
    change (criticalIter d a)^[m] (J b)=J b
    rw [←hConj b hb]
    change J (orbitPoint d c b n)=J b
    rw [hFix]
  have hfa:AnalyticAt ℂ f y := (LittleCycleDynamics.iterate_holo d a m).analyticAt y
  have hdf:HasDerivAt f lam y := hasDerivAt_orbitPoint d a y m
  have hDer0:deriv f y≠0 := by rw [hdf.deriv];exact hlam
  let k:=hfa.hasStrictDerivAt.localInverse f (deriv f y) y hDer0
  have hkA:AnalyticAt ℂ k y := by
    rw [←hfb]
    exact hfa.analyticAt_localInverse hDer0
  have hkLeft:∀ᶠ w in 𝓝 y,k (f w)=w := hfa.hasStrictDerivAt.eventually_left_inverse hDer0
  have hkfix:k y=y := by have h:=hkLeft.self_of_nhds; rwa [hfb] at h
  have hkd:HasDerivAt k (lam⁻¹) y := by
    have hh : HasDerivAt k (deriv f y)⁻¹ (f y) := (hfa.hasStrictDerivAt.to_localInverse hDer0).hasDerivAt
    rw [hfb] at hh
    have he:(deriv f y)⁻¹=lam⁻¹ := congrArg Inv.inv hdf.deriv
    exact he ▸ hh
  have hJat:ContinuousAt J b := hJc.continuousAt (hVo.mem_nhds (hV0V hb))
  have hEv0:∀ᶠ z in 𝓝 b,z∈V0 := hV0o.mem_nhds hb
  have hevt:∀ᶠ z in 𝓝 b,z∈V0 ∧ AnalyticAt ℂ k (J z) ∧ k (f (J z))=J z :=
    hEv0.and (hJat.tendsto.eventually (hkA.eventually_analyticAt.and hkLeft))
  obtain ⟨ε,hε,hεB⟩:=Metric.mem_nhds_iff.1 hevt
  obtain ⟨ψ,g0,η,hη,r,hr,L,hL,hrε,hψ,_,_,_,_,hInv,_⟩:=exists_repelling_moving_inverse hFix hRep hε
  let g:ℂ→ℂ:=fun z=>g0 (c,z)
  have hL0:0<L := zero_lt_one.trans hL
  have hGInv (z:ℂ) (hz:z∈closedBall b r):F (g z)=z ∧ ‖g z-b‖≤‖z-b‖/L := by
    have hz':z∈closedBall (ψ c) r := by rw [hψ];exact hz
    have hh:=hInv c (mem_ball_self hη) z hz'
    rw [hψ] at hh
    exact hh
  let U:=ball b r
  let O:=J '' U
  have hUsub:U⊆V0 := fun z hz=>(hεB (ball_subset_ball hrε.le hz)).1
  have hOo:IsOpen O := hOpen _ isOpen_ball (hUsub.trans hV0V)
  have hyO:y∈O := mem_image_of_mem J (mem_ball_self hr)
  have hGMap:MapsTo g U U := by
    intro z hz
    have hbound:‖z-b‖<r := by simpa only [U,mem_ball,dist_eq_norm] using hz
    have h:= (hGInv z (ball_subset_closedBall hz)).2
    have he:‖g z-b‖<r := h.trans_lt ((div_lt_div_of_pos_right hbound hL0).trans (div_lt_self hr hL))
    simpa only [U,mem_ball,dist_eq_norm] using he
  have hkMapEq:∀z∈U,k (J z)=J (g z) := by
    intro z hz
    have hgz:=hGMap hz
    have hh:=(hεB (ball_subset_ball hrε.le hgz)).2.2
    change k (((criticalIter d a)^[m]) (J (g z)))=J (g z) at hh
    rw [←hConj _ (hUsub hgz)] at hh
    change k (J (F (g z)))=J (g z) at hh
    rw [(hGInv z (ball_subset_closedBall hz)).1] at hh
    exact hh
  have hkMap:MapsTo k O O := by
    rintro w ⟨z,hz,rfl⟩
    rw [hkMapEq z hz]
    exact mem_image_of_mem J (hGMap hz)
  have hkHolo:DifferentiableOn ℂ k O := by
    rintro w ⟨z,hz,rfl⟩
    exact (hεB (ball_subset_ball hrε.le hz)).2.1.differentiableAt.differentiableWithinAt
  have hkIterHolo:∀j:ℕ,DifferentiableOn ℂ (k^[j]) O := by
    intro j
    induction j with
    | zero=>exact differentiableOn_id
    | succ j ih=>rw [Function.iterate_succ'];exact hkHolo.comp ih (hkMap.iterate j)
  have hGnear:∀j:ℕ,∀z∈U,‖g^[j] z-b‖≤r/L^j := by
    intro j
    induction j with
    | zero=>intro z hz;simpa only [Function.iterate_zero,id_eq,pow_zero,div_one,←dist_eq_norm] using (mem_ball.1 hz).le
    | succ j ih=>
      intro z hz
      rw [Function.iterate_succ_apply']
      have h:= (hGInv (g^[j] z) (ball_subset_closedBall (hGMap.iterate j hz))).2
      exact h.trans (by rw [pow_succ,←div_div];exact div_le_div_of_nonneg_right (ih z hz) hL0.le)
  have hkIter:∀j:ℕ,∀z∈U,k^[j] (J z)=J (g^[j] z) := by
    intro j
    induction j with
    | zero=>intros;rfl
    | succ j ih=>intro z hz;rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih z hz,hkMapEq _ (hGMap.iterate j hz)]
  obtain ⟨ρ,hρ,hρO⟩:=Metric.mem_nhds_iff.1 (hOo.mem_nhds hyO)
  obtain ⟨δ,hδ,hδJ⟩:=Metric.mem_nhds_iff.1 (hJat.tendsto.eventually (ball_mem_nhds y (half_pos hρ)))
  obtain ⟨j,hj⟩:=((tendsto_pow_atTop_atTop_of_one_lt hL).eventually_gt_atTop (r/δ)).exists
  have hsmall:r/L^j<δ := by
    have hh:=(div_lt_iff₀ hδ).1 hj
    exact (div_lt_iff₀ (pow_pos hL0 _)).2 (by linarith)
  have hkIterFix:k^[j] y=y := Function.iterate_fixed hkfix j
  have hImg:MapsTo (k^[j]) (ball y ρ) (closedBall ((k^[j]) y) (ρ/2)) := by
    intro w hw
    obtain ⟨z,hz,rfl⟩:=hρO hw
    rw [hkIterFix,hkIter j z hz]
    apply ball_subset_closedBall
    apply hδJ
    have he:= (hGnear j z hz).trans_lt hsmall
    simpa only [U,mem_ball,dist_eq_norm] using he
  have hDerBound:=Complex.norm_deriv_le_div_of_mapsTo_ball ((hkIterHolo j).mono hρO) hImg hρ
  have hkDer:∀m:ℕ,HasDerivAt (k^[m]) ((lam⁻¹)^m) y := by
    intro m
    induction m with
    | zero=>simpa using hasDerivAt_id y
    | succ m ih=>
      have he:k^[m] y=y := Function.iterate_fixed hkfix m
      have hkd' : HasDerivAt k (lam⁻¹) ((k^[m]) y) := he.symm ▸ hkd
      have hh:=hkd'.comp y ih
      rw [Function.iterate_succ',pow_succ']
      exact hh
  have hB:‖lam⁻¹‖^j≤1/2 := by
    rw [(hkDer j).deriv,norm_pow] at hDerBound
    have he:ρ/2/ρ=1/2 := by field_simp
    rwa [he] at hDerBound
  by_contra! h
  have hNormPos:0<‖lam‖ := norm_pos_iff.2 hlam
  have hInv:1≤‖lam⁻¹‖ := by rw [norm_inv];exact (one_le_inv₀ hNormPos).2 h
  have he:=one_le_pow₀ hInv (n:=j)
  linarith


/-- Any actual open straightening chart of a trapped critical little
return of a repelling infinite-orbit polynomial preserves the entire
RepellingInfinite class. No independent model hyperbolicity or
noncriticality premise is needed. -/
theorem actual_straightened_parameter_repellingInfinite {d n:ℕ} (hd:2≤d) (hn:0<n)
    {c a:ℂ} (hc:c∈RepellingInfinite d) (ha:a∈multibrotSet d) (L:LittleReturn d c n)
    {J:ℂ→ℂ} {V0:Set ℂ} (h0:(0:ℂ)∈littleFill L) (hJ0:J 0=0)
    (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    (hOpen:∀W:Set ℂ,IsOpen W→W⊆L.V→IsOpen (J '' W)):
    a∈RepellingInfinite d:=by
  let F:=(criticalIter d c)^[n]
  let g:=criticalIter d a
  let K:=littleFill L
  have hUV:L.U⊆L.V:=subset_closure.trans L.closureIn
  have hKVL:K⊆L.V:=(littleFill_subset_U L).trans hUV
  have hInv:MapsTo F K K:=fun z hz=>littleFill_return_invariant L hz
  have hKConn(z:ℂ)(hz:z∈K)(j:ℕ):J (F^[j] z)=g^[j] (J z):=by
    induction j with
    | zero=>rfl
    | succ j ih=>rw [iterate_succ_apply',iterate_succ_apply',hConj _ (hKV (hInv.iterate j hz)),ih]
  have hCrit(j:ℕ):criticalOrbit d a j=J (F^[j] 0):=by
    have he:=hKConn 0 h0 j
    rw [hJ0] at he
    exact he.symm
  have hAinj:Injective (criticalOrbit d a):=by
    intro i j he
    rw [hCrit i,hCrit j] at he
    have h:=hJi (hKVL (hInv.iterate i h0)) (hKVL (hInv.iterate j h0)) he
    have h1:criticalOrbit d c (n*i)=criticalOrbit d c (n*j):=by
      change ((criticalIter d c)^[n*i]) 0=((criticalIter d c)^[n*j]) 0
      rw [iterate_mul,iterate_mul]
      exact h
    exact Nat.eq_of_mul_eq_mul_left hn (hc.2.2 h1)
  refine ⟨ha,?_,hAinj⟩
  intro z m hz
  have hm:=hz.1
  have hzFix:g^[m] z=z:=hz.2
  have hzK:z∈filledJuliaSet d a:=by
    apply (mem_filledJuliaSet_iff_green hd).2
    have he:=greenPotential_iterate d hd a z m
    rw [show ((criticalIter d a)^[m]) z=z from hzFix] at he
    by_contra hne
    have hPos:0<greenPotential d a z:=lt_of_le_of_ne (greenPotential_nonneg d hd a z) (Ne.symm hne)
    have hD:1<(d:ℝ)^m:=one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hm.ne'
    exact (mul_lt_mul_of_pos_right hD hPos).ne (by simpa using he)
  obtain ⟨b,hb,hJb⟩:=show z∈J '' K from hImg.symm ▸ hzK
  have hbRet:F^[m] b=b:=by
    have he:=hKConn b hb m
    rw [hJb,hzFix] at he
    exact hJi (hKVL (hInv.iterate m hb)) (hKVL hb) (he.trans hJb.symm)
  have hbFix:orbitPoint d c b (n*m)=b:=by
    change ((criticalIter d c)^[n*m]) b=b
    rw [iterate_mul]
    exact hbRet
  have hbRep:=hc.2.1 b (n*m) ⟨Nat.mul_pos hn hm,hbFix⟩
  have hNoncrit:cycleMultiplier d a z m≠0:=by
    intro h
    obtain ⟨i,hi,he⟩:=(cycleMultiplier_eq_zero_iff hd _ _ _).1 h
    have hI:g^[i] z=0:=he
    have hC:criticalOrbit d a m=criticalOrbit d a 0:=by
      change g^[m] 0=0
      calc
        g^[m] 0=g^[m] (g^[i] z):=by rw [hI]
        _=g^[i] (g^[m] z):=by rw [←iterate_add_apply,add_comm,iterate_add_apply]
        _=0:=by rw [hzFix,hI]
    exact hm.ne' (hAinj hC)
  let V1:Set ℂ:=V0∩⋂i∈Finset.range m,(F^[i]) ⁻¹' V0
  have hV1o:IsOpen V1:=hVo.inter (isOpen_biInter_finset fun i hi=>hVo.preimage ((return_continuous d c n).iterate i))
  have hV1V:V1⊆L.V:=inter_subset_left.trans (hVU.trans hUV)
  have hb1:b∈V1:=⟨hKV hb,mem_iInter₂.mpr (fun i hi=>hKV (hInv.iterate i hb))⟩
  have hIterC(w:ℂ)(hw:w∈V1)(i:ℕ)(hi:i≤m):J (F^[i] w)=g^[i] (J w):=by
    induction i with
    | zero=>rfl
    | succ k ih=>
      have hk:k<m:=by omega
      have hW:F^[k] w∈V0:=mem_iInter₂.mp hw.2 k (Finset.mem_range.mpr hk)
      rw [iterate_succ_apply',iterate_succ_apply',hConj _ hW,ih (by omega)]
  have hConjM(w:ℂ)(hw:w∈V1):J ((criticalIter d c)^[n*m] w)=(g^[m]) (J w):=by
    rw [iterate_mul]
    exact hIterC w hw m le_rfl
  have hRep:=actual_repelling_iterate_transfers_open_conjugacy (m:=m) hbFix hbRep L.Vopen hV1o hb1 hV1V hJc hOpen hConjM (hJb.symm ▸ hNoncrit)
  rwa [hJb] at hRep

/-- Actual straightening of a true trapped unicritical return from an
all-repelling infinite-orbit parameter produces an actual model in
the same class, with its genuine open conjugacy and full filled image. -/
theorem actual_repellingInfinite_little_return_straightens {d n:ℕ} (hd:2≤d) (hn:0<n)
    {c:ℂ} (hc:c∈RepellingInfinite d) (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀ z∈L.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L):
    ∃a:ℂ,a∈RepellingInfinite d∧∃J:ℂ→ℂ,∃V0:Set ℂ,
      J 0=0∧ContinuousOn J L.V∧InjOn J L.V∧
      IsOpen V0∧littleFill L⊆V0∧V0⊆L.U∧
      (∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))∧
      J '' littleFill L=filledJuliaSet d a∧
      (∀W:Set ℂ,IsOpen W→W⊆L.V→IsOpen (J '' W)):=by
  obtain ⟨a,χ,ha,hχ0,J,V0,hJc,hJi,hVo,hKV,hVU,hConj,hχ,hAE,hOpen,hJV,hFactor⟩:=
    ActualLittleReturnStraightening.actual_little_return_straightening_open hd hn L hU hVc hVb hVf hSkip h0
  have hJ0:J 0=0:=(hχ ⟨0,h0⟩).symm.trans hχ0
  have hImg:J '' littleFill L=filledJuliaSet d a:=by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (hχ ⟨z,hz⟩) ▸ (χ ⟨z,hz⟩).2
    · intro hw
      let z:=χ.symm ⟨w,hw⟩
      refine ⟨z,z.2,?_⟩
      rw [←hχ z]
      exact congrArg Subtype.val (χ.apply_symm_apply ⟨w,hw⟩)
  exact ⟨a,actual_straightened_parameter_repellingInfinite hd hn hc ha L h0 hJ0 hJc hJi hVo hKV hVU hConj hImg hOpen,
    J,V0,hJ0,hJc,hJi,hVo,hKV,hVU,hConj,hImg,hOpen⟩

end GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
