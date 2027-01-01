/- The whole ordinary circle homeomorphism has a genuine continuous
logarithmic coordinate on the closed exterior half-plane. Its
deck translation is exactly +2πi, from the nonzero physical slope
at infinity, not assumed orientation. The same logarithm serves
every real mark and every ordinary lower collar approach. -/
module
public import GeneralMultibrot.ActualALHybridCircleExtension
public import GeneralMultibrot.CanonicalWinding
public import GeneralMultibrot.UnboundedPLYLinearize
public import GeneralMultibrot.RigidityGlobalTransfer

@[expose] public section
open Set Filter Topology Complex Function Metric Bornology
open scoped Real
open GeneralMultibrot.ExteriorWinding (exterior inverse_exterior_normalization)
open GeneralMultibrot.ActualALHybridCircleExtension GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.UnboundedPLYLin
open GeneralMultibrot.RigidityGlobalTransfer
noncomputable section
namespace GeneralMultibrot.ActualALClosedExteriorLogDeck
set_option maxHeartbeats 2600000

theorem actual_closed_exterior_log_deck {G G':ℂ→ℂ}
    (C:OrdinaryCircleTransport G G')(hGc:ContinuousOn G exterior)(hG:MapsTo G exterior exterior)
    {a:ℂ}(ha:a≠0)(hNorm:Tendsto (fun z:ℂ=>G z/z) (cobounded ℂ) (𝓝 a)):
    ∃L:ℂ→ℂ,Continuous L∧
      (∀z:ℂ,0<z.re→exp (L z)=G (exp z))∧
      (∀y:ℝ,exp (L ((y:ℂ)*I))=C.b (exp ((y:ℂ)*I))∧(L ((y:ℂ)*I)).re=0)∧
      ∀z:ℂ,L (z+2*Real.pi*I)=L z+2*Real.pi*I:=by
  let D:={z:ℂ|1≤‖z‖}
  let F:=extendFrom exterior G
  have hDCl:D⊆closure exterior:=by
    intro z hz
    rcases lt_or_eq_of_le (show 1≤‖z‖ from hz) with he|he
    · exact subset_closure he
    · exact circle_in_closure_exterior he.symm
  have hFc:ContinuousOn F D:=continuousOn_extendFrom hDCl (fun z hz=>by
    rcases lt_or_eq_of_le (show 1≤‖z‖ from hz) with h|h
    · exact ⟨G z,(hGc z h).tendsto⟩
    · exact ⟨C.b z,C.lim z h.symm⟩)
  have hFG:EqOn F G exterior:=extendFrom_extends hGc
  have hFb(z:ℂ)(hz:‖z‖=1):F z=C.b z:=extendFrom_eq (circle_in_closure_exterior hz) (C.lim z hz)
  have hFpos(z:ℂ)(hz:z∈D):F z≠0:=by
    rcases lt_or_eq_of_le (show 1≤‖z‖ from hz) with h|h
    · rw[hFG h];exact norm_ne_zero_iff.mp ((zero_lt_one.trans (hG h)).ne')
    · rw[hFb z h.symm];exact norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp (C.maps (mem_sphere_zero_iff_norm.mpr h.symm))).trans_ne one_ne_zero)
  let cl:ℂ→ℂ:=fun z=>(max 0 z.re:ℝ)+(z.im:ℂ)*I
  let W:ℂ→ℂ:=F∘exp∘cl
  have hCl:Continuous cl:=by unfold cl;fun_prop
  have hWm(z:ℂ):exp (cl z)∈D:=by
    change 1≤‖exp (cl z)‖
    rw[norm_exp];exact Real.one_le_exp_iff.mpr (by simp[cl])
  have hWc:Continuous W:=hFc.comp_continuous (continuous_exp.comp hCl) hWm
  have hWne(z:ℂ):W z≠0:=hFpos _ (hWm z)
  have hSC:IsSimplyConnected (univ:Set ℂ):=by
    haveI:ContractibleSpace (univ:Set ℂ):=convex_univ.contractibleSpace univ_nonempty
    unfold IsSimplyConnected;infer_instance
  obtain ⟨L,hLc,hLe⟩:=Complex.exists_continuousOn_eqOn_exp_comp hSC isOpen_univ (g:=W) hWc.continuousOn
    (by rintro ⟨z,_,hz⟩;exact hWne z hz)
  have hL:Continuous L:=continuousOn_univ.mp hLc
  have hLE(z:ℂ):exp (L z)=W z:=hLe (mem_univ z)
  have hEZ(z:ℂ)(hz:0≤z.re):cl z=z:=by apply Complex.ext <;> simp[cl,max_eq_right hz]
  have hGz(z:ℂ)(hz:0<z.re):exp (L z)=G (exp z):=by
    rw[hLE];change F (exp (cl z))=G (exp z);rw[hEZ _ hz.le,hFG]
    change 1<‖exp z‖;rw[norm_exp];exact Real.one_lt_exp_iff.mpr hz
  have hAxis(y:ℝ):exp (L ((y:ℂ)*I))=C.b (exp ((y:ℂ)*I))∧(L ((y:ℂ)*I)).re=0:=by
    let z:ℂ:=(y:ℂ)*I
    have hz:z.re=0:=by simp[z]
    have hNormz:‖exp z‖=1:=by rw[norm_exp,hz,Real.exp_zero]
    have he:exp (L z)=C.b (exp z):=by rw[hLE];change F (exp (cl z))=C.b (exp z);rw[hEZ _ hz.symm.le,hFb _ hNormz]
    have hn:‖C.b (exp z)‖=1:=mem_sphere_zero_iff_norm.mp (C.maps (mem_sphere_zero_iff_norm.mpr hNormz))
    have hN:Real.exp ((L z).re)=1:=by rw[←norm_exp,he,hn]
    exact ⟨he,by simpa only[Real.exp_eq_one_iff] using hN⟩
  let deck:ℂ:=2*Real.pi*I
  have hWper(z:ℂ):W (z+deck)=W z:=by
    have hClEq:cl (z+deck)=cl z+deck:=by
      apply Complex.ext <;> simp[cl,deck,mul_re,mul_im] <;> ring
    change F (exp (cl (z+deck)))=F (exp (cl z))
    rw[hClEq,exp_add,show exp deck=1 from exp_two_pi_mul_I,mul_one]
  -- Pin one genuine large-radius turn where the quotient is in a disk
  -- avoiding zero. The continuous logarithm of that small quotient has
  -- zero deck change; hence the original logarithm gains exactly 2πi.
  have hTail:∀ᶠ w:ℂ in cobounded ℂ,G w/w∈ball a (‖a‖/2):=
    hNorm.eventually (ball_mem_nhds a (half_pos (norm_pos_iff.mpr ha)))
  obtain ⟨R,hR,hRtail⟩:=(hasBasis_cobounded_norm (E:=ℂ)).eventually_iff.mp hTail
  let r:=max R 0+1
  have hr:0<r:=by positivity
  have hRe:R<Real.exp r:=by
    linarith [Real.add_one_le_exp r,le_max_left R (0:ℝ)]
  let z₀:ℂ:=r
  let path:ℝ→ℂ:=fun t=>z₀+(t:ℂ)*deck
  let Q:ℝ→ℂ:=fun t=>G (exp (path t))/exp (path t)
  have hp(t:ℝ):(path t).re=r:=by simp[path,z₀,deck,mul_re,mul_im]
  have hQE(t:ℝ):exp (path t)∈exterior:=by
    change 1<‖exp (path t)‖;rw[norm_exp,hp];exact Real.one_lt_exp_iff.mpr hr
  have hQm(t:ℝ):Q t∈ball a (‖a‖/2):=hRtail (by change R≤‖exp (path t)‖;rw[norm_exp,hp];exact hRe.le)
  obtain ⟨M,hMd,hMe⟩:=exists_log isOpen_ball (convex_ball a _) ⟨a,mem_ball_self (half_pos (norm_pos_iff.mpr ha))⟩
    (f:=id) differentiableOn_id (fun z hz h0=>by
      have hz0:z=0:=h0
      have hh:‖a‖<‖a‖/2:=by simpa [hz0,mem_ball,dist_eq_norm,norm_neg] using hz
      linarith [norm_pos_iff.mpr ha])
  let N:ℝ→ℂ:=fun t=>L (path t)-path t
  have hNc:Continuous N:=hL.comp (by unfold path;fun_prop) |>.sub (by unfold path;fun_prop)
  have hQc:Continuous Q:=by
    have he:Continuous (fun t:ℝ=>exp (path t)):=by unfold path;fun_prop
    exact (hGc.comp_continuous he hQE).div he (fun _=>exp_ne_zero _)
  have hLog:∀t∈(univ:Set ℝ),exp (N t)=exp (M (Q t)):=by
    intro t ht;rw[hMe _ (hQm t),show exp (N t)=exp (L (path t))/exp (path t) by dsimp[N];rw[exp_sub],hGz _ ((hp t).symm ▸ hr)]
    rfl
  have hEq:=log_unique (S:=(univ:Set ℝ)) isPreconnected_univ hNc.continuousOn
    (hMd.continuousOn.comp hQc.continuousOn (fun t _=>hQm t)) hLog (mem_univ (0:ℝ)) (mem_univ (1:ℝ))
  have hQeq:Q 1=Q 0:=by
    have he:exp (path 1)=exp (path 0):=by simp[path,exp_add,deck,exp_two_pi_mul_I]
    simp[Q,he]
  change N 1-N 0=M (Q 1)-M (Q 0) at hEq
  rw[hQeq,sub_self] at hEq
  have hPin:L (z₀+deck)=L z₀+deck:=by
    have he:N 1=N 0:=sub_eq_zero.mp hEq
    simp[N,path] at he
    linear_combination he
  refine ⟨L,hL,hGz,hAxis,fun z=>?_⟩
  have hEqual:=log_unique (S:=(univ:Set ℂ)) isPreconnected_univ
    (hL.comp (by fun_prop : Continuous (fun w:ℂ=>w+deck))).continuousOn
    (hL.add (continuous_const : Continuous (fun _ :ℂ=>deck))).continuousOn
    (fun w _=>by
      change exp (L (w+deck))=exp (L w+deck)
      rw[exp_add,hLE,hLE,hWper,show exp deck=1 from exp_two_pi_mul_I,mul_one])
    (mem_univ z₀) (mem_univ z)
  change L (z+deck)-L (z₀+deck)=(L z+deck)-(L z₀+deck) at hEqual
  change L (z+deck)=L z+deck
  rw[hPin] at hEqual
  linear_combination hEqual

/-- Direct actual normalization of the ordinary exterior map of the
globally normalized hybrid chart, from both genuine exterior slopes. -/
theorem actual_hybrid_exterior_normalization {K L:Set ℂ}{φ θ ψ ξ:ℂ→ℂ}
    (A:ExteriorPair K φ θ)(B:ExteriorPair L ψ ξ)(hL:IsCompact L)
    {J:ℂ≃ₜℂ}{α:ℂ}(hα:α≠0)
    (hJ:Tendsto (fun z:ℂ=>J z/z) (cobounded ℂ) (𝓝 α)):
    ∃a:ℂ,a≠0∧Tendsto (fun z:ℂ=>(ξ∘J∘φ) z/z) (cobounded ℂ) (𝓝 a):=by
  obtain ⟨u,hu,hU⟩:=A.phi_norm
  obtain ⟨v,hv,hV⟩:=B.phi_norm
  have hInv:∀ᶠ z in cobounded ℂ,ψ (ξ z)=z:=by
    obtain ⟨R,hR⟩:=hL.isBounded.subset_ball (0:ℂ)
    have hTail:∀ᶠ z:ℂ in cobounded ℂ,R≤‖z‖:=(hasBasis_cobounded_norm (E:=ℂ)).eventually_iff.mpr
      ⟨R,trivial,fun z hz=>hz⟩
    filter_upwards [hTail] with z hz
    exact B.right z (fun he=>not_lt_of_ge hz (mem_ball_zero_iff.mp (hR he)))
  have hξ:=inverse_exterior_normalization hv hV B.theta_far hInv
  have hJφ:Tendsto (J∘φ) (cobounded ℂ) (cobounded ℂ):=(tendsto_homeomorph_cobounded J).comp A.phi_far
  refine ⟨v⁻¹*α*u,mul_ne_zero (mul_ne_zero (inv_ne_zero hv) hα) hu,?_⟩
  have ht:=((hξ.comp hJφ).mul (hJ.comp A.phi_far)).mul hU
  apply ht.congr'
  filter_upwards [A.phi_far.eventually eventually_ne_zero_cobounded,hJφ.eventually eventually_ne_zero_cobounded,eventually_ne_zero_cobounded] with z hz hw hz0
  change (ξ (J (φ z))/J (φ z))*(J (φ z)/φ z)*(φ z/z)=(ξ (J (φ z)))/z
  field_simp[hz,show J (φ z)≠0 from hw,hz0]

end GeneralMultibrot.ActualALClosedExteriorLogDeck
