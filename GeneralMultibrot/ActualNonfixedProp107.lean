/- Actual NF version of Proposition 10.7. The genuine physical frame,
finite ray/puncture geometry and simultaneous shortening give the
uniform chain iteration. The center-to-center FIRST length passage
is kept as the sole explicit interface until Stage F is joined. -/
module
public import GeneralMultibrot.UnboundedNonfixedProp95
public import GeneralMultibrot.UnboundedNonfixedLemma111
public import GeneralMultibrot.UnboundedActualLemma94
public import GeneralMultibrot.UnboundedCenterPairRecurrence
public import GeneralMultibrot.ActualFrameFromPhysicalLink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualDelayChain
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualPairPath GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.UnboundedNonfixedPairs GeneralMultibrot.UnboundedNonfixedProp95
open GeneralMultibrot.UnboundedNonfixedLemma111 GeneralMultibrot.UnboundedCenterPairRecurrence
open GeneralMultibrot.UnboundedActualProp95 GeneralMultibrot.UnboundedShorten
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2800000
variable [Deg:CuspDegree]

structure ActualNFProfile (C:ℝ)(Q p:ℕ)(c:ℂ) where
  F:Frame C
  n_eq:F.n=p
  k_le:F.k≤Q
  hc:IsCenter Deg.d c F.n
  G:MarkedPhaseFamily Deg.d F.n c
  T:ℤ→CuspTuple
  hS:(F.S:Set ℂ)=centerMarks Deg.d c
  hw:∀i,F.w i=orbitPoint Deg.d c 0 (idx F.n i)
  hF:∀i,F.F i=G.H (idx F.n i)
  hContact:∀i,F.P i 0∈phaseContacts Deg.d c F.n (idx F.n i)
  hPer:∀i,ExactPeriodicPoint Deg.d c (F.P i 0) F.nm
  hT:∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i)
  hTau:∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i

def ActualNFProfile.Bound {C:ℝ}{Q p:ℕ}{c:ℂ}(P:ActualNFProfile C Q p c)(x K:ℝ):Prop:=
  ∀ (i:ℤ) (α θ:ℝ) (V:ℝ→ℂ),α∈Ioo (-(1/2):ℝ) (1/2)→
    Pair Deg.d P.F.n Deg.hd c P.G (idx P.F.n i) α θ→NF Deg.d α→
    End Deg.d Deg.hd c (P.F.P i) (P.T i).A α θ V→
    PairLen Deg.d P.F.n c P.G (P.F.P i) (P.T i).A α V ((P.F.n:ℝ)*x) K

def ActualNFBound (C:ℝ)(Q p:ℕ)(c:ℂ)(x K:ℝ):Prop:=∀ P:ActualNFProfile C Q p c,P.Bound x K

lemma ActualNFBound.mono {C:ℝ}{Q p:ℕ}{c:ℂ}{x K K':ℝ}(h:ActualNFBound C Q p c x K)(hk:K≤K'):
    ActualNFBound C Q p c x K':=by
  intro P i α θ V hα hp hn he
  exact (h P i α θ V hα hp hn he).mono hk

lemma actual_main_profile_impossible {C:ℝ}{Q:ℕ}(P:ActualNFProfile C Q 1 0):False:=by
  have h:=P.F.n_two
  have he:=P.n_eq
  omega

lemma actual_main_NF_bound (C:ℝ)(Q:ℕ)(x K:ℝ):ActualNFBound C Q 1 0 x K:=
  fun P=>(actual_main_profile_impossible P).elim

lemma actual_NF_bound_gives_initial {C:ℝ}{Q p:ℕ}{c:ℂ}(P:ActualNFProfile C Q p c)
    {L D:ℝ}(h:∀x:ℝ,L^2≤x→ActualNFBound C Q p c x (D*L)):
    InitialLengthNF P.F P.G P.T D L:=by
  intro i α θ V s hα hp hnf he hs
  have hn:0<(P.F.n:ℝ):=by exact_mod_cast P.F.n_pos
  have hx:L^2≤s/(P.F.n:ℝ):=(le_div_iff₀ hn).2 (by linarith [mul_comm (L^2) (P.F.n:ℝ)])
  have hb:=h (s/(P.F.n:ℝ)) hx P i α θ V hα hp hnf he
  rwa [mul_div_cancel₀ _ hn.ne'] at hb

theorem actual_nonfixed_profile_shorten {C:ℝ}(hC:1≤C)
    (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ B D:ℝ,2≤B∧1≤D∧∀ {Q p:ℕ}{c:ℂ},2≤Q→Chain Deg.d Q p c→
      ∀ {K x₁ x₂:ℝ},2≤K→0≤x₁→
      (∀ x:ℝ,x₁≤x→x≤x₂→ActualNFBound C Q p c x K)→
      ∀ x:ℝ,x₁+2*tau B (Real.log (10*(Q:ℝ))) K+1≤x→x≤x₂→
      ActualNFBound C Q p c x (D*(Real.log (10*(Q:ℝ))+Real.sqrt K)):=by
  obtain ⟨B₀,C₁₁,hB₀,hC₁₁,h94⟩:=actual_lemma_9_4 hC E hE
  obtain ⟨B,D₀,hB,hD₀,h95⟩:=actual_nonfixed_prop95 (Deg:=Deg) hC hB₀ hC₁₁
  let D:=max 1 D₀
  have hD:1≤D:=le_max_left _ _
  refine ⟨B,D,hB,hD,?_⟩
  intro Q p c hQ hCh K x₁ x₂ hK hx₁ hBound x hx hx₂ P i α θ V hα hp hnf he
  let L:=Real.log (10*(Q:ℝ))
  let τ:=tau B L K
  have hKQ:(P.F.k:ℝ)≤Q:=by exact_mod_cast P.k_le
  have hLog:Real.log (10*(P.F.k:ℝ))≤L:=Real.log_le_log (by positivity [P.F.k_pos]) (by linarith)
  have hL:0<L:=by
    dsimp [L]
    apply Real.log_pos
    have h:2≤(Q:ℝ):=by exact_mod_cast hQ
    linarith
  have hCh':Chain Deg.d Q P.F.n c:=P.n_eq.symm ▸ hCh
  have h94':Lemma94 P.F P.G P.T B₀ C₁₁ L:=
    h94 P.F c P.hc P.G P.T P.hS P.hw P.hF P.hContact P.hPer P.hT P.hTau Q hQ hCh'
  have hn:0<(P.F.n:ℝ):=by exact_mod_cast P.F.n_pos
  have hs:(P.F.n:ℝ)*x≤(P.F.n:ℝ)*x₂:=mul_le_mul_of_nonneg_left hx₂ hn.le
  have hb(i:ℤ)(a b:ℝ)(L0:ℝ→ℂ)(s:ℝ)(ha:a∈Ioo (-(1/2):ℝ) (1/2))
      (hp:Pair Deg.d P.F.n Deg.hd c P.G (idx P.F.n i) a b)(hnf:NF Deg.d a)
      (he:End Deg.d Deg.hd c (P.F.P i) (P.T i).A a b L0)
      (hs1:(P.F.n:ℝ)*x₁≤s)(hs2:s≤(P.F.n:ℝ)*x₂):
      PairLen Deg.d P.F.n c P.G (P.F.P i) (P.T i).A a L0 s K:=by
    have h1:x₁≤s/(P.F.n:ℝ):=(le_div_iff₀ hn).2 (by linarith [mul_comm x₁ (P.F.n:ℝ)])
    have h2:s/(P.F.n:ℝ)≤x₂:=(div_le_iff₀ hn).2 (by linarith [mul_comm x₂ (P.F.n:ℝ)])
    have ht:=hBound _ h1 h2 P i a b L0 ha hp hnf he
    rwa [mul_div_cancel₀ _ hn.ne'] at ht
  have hh:=h95 P.F c P.hc P.G P.T P.hS P.hT P.hw P.hF P.hTau L hLog h94' K τ hK rfl x₁ x₂ hx₁ hb i hα hp hnf he hs
  have hRes:=hh.2 (mul_le_mul_of_nonneg_left hx hn.le)
  exact hRes.mono (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [Real.sqrt_nonneg K]))

/-- A first physical passage bound, at every depth from the child
threshold up to the target depth, derived by composing B–F.
This is the exact remaining interface, not a substitute for it. -/
def ActualFirstNFPassage (C D C₁₅:ℝ)(Q:ℕ)(L:ℝ):Prop:=
  ∀ {p k:ℕ}{a b:ℂ},Chain Deg.d Q p a→Link Deg.d p k a b→k≤Q→
    (∀ x:ℝ,L^2≤x→ActualNFBound C Q p a x (D*L))→
    ∀ x x':ℝ,L^2≤x→1+L^2/k≤x'→x'≤x→
    ActualNFBound C Q (p*k) b x' (Real.exp (C₁₅*(D+2)*(L+Real.log (2+x))))

theorem actual_nonfixed_prop107_from_first {C C₁₅:ℝ}(hC:1≤C)(hC₁₅:2≤C₁₅)
    (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ D Lmin:ℝ,1≤D∧1≤Lmin∧∀ Q:ℕ,2≤Q→
      let L:=Real.log (10*(Q:ℝ))
      Lmin≤L→ActualFirstNFPassage C D C₁₅ Q L→
      ∀ {p:ℕ}{c:ℂ},Chain Deg.d Q p c→∀ x:ℝ,L^2≤x→ActualNFBound C Q p c x (D*L):=by
  obtain ⟨B,Cs,hB,hCs,hShort⟩:=actual_nonfixed_profile_shorten hC E hE
  let D:=(2*Cs)^4
  have hD:1≤D:=one_le_pow₀ (by linarith)
  let A:=4*(6*B+5)*(C₁₅*(D+2))
  have hA:0≤A:=by dsimp [A];positivity
  obtain ⟨Lmin,hLmin,hSurvive⟩:=survives A hA
  refine ⟨D,Lmin,hD,hLmin,?_⟩
  intro Q hQ L hL hPass p c hChain
  have hL1:1≤L:=hLmin.trans hL
  induction hChain with
  | main hc=>exact fun x hx=>actual_main_NF_bound C Q x (D*L)
  | @sat p k a b hPar hLink hkQ ih=>
    intro x hx
    have hCh:Chain Deg.d Q (p*k) b:=Chain.sat hPar hLink hkQ
    have hk:=hLink.hk
    have hkR:2≤(k:ℝ):=by exact_mod_cast hk
    let P:=C₁₅*(D+2)*(L+Real.log (2+x))
    have hx0:0≤x:=(sq_nonneg _).trans hx
    have hP:0≤P:=by dsimp [P];have hh:0≤Real.log (2+x):=Real.log_nonneg (by linarith);positivity
    let Bd:ℝ→ℝ→Prop:=fun K x₁=>∀ y:ℝ,x₁≤y→y≤x→ActualNFBound C Q (p*k) b y K
    have hFirst:Bd (Real.exp P) (1+L^2/k):=fun y hy hy'=>hPass hPar hLink hkQ ih x y hx hy hy'
    have h01:0≤1+L^2/(k:ℝ):=by positivity
    have h1:1+L^2/(k:ℝ)≤1+L^2/2:=by gcongr
    obtain ⟨m,hm⟩:∃ m:ℕ,P≤(4/3)^m*Real.log 2:=by
      obtain ⟨m,hm⟩:=pow_unbounded_of_one_lt (P/Real.log 2) (show (1:ℝ)<4/3 by norm_num)
      exact ⟨m,by rw [←div_le_iff₀ (Real.log_pos one_lt_two)];exact hm.le⟩
    have hDis:4*(6*B+5)*P=A*(L+Real.log (2+x)):=by dsimp [P,A];ring
    obtain ⟨x₂,_,hx₂,hFinal⟩:=iterate (x:=x) hCs (by linarith [hB]:0≤B) hL1 (Bd:=Bd)
      (fun K x₁ hK h0 hlt h=>hShort hQ hCh hK h0 h)
      (fun K K' x₁ hK h=>fun y hy hy'=>ActualNFBound.mono (h y hy hy') hK) m
      (Real.exp P) (1+L^2/k) (Real.exp_pos _) h01 hFirst
      (by rw [Real.log_exp];exact hm)
      (by rw [Real.log_exp,max_eq_right hP,hDis];linarith [hSurvive L x hL hx])
    rw [Real.log_exp,max_eq_right hP,hDis] at hx₂
    exact hFinal x (by linarith [hSurvive L x hL hx]) le_rfl

end GeneralMultibrot.ActualMotionQuasisymmetry
