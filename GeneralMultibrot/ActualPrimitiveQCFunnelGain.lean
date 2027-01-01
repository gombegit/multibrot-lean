/- Reconstructed degree-general strict harmonic slope loss for the
holomorphic factor of a near-conformal marked strip pullback. The
actual near-conformal coordinate correction remains separate. -/
module
public import GeneralMultibrot.ActualPrimitiveStripGain
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ActualPrimitiveStripGain
namespace GeneralMultibrot.ActualPrimitiveQCFunnelGain
set_option maxHeartbeats 2700000

theorem actual_strict_end_slope {G:ℂ→ℂ}{m a x₀:ℝ}
    (H:EndMap G m)(ha:1<a)(hx:0<x₀)(hm:4*x₀≤m)
    (hTop:∀z∈verticalStrip m,(G z).re<a*m)
    {z:ℂ}(hz0:0<z.re)(hz1:z.re≤x₀):
    (G z).re≤(a-(a-1)*Real.exp (-(2/x₀))/2)*z.re:=by
  have hm0:0<m:=by linarith
  let q:=Real.exp (-(2/x₀))
  have hq:0<q:=Real.exp_pos _
  have hq1:q≤1:=Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity))
  let b:=a+(a-1)*q/4
  have hba:a<b:=by dsimp[b];nlinarith
  have hb1:0<b-1:=by linarith
  have hb:0<b:=by linarith
  let D:ℂ→ℂ:=fun w=>((b:ℂ)*w-G w)/((b-1:ℝ):ℂ)
  have hRe(w:ℂ):(D w).re=(b*w.re-(G w).re)/(b-1):=by
    dsimp only[D];rw[Complex.div_ofReal_re,Complex.sub_re];simp[Complex.mul_re]
  have hLinear(w:ℂ)(hw:w∈verticalStrip m):(G w).re≤a*w.re:=by
    have h:=end_linear_upper H hTop hw
    rwa[mul_div_cancel_right₀ _ hm0.ne'] at h
  have hD:EndMap D m:=by
    refine ⟨((differentiableOn_id.const_mul _).sub H.diff).div_const _,?_,?_,?_⟩
    · intro w hw n
      dsimp[D];rw[H.deck w hw n]
      push_cast
      field_simp [show (b:ℂ)-1≠0 by exact_mod_cast hb1.ne']
      ring
    · intro w hw
      rw[hRe]
      exact div_pos (by nlinarith[hLinear w hw,mul_pos (sub_pos.mpr hba) hw.1]) hb1
    · intro ε hε
      refine ⟨ε*(b-1)/b,by positivity,?_⟩
      intro w hw hbelow
      rw[hRe,div_lt_iff₀ hb1]
      rw[lt_div_iff₀ hb] at hbelow
      nlinarith[H.pos w hw]
  have hH:q*z.re≤(D z).re:=(end_harnack hD hx hm hz0 hz1).1
  rw[hRe,le_div_iff₀ hb1] at hH
  have hC:b-(b-1)*q≤a-(a-1)*q/2:=by
    dsimp[b]
    nlinarith[mul_nonneg (sub_nonneg.mpr ha.le) (sq_nonneg q)]
  exact (show (G z).re≤(b-(b-1)*q)*z.re by linarith).trans
    (mul_le_mul_of_nonneg_right hC hz0.le)

/-- A true near-conformal inverse strip factor with expansion at most
(1+ε) in the small-height band still has a strict central margin.
The loss is explicit and uniform for h≥ν. No assertion that a
near-conformal factor has this expansion is made in this lemma. -/
theorem actual_primitive_QC_critical_gain {d:ℕ}(hd:2≤d){ν:ℝ}(hν:0<ν):
    ∃s γ ε:ℝ,0<s∧0<γ∧γ<s∧0<ε∧s<ν/8∧
      ∀{h m:ℝ},ν≤h→h/((d:ℝ)*(1+ε))≤m→m≤(1+ε)*h/(d:ℝ)→
      ∀{G:ℂ→ℂ},EndMap G m→(∀z∈verticalStrip m,(G z).re<h)→
      ∀z:ℂ,0<z.re→z.re≤(1+ε)*s/(d:ℝ)→(G z).re≤s-γ:=by
  have dd:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hd2:2≤(d:ℝ):=by exact_mod_cast hd
  let s:=ν/32
  have hs:0<s:=by dsimp[s];positivity
  let x₀:=ν/(8*(d:ℝ))
  have hx:0<x₀:=by positivity
  let q:=Real.exp (-(2/x₀))
  have hq:0<q:=Real.exp_pos _
  have hq1:q≤1:=Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity))
  let ε:=q/128
  have he:0<ε:=by dsimp[ε];positivity
  have he1:ε≤1/128:=by dsimp[ε];linarith
  let γ:=s*q/16
  have hγ:0<γ:=by dsimp[γ];positivity
  have hγs:γ<s:=by
    dsimp[γ]
    have h:=mul_le_mul_of_nonneg_left hq1 hs.le
    linarith
  refine ⟨s,γ,ε,hs,hγ,hγs,he,by dsimp[s];linarith,?_⟩
  intro h m hh hLower hUpper G H hTop z hz0 hz1
  have hlow:0<h/((d:ℝ)*(1+ε)):=div_pos (hν.trans_le hh) (mul_pos dd (by linarith))
  have hm:0<m:=hlow.trans_le hLower
  let a:ℝ:=(d:ℝ)*(1+ε)+ε
  have ha:1<a:=by dsimp[a];nlinarith
  have hTop':∀w∈verticalStrip m,(G w).re<a*m:=by
    intro w hw
    have hm':h≤((d:ℝ)*(1+ε))*m:=(div_le_iff₀ (mul_pos dd (by linarith))).1 hLower |>.trans_eq (mul_comm _ _)
    exact (hTop w hw).trans_le (hm'.trans (by dsimp[a];nlinarith))
  have hm'':4*x₀≤m:=by
    dsimp[x₀]
    have hb:ν/(2*(d:ℝ))≤h/((d:ℝ)*(1+ε)):=by
      apply (div_le_div_iff₀ (by positivity) (mul_pos dd (by linarith))).2
      nlinarith[mul_nonneg (by linarith:0≤1-ε) (hν.le),mul_nonneg (sub_nonneg.mpr hh) dd.le]
    calc 4*(ν/(8*(d:ℝ)))=ν/(2*(d:ℝ)):=by ring
         _≤_:=hb.trans hLower
  have hz':z.re≤x₀:=by
    apply hz1.trans
    dsimp[s,x₀]
    apply (div_le_div_iff₀ dd (by positivity)).2
    nlinarith[mul_nonneg (by linarith:0≤3-ε) (hν.le)]
  have hS:=actual_strict_end_slope H ha hx hm'' hTop' hz0 hz'
  change (G z).re≤(a-(a-1)*q/2)*z.re at hS
  have hCoeff:0≤a-(a-1)*q/2:=by
    have hqL: (a-1)*q≤a-1:=by
      simpa only[mul_one] using mul_le_mul_of_nonneg_left hq1 (show 0≤a-1 by linarith)
    linarith
  have hBound:(G z).re≤(a-(a-1)*q/2)*((1+ε)*s/(d:ℝ)):=
    hS.trans (mul_le_mul_of_nonneg_left hz1 hCoeff)
  have hLin:(a-(a-1)*q/2)*(1+ε)≤(d:ℝ)*(1-q/16):=by
    have hA2:(d:ℝ)≤a:=by dsimp[a];nlinarith
    have hGap:((d:ℝ) /2)≤a-1:=by linarith
    have hLoss:(d:ℝ)*q/4≤(a-1)*q/2:=by nlinarith[mul_le_mul_of_nonneg_right hGap hq.le]
    have hEps:a≤(d:ℝ)*(1+2*ε):=by dsimp[a];nlinarith
    have hEps2: (1+2*ε)*(1+ε)≤1+4*ε:=by nlinarith[mul_nonneg he.le (show 0≤1/2-ε by linarith)]
    have hExp:a*(1+ε)≤(d:ℝ)*(1+4*ε):=by
      calc _≤((d:ℝ)*(1+2*ε))*(1+ε):=mul_le_mul_of_nonneg_right hEps (by linarith)
           _=(d:ℝ)*((1+2*ε)*(1+ε)):=by ring
           _≤_:=mul_le_mul_of_nonneg_left hEps2 dd.le
    have hLoss':(d:ℝ)*q/4≤((a-1)*q/2)*(1+ε):=hLoss.trans (le_mul_of_one_le_right (by positivity) (by linarith))
    have hεq:4*ε=q/32:=by dsimp[ε];ring
    nlinarith[mul_nonneg dd.le hq.le]
  have heq:(a-(a-1)*q/2)*((1+ε)*s/(d:ℝ))=
      ((a-(a-1)*q/2)*(1+ε))*s/(d:ℝ):=by ring
  rw[heq] at hBound
  exact hBound.trans (by
    apply (div_le_iff₀ dd).2
    dsimp[γ]
    nlinarith[mul_le_mul_of_nonneg_right hLin hs.le])

end GeneralMultibrot.ActualPrimitiveQCFunnelGain
