/-
Actual degree-d holomorphic primitive funnel gain. Adapted from the
analytic argument of Kurik, MLC/Funnel.lean §6.1–2, pinned source
1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0).
The holomorphic case needs no quasiconformal perturbation assumption.
The critical degree is d, not 2. All estimates are uniform in the
absolute return period.
-/
module
public import GeneralMultibrot.AnalyticStripReflection
public import GeneralMultibrot.UnboundedPLYStripHarnack
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open scoped ComplexConjugate Real
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.AnalyticStripReflectionBound GeneralMultibrot.AnalyticStripReflection
open GeneralMultibrot.UnboundedPLYHarnack
namespace GeneralMultibrot.ActualPrimitiveStripGain
set_option maxHeartbeats 3000000

/-- A genuine marked degree-one holomorphic end inclusion, expressed in
vertical strip coordinates. The outer height is only needed for the
linear upper estimate. -/
structure EndMap (G:ℂ→ℂ)(m:ℝ) : Prop where
  diff : DifferentiableOn ℂ G (verticalStrip m)
  deck : ∀z∈verticalStrip m,∀n:ℤ,G (z+(n:ℂ)*I)=G z+(n:ℂ)*I
  pos : ∀z∈verticalStrip m,0<(G z).re
  low : ∀ε>0,∃δ>0,∀z∈verticalStrip m,z.re<δ→(G z).re<ε

/-- Exact top-to-bottom linear bound from the periodic harmonic maximum
principle. No additional boundary continuity is assumed. -/
theorem end_linear_upper {G:ℂ→ℂ}{m h:ℝ}(H:EndMap G m)
    (hTop:∀z∈verticalStrip m,(G z).re<h){z:ℂ}(hz:z∈verticalStrip m):
    (G z).re≤h/m*z.re:=by
  have hm:0<m:=hz.1.trans hz.2
  have hh:0<h:=(H.pos z hz).trans (hTop z hz)
  have hkey:∀ b:ℝ,z.re<b→b<m→(G z).re*b≤h*z.re:=by
    intro b hb hbm
    have hb0:0<b:=hz.1.trans hb
    let k:=h/b
    have hk:0<k:=div_pos hh hb0
    have hLinear:(G z).re≤k*z.re:=by
      by_contra! hbad
      let ε:=((G z).re-k*z.re)/2
      have hε:0<ε:=by dsimp [ε];linarith
      obtain ⟨δ,hδ,hLow⟩:=H.low ε hε
      let a:=min δ z.re/2
      have ha:0<a:=div_pos (lt_min hδ hz.1) (by norm_num)
      have had:a<δ:=by dsimp [a];linarith [min_le_left δ z.re]
      have haz:a<z.re:=by dsimp [a];linarith [min_le_right δ z.re,hz.1]
      let Q:ℂ→ℂ:=fun v=>G v-(k:ℂ)*v
      have hQ:DifferentiableOn ℂ Q (verticalStrip m):=H.diff.sub (differentiableOn_id.const_mul _)
      have hPer:∀v∈verticalStrip m,∀n:ℤ,(Q (v+(n:ℂ)*I)).re=(Q v).re:=by
        intro v hv n
        simp [Q,H.deck v hv n,Complex.mul_re]
      have hB:∀v:ℂ,v.re=a∨v.re=b→(Q v).re≤ε:=by
        intro v hv
        have he:(Q v).re=(G v).re-k*v.re:=by simp [Q,Complex.mul_re]
        rw [he]
        rcases hv with hv|hv
        · have hvS:v∈verticalStrip m:=⟨by rwa [hv],by rw [hv];linarith⟩
          have ht:=hLow v hvS (by rwa [hv])
          rw [hv]
          linarith [mul_pos hk ha]
        · have hvS:v∈verticalStrip m:=⟨by rwa [hv],by rwa [hv]⟩
          have ht:=hTop v hvS
          rw [hv,show k*b=h from div_mul_cancel₀ _ hb0.ne']
          linarith
      have hbnd:=periodic_real_max ha (haz.trans hb) hbm hQ hPer hB z ⟨haz.le,hb.le⟩
      simp [Q,Complex.mul_re] at hbnd
      dsimp [ε] at hbnd
      linarith
    rw [show k*z.re=h*z.re/b by dsimp [k];ring,le_div_iff₀ hb0] at hLinear
    exact hLinear
  have hLim:Tendsto (fun b:ℝ=>(G z).re*b) (𝓝[<] m) (𝓝 ((G z).re*m)):=
    ((continuous_const.mul continuous_id).tendsto m).mono_left nhdsWithin_le_nhds
  have hgood:(G z).re*m≤h*z.re:=by
    apply le_of_tendsto hLim
    filter_upwards [Ioo_mem_nhdsLT hz.2] with b hb using hkey b hb.1 hb.2
  rw [show h/m*z.re=h*z.re/m by ring,le_div_iff₀ hm]
  exact hgood

/-- True Harnack comparison for a degree-one end map down to its
physical lower ideal boundary. Reflection is derived, not assumed. -/
theorem end_harnack {G:ℂ→ℂ}{m:ℝ}(H:EndMap G m){x₀:ℝ}(hx:0<x₀)(hm:4*x₀≤m)
    {z:ℂ}(hz0:0<z.re)(hz1:z.re≤x₀):
    Real.exp (-(2/x₀))*z.re≤(G z).re ∧ (G z).re≤Real.exp (2/x₀)*z.re:=by
  have hm0:0<m:=by linarith
  have hPr:∀z∈verticalStrip m,∀n:ℤ,(G (z+(n:ℂ)*I)).re=(G z).re:=by
    intro z hz n; rw [H.deck z hz n];simp
  obtain ⟨E,hEc,hEd,hEq,hZero,hNeg,hRef⟩:=exists_reflected_extension hm0 H.diff hPr H.pos H.low
  have hSmall:verticalStrip (m/2)⊆verticalStrip m:=fun _ hv=>⟨hv.1,by linarith [hv.2]⟩
  have hPositive:∀v∈verticalStrip (m/2),E (v+I)=E v+I:=by
    intro v hv
    have hv':v+I∈verticalStrip (m/2):=by simpa [verticalStrip] using hv
    rw [hEq hv',hEq hv]
    simpa using H.deck v (hSmall hv) 1
  have hAxis:∀v:ℂ,v.re=0→E (v+I)=E v+I:=by
    intro v hv
    have hC:= (show EqOn (fun z=>E (z+I)) (fun z=>E z+I) (verticalStrip (m/2)) from hPositive).closure
      (hEc.comp (by fun_prop)) (hEc.add continuous_const)
    exact hC (axis_mem_closure_strip (half_pos hm0) hv)
  have hPeriod:∀v∈stripBand (-m/2) (m/2),E (v+I)=E v+I:=by
    intro v hv
    rcases lt_trichotomy v.re 0 with hn|he|hp
    · have hvN:v∈stripBand (-m/2) 0:=⟨hv.1,hn⟩
      have hvN':v+I∈stripBand (-m/2) 0:=by simpa [stripBand] using hvN
      have hvS:-conj v∈verticalStrip m:=by simp [verticalStrip];constructor <;> linarith [hv.1]
      have heq: -conj (v+I)=-conj v+I:=by simp;ring
      rw [hRef _ (by simpa only [neg_div] using hvN'),hRef _ (by simpa only [neg_div] using hvN),heq]
      rw [show G (-conj v+I)=G (-conj v)+I by simpa using H.deck (-conj v) hvS 1]
      simp;ring
    · exact hAxis v he
    · exact hPositive v ⟨hp,hv.2⟩
  let g:ℂ→ℂ:=fun w=>((2*Real.pi:ℝ):ℂ)*E w
  have hπ:=Real.pi_pos
  have hgRe(w:ℂ):(g w).re=2*Real.pi*(E w).re:=by simp [g,Complex.mul_re]
  have hLift:Lift g x₀ (m/2) 1:=by
    refine ⟨hx,half_pos hm0,one_pos,?_,?_,?_,?_⟩
    · exact (hEd.mono (fun w hw=>⟨by linarith [hw.1],by linarith [hw.2]⟩)).const_mul _
    · intro w hw0 hw1
      have hw: w∈verticalStrip (m/2):=⟨hw0,by linarith⟩
      rw [hgRe,hEq hw]
      exact mul_pos (by positivity) (H.pos w (hSmall hw))
    · intro w hw
      rw [hgRe,hZero w hw,mul_zero]
    · intro w hw0 hw1
      have hw:w∈stripBand (-m/2) (m/2):=⟨by linarith,by linarith⟩
      simp only [g,Complex.ofReal_one,one_mul]
      rw [hPeriod w hw]
      push_cast
      ring
  have hzSmall:z∈verticalStrip (m/2):=⟨hz0,by linarith⟩
  have hgz:(g z).re=2*Real.pi*(G z).re:=by rw [hgRe,hEq hzSmall]
  constructor
  · have hCmp:=hLift.compare (σ:=-1) (m:=-(2*Real.pi*Real.exp (-(2/x₀))))
      (fun y=>by have hh:=(hLift.bounds_line y).1; simp only [div_one,mul_one] at hh; nlinarith) hz0.le hz1
    rw [hgz] at hCmp
    have h':2*Real.pi*(Real.exp (-(2/x₀))*z.re)≤2*Real.pi*(G z).re:=by linarith
    exact le_of_mul_le_mul_left h' (by positivity:0<2*Real.pi)
  · have hCmp:=hLift.compare (σ:=1) (m:=2*Real.pi*Real.exp (2/x₀))
      (fun y=>by have hh:=(hLift.bounds_line y).2; simp only [div_one,mul_one] at hh; linarith) hz0.le hz1
    rw [hgz] at hCmp
    have h':2*Real.pi*(G z).re≤2*Real.pi*(Real.exp (2/x₀)*z.re):=by linarith
    exact le_of_mul_le_mul_left h' (by positivity:0<2*Real.pi)

/-- Uniform strict critical pullback gain at the actual degree-d
peripheral return. A slightly larger slope gives a strictly positive
harmonic deficit; Harnack forces the quantitative margin. -/
theorem actual_critical_strip_gain {d:ℕ}(hd:2≤d){h s:ℝ}(hs:0<s)(hsmall:4*s≤h)
    {G:ℂ→ℂ}(H:EndMap G (h/(d:ℝ)))(hTop:∀z∈verticalStrip (h/(d:ℝ)),(G z).re<h)
    {z:ℂ}(hz0:0<z.re)(hz1:z.re≤s/(d:ℝ)):
    (G z).re≤s-s*((d:ℝ)-1)*Real.exp (-(2*(d:ℝ)/s))/(2*(d:ℝ)) ∧
      (G z).re≤((d:ℝ)-((d:ℝ)-1)*Real.exp (-(2*(d:ℝ)/s))/2)*z.re:=by
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hd2:2≤(d:ℝ):=by exact_mod_cast hd
  have hh:0<h:=by linarith
  let x₀:=s/(d:ℝ)
  let q:=Real.exp (-(2/x₀))
  have hx:0<x₀:=div_pos hs hdR
  have hq:0<q:=Real.exp_pos _
  have hq1:q≤1:=Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity))
  let a:=(d:ℝ)+((d:ℝ)-1)*q/4
  have had:(d:ℝ)<a:=by dsimp [a];nlinarith
  have ha1:0<a-1:=by linarith
  have ha:0<a:=by linarith
  let D:ℂ→ℂ:=fun w=>((a:ℂ)*w-G w)/((a-1:ℝ):ℂ)
  have hRe(w:ℂ):(D w).re=(a*w.re-(G w).re)/(a-1):=by dsimp only [D];rw [Complex.div_ofReal_re,Complex.sub_re];simp [Complex.mul_re]
  have hLinear(w:ℂ)(hw:w∈verticalStrip (h/(d:ℝ))):(G w).re≤(d:ℝ)*w.re:=by
    have hhLin:=end_linear_upper H hTop hw
    rwa [show h/(h/(d:ℝ))=(d:ℝ) by field_simp] at hhLin
  have hD:EndMap D (h/(d:ℝ)):=by
    refine ⟨((differentiableOn_id.const_mul _).sub H.diff).div_const _,?_,?_,?_⟩
    · intro w hw n
      dsimp [D]
      rw [H.deck w hw n]
      push_cast
      field_simp [show (a:ℂ)-1≠0 by exact_mod_cast ha1.ne']
      ring
    · intro w hw
      rw [hRe]
      exact div_pos (by nlinarith [hLinear w hw,mul_pos (sub_pos.mpr had) hw.1]) ha1
    · intro ε hε
      refine ⟨ε*(a-1)/a,by positivity,?_⟩
      intro w hw hbelow
      rw [hRe,div_lt_iff₀ ha1]
      rw [lt_div_iff₀ ha] at hbelow
      nlinarith [H.pos w hw]
  have hm:4*x₀≤h/(d:ℝ):=by dsimp [x₀];rw [←mul_div_assoc];gcongr
  have hH: q*z.re≤(D z).re:=(end_harnack hD hx hm hz0 hz1).1
  rw [hRe,le_div_iff₀ ha1] at hH
  have hCoeff:a-(a-1)*q≤(d:ℝ)-((d:ℝ)-1)*q/2:=by
    dsimp [a]
    nlinarith [mul_nonneg (by linarith:0≤(d:ℝ)-1) (sq_nonneg q)]
  have hG:(G z).re≤((d:ℝ)-((d:ℝ)-1)*q/2)*z.re:=by
    have h1: (G z).re≤(a-(a-1)*q)*z.re:=by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hCoeff hz0.le)
  have hPos:0≤(d:ℝ)-((d:ℝ)-1)*q/2:=by
    have hBound:((d:ℝ)-1)*q≤(d:ℝ)-1:=mul_le_of_le_one_right (by linarith) hq1
    linarith
  have hG':(G z).re≤((d:ℝ)-((d:ℝ)-1)*q/2)*x₀:=hG.trans (mul_le_mul_of_nonneg_left hz1 hPos)
  have hEq:((d:ℝ)-((d:ℝ)-1)*q/2)*x₀=s-s*((d:ℝ)-1)*Real.exp (-(2*(d:ℝ)/s))/(2*(d:ℝ)):=by
    have he:2/x₀=2*(d:ℝ)/s:=by dsimp [x₀];field_simp
    dsimp [q,x₀] at he ⊢
    rw [show 2/(s/(d:ℝ))=2*(d:ℝ)/s from he]
    field_simp
  refine ⟨hEq ▸ hG',?_⟩
  have hqEq:q=Real.exp (-(2*(d:ℝ)/s)):=by
    dsimp [q,x₀]
    rw [show 2/(s/(d:ℝ))=2*(d:ℝ)/s by field_simp]
  rwa [←hqEq]

/-- Period-independent common analytic funnel heights and strict
central margin, with no restriction on the degree beyond d≥2. -/
theorem uniform_primitive_holomorphic_strip_gain {d:ℕ}(hd:2≤d){ν:ℝ}(hν:0<ν):
    ∃s δ:ℝ,0<s∧0<δ∧δ<s∧s<ν/4∧
      (∀{h:ℝ},ν≤h→∀{G:ℂ→ℂ},EndMap G (h/(d:ℝ))→
        (∀z∈verticalStrip (h/(d:ℝ)),(G z).re<h)→∀z:ℂ,0<z.re→z.re≤s/(d:ℝ)→(G z).re≤s-δ) ∧
      (∀{h:ℝ},ν≤h→∀{G:ℂ→ℂ},EndMap G h→∀z:ℂ,0<z.re→z.re≤s→(G z).re≤ν/16):=by
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hd2:2≤(d:ℝ):=by exact_mod_cast hd
  let s:=ν/16*Real.exp (-(8/ν))
  have hs:0<s:=by dsimp [s];positivity
  have hsle:s≤ν/16:=mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity)))
  let δ:=s*((d:ℝ)-1)*Real.exp (-(2*(d:ℝ)/s))/(2*(d:ℝ))
  have hδ:0<δ:=by dsimp [δ];exact div_pos (mul_pos (mul_pos hs (by linarith:0<(d:ℝ)-1)) (Real.exp_pos _)) (by positivity)
  have hδs:δ<s:=by
    have he:Real.exp (-(2*(d:ℝ)/s))≤1:=Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity))
    dsimp [δ]
    rw [div_lt_iff₀ (by positivity)]
    have hb:s*((d:ℝ)-1)*Real.exp (-(2*(d:ℝ)/s))≤s*((d:ℝ)-1):=mul_le_of_le_one_right (mul_nonneg hs.le (by linarith)) he
    nlinarith
  refine ⟨s,δ,hs,hδ,hδs,by linarith,?_,?_⟩
  · intro h hh G H hTop z hz0 hz1
    exact (actual_critical_strip_gain hd hs (by linarith) H hTop hz0 hz1).1
  · intro h hh G H z hz0 hz1
    have h:= (end_harnack H (x₀:=ν/4) (by positivity) (by linarith) hz0 (by linarith)).2
    have he:Real.exp (2/(ν/4))*s=ν/16:=by
      dsimp [s]
      rw [show 2/(ν/4)=8/ν by field_simp <;> ring]
      rw [mul_comm (ν/16),←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    exact h.trans (he ▸ mul_le_mul_of_nonneg_left hz1 (Real.exp_pos _).le)

end GeneralMultibrot.ActualPrimitiveStripGain

namespace GeneralMultibrot.ActualPrimitiveStripGain

/-- A degree-one strip equivalence respecting the marked lower end
preserves the height coordinate. Applied to T/e and R(e·), this gives
exact depth scaling by the genuine physical degree e. -/
theorem actual_end_inverse_height {h:ℝ}{G R:ℂ→ℂ}
    (A:EndMap G h)(B:EndMap R h)
    (hG:MapsTo G (verticalStrip h) (verticalStrip h))
    (hR:MapsTo R (verticalStrip h) (verticalStrip h))
    (hInv:∀z∈verticalStrip h,R (G z)=z):
    ∀z∈verticalStrip h,(G z).re=z.re:=by
  intro z hz
  have hh:0<h:=hz.1.trans hz.2
  have h1:=end_linear_upper A (fun w hw=>(hG hw).2) hz
  have h2:=end_linear_upper B (fun w hw=>(hR hw).2) (hG hz)
  rw [hInv _ hz,div_self hh.ne',one_mul] at h2
  rw [div_self hh.ne',one_mul] at h1
  exact h1.antisymm h2

end GeneralMultibrot.ActualPrimitiveStripGain
