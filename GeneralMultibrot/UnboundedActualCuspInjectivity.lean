/- Uniform injectivity of the actual normalized universal cover
at any bounded positive cusp height. Derived from the true puncture
chart embedding and disk covering uniqueness. -/
module
public import GeneralMultibrot.UnboundedLogGrowth
public import GeneralMultibrot.UnboundedPuncturedArea
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedLogGrowth
namespace GeneralMultibrot.UnboundedActualCuspInjectivity
set_option maxHeartbeats 2000000

/-- Any two disk covers based at the same point have exactly the same
centered injectivity radii. -/
lemma inj_transfer {X:Set ℂ} {P Q:ℂ→ℂ} (hP:Univ X P) (hQ:Univ X Q)
    (h0:P 0=Q 0) {r:ℝ} (hr:r≤1) (hI:InjOn P (ball 0 r)):
    InjOn Q (ball 0 r):=by
  obtain ⟨T,hT,hTm,hTe,hT0,hTd⟩:=transfer hQ hP (a:=0) (b:=0) (by simp) (by simp) h0
  have hR:∀ x∈ball (0:ℂ) r,T x∈ball 0 r:=by
    intro x hx
    have hx1:‖x‖<1:=(mem_ball_zero_iff.1 hx).trans_le hr
    have ht1:‖T x‖<1:=mem_ball1.1 (hTm (mem_ball1.2 hx1))
    have hh:=hTd 0 x (by simp) hx1
    rw [hT0] at hh
    have hh:=congrArg Real.exp hh
    rw [exp_dd_zero ht1,exp_dd_zero hx1] at hh
    have hn:‖T x‖≤‖x‖:=(Pick.E_le_iff ht1 hx1).1 (le_of_eq hh)
    exact mem_ball_zero_iff.2 (hn.trans_lt (mem_ball_zero_iff.1 hx))
  intro x hx y hy he
  have hx1:‖x‖<1:=(mem_ball_zero_iff.1 hx).trans_le hr
  have hy1:‖y‖<1:=(mem_ball_zero_iff.1 hy).trans_le hr
  have he':T x=T y:=hI (hR x hx) (hR y hy) (by rw [hTe x hx1,hTe y hy1,he])
  have hh:=hTd x y hx1 hy1
  rw [he',dd_self] at hh
  exact dd_eq_zero hx1 hy1 (le_of_eq hh.symm)

lemma hp_displacement {w z:ℂ} (hw:0<w.re) (hz:‖z‖<1):
    ‖hp w z-w‖≤(2*w.re)*‖z‖/(1-‖z‖):=by
  have hEq:hp w z-w=((2*w.re:ℝ):ℂ)*z/(1-z):=by
    rw [hp,←Complex.add_conj]
    field_simp [one_sub_ne hz]
    ring
  rw [hEq,norm_div,norm_mul,norm_real,Real.norm_of_nonneg (by positivity)]
  gcongr
  simpa using norm_sub_norm_le (1:ℂ) z

lemma norm_hpi_horizontal {w v:ℂ} (h:v.im=w.im) (hw:0<w.re) (hv:0<v.re)
    (hvw:v.re≤w.re):‖hpi w v‖=(w.re-v.re)/(w.re+v.re):=by
  have h₁:v-w=((v.re-w.re:ℝ):ℂ):=by apply Complex.ext <;> simp [h]
  have h₂:v+conj w=((w.re+v.re:ℝ):ℂ):=by apply Complex.ext <;> simp [h] <;> ring
  rw [hpi,h₁,h₂,norm_div,norm_real,norm_real,Real.norm_of_nonpos (sub_nonpos.2 hvw),
    Real.norm_of_nonneg (by positivity)]
  ring

/-- A single uniform centered injection radius on the entire closed
cusp-height band [a,b], independent of number or placement of actual
plane punctures. -/
theorem actual_cusp_height_inj {a b:ℝ} (ha:0<a):
    ∃ r:ℝ,0<r∧r≤1∧∀ (E:Set ℂ) (e:ℂ) (pe:ℂ→ℂ),
      E.Finite→E.Nontrivial→e∈E→CuspChart E e pe→
      ∀ w:ℂ,a≤w.re→w.re≤b→∀ Q:ℂ→ℂ,Univ Eᶜ Q→
      Q 0=pe (exp (-w))→InjOn Q (ball 0 r):=by
  let U:=UnboundedPuncturedArea.actual_Uniformization
  have hu0:=u₀_pos U
  let H:=max (max b a) (max 1 (2*(1-Real.log u₀)))
  have hHb:b≤H:=le_trans (le_max_left _ _) (le_max_left _ _)
  have hHa:a≤H:=le_trans (le_max_right _ _) (le_max_left _ _)
  have hH:1≤H:=le_trans (le_max_left _ _) (le_max_right _ _)
  have hH0:0<H:=by linarith
  have hHlog:2*(1-Real.log u₀)≤H:=le_trans (le_max_right _ _) (le_max_right _ _)
  have hexp:Real.exp (-H/2)<u₀:=by
    rw [←Real.exp_log hu0,Real.exp_lt_exp]
    linarith
  let r₀:=min (1/8:ℝ) (π/(8*H))
  have hr0:0<r₀:=lt_min (by norm_num) (by positivity)
  have hr8:r₀≤1/8:=min_le_left _ _
  have hrπ:r₀≤π/(8*H):=min_le_right _ _
  let r:=r₀*a/(4*H)
  have hr:0<r:=by positivity
  have hr1:r≤1:=by
    dsimp [r]
    rw [div_le_one (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hr8 ha.le]
  refine ⟨r,hr,hr1,?_⟩
  intro E e pe hEf hEn he hpe w hwa hwb Q hQ hQ0
  have hw:0<w.re:=ha.trans_le hwa
  let w₀:ℂ:=(H:ℂ)+(w.im:ℂ)*I
  have hw₀:w₀.re=H:=by simp [w₀]
  have hIm:w.im=w₀.im:=by simp [w₀]
  have hw₀p:0<w₀.re:=by rwa [hw₀]
  let q:ℂ→ℂ:=fun z=>pe (exp (-(hp w₀ z)))
  have hq:Univ Eᶜ q:=hpe.univ hw₀p
  have hD:∀ z∈ball (0:ℂ) r₀,‖hp w₀ z-w₀‖<H/2 ∧ ‖hp w₀ z-w₀‖<π/2:=by
    intro z hz
    have hz':‖z‖<r₀:=mem_ball_zero_iff.1 hz
    have hz1:‖z‖<1:=by linarith
    have hd:=hp_displacement hw₀p hz1
    rw [hw₀] at hd
    have h4:(2*H)*‖z‖/(1-‖z‖)≤4*H*‖z‖:=by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg z,mul_nonneg (mul_nonneg hH0.le (norm_nonneg z)) (show 0≤1-2*‖z‖ by linarith)]
    have hz4:4*H*‖z‖<4*H*r₀:=mul_lt_mul_of_pos_left hz' (by positivity)
    have hrπ':4*H*r₀≤π/2:=by rw [le_div_iff₀ (by positivity)] at hrπ; nlinarith
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hr8 (show 0≤4*H by positivity)],lt_of_le_of_lt (hd.trans h4) (hz4.trans_le hrπ')⟩
  have hqI:InjOn q (ball 0 r₀):=by
    intro x hx y hy heq
    have hDx:=hD x hx
    have hDy:=hD y hy
    have heR:∀z∈ball (0:ℂ) r₀,exp (-(hp w₀ z))∈ball (0:ℂ) u₀:=by
      intro z hz
      have hb:|(hp w₀ z).re-H|≤‖hp w₀ z-w₀‖:=by
        simpa [hw₀] using abs_re_le_norm (hp w₀ z-w₀)
      rw [mem_ball_zero_iff,Complex.norm_exp,neg_re]
      exact (Real.exp_lt_exp.2 (by linarith [(abs_le.1 hb).1,(hD z hz).1])).trans hexp
    have hEeq:= (hpe.lemma_2_1_b U hEf hEn he).1 (heR x hx) (heR y hy) heq
    obtain ⟨m,hm⟩:=Complex.exp_eq_one_iff.1 (show exp (-(hp w₀ x-hp w₀ y))=1 by
      rw [show -(hp w₀ x-hp w₀ y)=(-hp w₀ x)-(-hp w₀ y) by ring,Complex.exp_sub,hEeq,div_self (Complex.exp_ne_zero _) ])
    have hmD:‖hp w₀ x-hp w₀ y‖<π:=by
      have hh:=norm_sub_le (hp w₀ x-w₀) (hp w₀ y-w₀)
      rw [sub_sub_sub_cancel_right] at hh
      linarith [hDx.2,hDy.2]
    have hNorm:=congrArg norm hm
    rw [norm_neg,norm_mul,norm_mul,norm_mul,norm_intCast,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le,norm_I,mul_one] at hNorm
    have hm0:m=0:=by
      by_contra hmn
      have hh:1≤|(m:ℝ)|:=by exact_mod_cast Int.one_le_abs hmn
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0≤2*π by positivity),Real.pi_pos]
    rw [hm0,Int.cast_zero,zero_mul,neg_eq_zero,sub_eq_zero] at hm
    have hx1:‖x‖<1:=(mem_ball_zero_iff.1 hx).trans_le (by linarith)
    have hy1:‖y‖<1:=(mem_ball_zero_iff.1 hy).trans_le (by linarith)
    rw [←hpi_hp hw₀p hx1,←hpi_hp hw₀p hy1,hm]
  let v:=hpi w₀ w
  have hv:‖v‖<1:=hpi_lt hw₀p hw
  have hvEq:‖v‖=(H-w.re)/(H+w.re):=by
    rw [show v=hpi w₀ w from rfl,norm_hpi_horizontal hIm hw₀p hw (by rw [hw₀];exact hwb.trans hHb),hw₀]
  have hEv:Pick.E v=H/w.re:=by rw [Pick.E,hvEq];field_simp [hw.ne'];ring
  have hR:r≤r₀/(4*Pick.E v):=by
    rw [hEv]
    dsimp [r]
    have hh:r₀*a≤r₀*w.re:=mul_le_mul_of_nonneg_left hwa hr0.le
    calc
      r₀*a/(4*H)≤r₀*w.re/(4*H):=div_le_div_of_nonneg_right hh (by positivity)
      _=r₀/(4*(H/w.re)):=by field_simp
  have hQe:(fun z=>q (mob v z)) 0=Q 0:=by
    change q (mob v 0)=Q 0
    rw [mob_zero,hQ0]
    change pe (exp (-hp w₀ v))=pe (exp (-w))
    rw [hp_hpi hw₀p hw]
  exact inj_transfer (univ_mob hq hv) hQ hQe hr1 ((inj_at hq hr0 (by linarith) hqI hv).mono (ball_subset_ball hR))
end GeneralMultibrot.UnboundedActualCuspInjectivity
