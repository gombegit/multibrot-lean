/- An embedded analytic annular band has definite physical room between
two prescribed horizontal levels. The scale is the diameter of the
actual compact inner continuum, not an unspecified conformal radius.
A finite chain of schlicht disks compares derivatives on the true
period circle, then the Koebe quarter theorem gives the Euclidean gap. -/
module
public import GeneralMultibrot.UnboundedChartDistortion
public import GeneralMultibrot.CanonicalUniversalEnd
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.DiamFrontier
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal
namespace GeneralMultibrot.ActualPrimitiveUniformCollarGap
set_option maxHeartbeats 3000000

theorem actual_local_schlicht_derivative_ratio :
    ∃l:ℝ,0<l∧l≤1∧∀{P:ℂ→ℂ}{w z:ℂ}{r:ℝ},0<r→
      DifferentiableOn ℂ P (ball w r)→InjOn P (ball w r)→
      dist z w≤r/2→l*‖deriv P w‖≤‖deriv P z‖:=by
  obtain ⟨l,hl,hRatio⟩:=UnboundedChartDistortion.schlicht_derivative_lower
    (by norm_num:0≤(1/2:ℝ)) (by norm_num: (1/2:ℝ)<1)
  refine ⟨min l 1,lt_min hl one_pos,min_le_right _ _,?_⟩
  intro P w z r hr hP hI hz
  have hrC:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
  let f:ℂ→ℂ:=fun v=>P (w+(r:ℂ)*v)
  have hMap:MapsTo (fun v:ℂ=>w+(r:ℂ)*v) (ball 0 1) (ball w r):=by
    intro v hv
    rw[mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hv) hr
  have hFd:DifferentiableOn ℂ f (ball 0 1):=hP.comp (by fun_prop) hMap
  have hFi:InjOn f (ball 0 1):=fun v hv u hu he=>
    mul_left_cancel₀ hrC (add_left_cancel (hI (hMap hv) (hMap hu) he))
  let v:ℂ:=(z-w)/(r:ℂ)
  have hv:‖v‖≤1/2:=by
    rw[show ‖v‖=dist z w/r by simp[v,norm_div,dist_eq_norm,Real.norm_of_nonneg hr.le]]
    exact (div_le_iff₀ hr).2 (by linarith)
  have hV:v∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (hv.trans_lt (by norm_num))
  have hDer:∀u∈ball (0:ℂ) 1,deriv f u=deriv P (w+(r:ℂ)*u)*(r:ℂ):=by
    intro u hu
    have hPD:HasDerivAt P (deriv P (w+(r:ℂ)*u)) (w+(r:ℂ)*u):=
      (hP.differentiableAt (isOpen_ball.mem_nhds (hMap hu))).hasDerivAt
    have hLin:HasDerivAt (fun y:ℂ=>w+(r:ℂ)*y) (r:ℂ) u:=by
      simpa using (((hasDerivAt_id' u).const_mul (r:ℂ)).const_add w)
    simpa[f,Function.comp_def] using (hPD.comp u hLin).deriv
  have hR:=hRatio f (hFd.analyticOnNhd isOpen_ball) hFi v hv
  rw[hDer 0 (mem_ball_self one_pos),hDer v hV,show w+(r:ℂ)*0=w by ring,
    show w+(r:ℂ)*v=z by dsimp[v];field_simp <;> ring,
    norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,
    ←mul_assoc] at hR
  have hCancel:l*‖deriv P w‖≤‖deriv P z‖:=by
    by_contra! hn
    exact (not_lt_of_ge hR) (mul_lt_mul_of_pos_right hn hr)
  exact (mul_le_mul_of_nonneg_right (min_le_left l 1) (norm_nonneg _)).trans hCancel

/-- Finite chain along a unit-period circle, with the exact real affine
subdivision between any two parameters of the same circle. -/
theorem actual_horizontal_derivative_spread {r:ℝ}(hr:0<r):
    ∃b:ℝ,0<b∧∀{P:ℂ→ℂ}{s:ℝ},
      (∀v∈Icc (0:ℝ) 1,DifferentiableOn ℂ P (ball ((v:ℂ)+(s:ℂ)*I) r)∧
        InjOn P (ball ((v:ℂ)+(s:ℂ)*I) r))→
      ∀u∈Icc (0:ℝ) 1,∀v∈Icc (0:ℝ) 1,
        b*‖deriv P ((u:ℂ)+(s:ℂ)*I)‖≤‖deriv P ((v:ℂ)+(s:ℂ)*I)‖:=by
  obtain ⟨l,hl,hl1,hRatio⟩:=actual_local_schlicht_derivative_ratio
  obtain ⟨N,hN⟩:=exists_nat_gt (2/r)
  have hn:0<(N:ℝ):=(div_nonneg (by norm_num) hr.le).trans_lt hN
  have hNpos:0<N:=by exact_mod_cast hn
  have hNstep:1/(N:ℝ)≤r/2:=by
    apply (div_le_iff₀ hn).2
    have h:2<(N:ℝ)*r:=(div_lt_iff₀ hr).1 hN
    nlinarith
  refine ⟨l^N,pow_pos hl _,?_⟩
  intro P s hP u hu v hv
  let w:ℕ→ℝ:=fun j=>u+((j:ℝ)/(N:ℝ))*(v-u)
  have hW:∀j≤N,w j∈Icc (0:ℝ) 1:=by
    intro j hj
    have h0:0≤(j:ℝ)/(N:ℝ):=by positivity
    have h1:(j:ℝ)/(N:ℝ)≤1:=(div_le_one hn).2 (by exact_mod_cast hj)
    change u+(j:ℝ)/(N:ℝ)*(v-u)∈Icc (0:ℝ) 1
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) hu.1,mul_nonneg h0 hv.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hu.2),
        mul_nonneg h0 (sub_nonneg.mpr hv.2)]
  let z:ℕ→ℂ:=fun j=>(w j:ℂ)+(s:ℂ)*I
  have hD:∀j,dist (z (j+1)) (z j)≤r/2:=by
    intro j
    rw[dist_eq_norm,show z (j+1)-z j=(((v-u)/(N:ℝ):ℝ):ℂ) by dsimp[z,w];push_cast;field_simp <;> ring,
      Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hn]
    apply le_trans _ hNstep
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith[hv.1,hu.2],by linarith[hu.1,hv.2]⟩) hn.le
  have hInd:∀j≤N,l^j*‖deriv P (z 0)‖≤‖deriv P (z j)‖:=by
    intro j
    induction j with
    | zero => intro; simp
    | succ j ih =>
      intro hj
      have hjN:j≤N:=by omega
      have hNode:=hP (w j) (hW j hjN)
      have hR:=hRatio hr hNode.1 hNode.2 (hD j)
      calc l^(j+1)*‖deriv P (z 0)‖=l*(l^j*‖deriv P (z 0)‖):=by rw[pow_succ];ring
        _≤l*‖deriv P (z j)‖:=mul_le_mul_of_nonneg_left (ih hjN) hl.le
        _≤‖deriv P (z (j+1))‖:=hR
  have h0:z 0=(u:ℂ)+(s:ℂ)*I:=by simp[z,w]
  have hLast:w N=v:=by dsimp[w];rw[div_self hn.ne'];ring
  have hLast':z N=(v:ℂ)+(s:ℂ)*I:=by dsimp[z];rw[hLast]
  simpa only [h0,hLast'] using hInd N le_rfl

/-- The genuine frontier has a derivative anchor of at least half its
inner diameter. No area or circularity of the physical ring assumed. -/
theorem actual_frontier_derivative_anchor {P:ℂ→ℂ}{s:ℝ}{K V:Set ℂ}
    (hK:K⊆V)(hV:IsBounded V)(hd:0<Metric.diam K)
    (hD:∀v∈Icc (0:ℝ) 1,DifferentiableAt ℂ P ((v:ℂ)+(s:ℂ)*I))
    (hFr:frontier V=(fun v:ℝ=>P ((v:ℂ)+(s:ℂ)*I)) '' Icc 0 1):
    ∃v∈Icc (0:ℝ) 1,Metric.diam K/2≤‖deriv P ((v:ℂ)+(s:ℂ)*I)‖:=by
  by_contra! h
  let J:ℝ→ℂ:=fun v=>P ((v:ℂ)+(s:ℂ)*I)
  have hJd:∀v∈Icc (0:ℝ) 1,HasDerivAt J (deriv P ((v:ℂ)+(s:ℂ)*I)) v:=by
    intro v hv
    have hLin:HasDerivAt (fun t:ℝ=>(t:ℂ)+(s:ℂ)*I) 1 v:=
      by simpa using ((hasDerivAt_id' v).ofReal_comp.add_const ((s:ℂ)*I))
    simpa[J,Function.comp_def] using ((hD v hv).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt v hLin
  -- Strict diameter contradiction is obtained on pairwise segments
  -- directly (the half factor leaves a fixed positive margin).
  have hL:∀u∈Icc (0:ℝ) 1,∀v∈Icc (0:ℝ) 1,u≤v→
      ‖J v-J u‖≤Metric.diam K/2*(v-u):=by
    intro u hu v hv huv
    have hSub:Icc u v⊆Icc (0:ℝ) 1:=Icc_subset_Icc hu.1 hv.2
    exact norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht=>(hJd t (hSub ht)).hasDerivWithinAt)
      (fun t ht=>(h t (hSub ⟨ht.1,ht.2.le⟩)).le) v ⟨huv,le_rfl⟩
  have hDiam:Metric.diam (frontier V)≤Metric.diam K/2:=by
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro x hx y hy
    rw[hFr] at hx hy
    obtain ⟨u,hu,rfl⟩:=hx
    obtain ⟨v,hv,rfl⟩:=hy
    rcases le_total u v with hUV|hVU
    · rw[dist_comm,dist_eq_norm]
      exact (hL u hu v hv hUV).trans (by nlinarith[hu.1,hv.2])
    · rw[dist_eq_norm]
      exact (hL v hv u hu hVU).trans (by nlinarith[hu.2,hv.1])
  have hLe:Metric.diam K≤Metric.diam V:=Metric.diam_mono hK hV
  linarith [TauCeti.diam_le_diam_frontier hV]

/-- Uniform positive physical separation of an outer marked circle
from the genuine lower compact band, by one embedded periodic strip. -/
theorem actual_uniform_embedded_band_gap {s a h₀:ℝ}
    (hs:0<s)(ha:0<a)(has:a<s)(hh:2*s<h₀):
    ∃b:ℝ,0<b∧∀{K V Y:Set ℂ}{M:Filter ℂ}{P:ℂ→ℂ}{h:ℝ},
      h₀≤h→(A:AF Y M P h)→(hK:K⊆V)→IsBounded V→0<Metric.diam K→
      (∀z∈S h,∀w∈S h,z.im<h/2→w.im<h/2→P z=P w→∃n:ℤ,w=z+n)→
      Y⊆Kᶜ→
      frontier V=(fun v:ℝ=>P ((v:ℂ)+(s:ℂ)*I)) '' Icc 0 1→
      ∀x∈frontier V,∀y∈K∪P '' S a,b*Metric.diam K≤dist y x:=by
  let r:=min (1/4:ℝ) (min ((s-a)/2) ((h₀/2-s)/2))
  have hr:0<r:=lt_min (by norm_num) (lt_min (half_pos (sub_pos.mpr has)) (by linarith))
  have hr1:r≤1/4:=min_le_left _ _
  have hra:r≤(s-a)/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hrh:r≤(h₀/2-s)/2:=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨l,hl,hRatio⟩:=actual_horizontal_derivative_spread hr
  let b:=r*l/8
  refine ⟨b,by dsimp[b];positivity,?_⟩
  intro K V Y M P h hh₀ A hK hV hDiam hFib hY hFr
  have hBall:∀v∈Icc (0:ℝ) 1,ball ((v:ℂ)+(s:ℂ)*I) r⊆S (h/2):=by
    intro v hv z hz
    have he:|(z-((v:ℂ)+(s:ℂ)*I)).im|≤‖z-((v:ℂ)+(s:ℂ)*I)‖:=Complex.abs_im_le_norm _
    have hn:‖z-((v:ℂ)+(s:ℂ)*I)‖<r:=mem_ball_iff_norm.1 hz
    simp[sub_im] at he
    have him:=abs_lt.1 (he.trans_lt hn)
    change 0<z.im∧z.im<h/2
    constructor<;>linarith
  have hP:∀v∈Icc (0:ℝ) 1,DifferentiableOn ℂ P (ball ((v:ℂ)+(s:ℂ)*I) r)∧
      InjOn P (ball ((v:ℂ)+(s:ℂ)*I) r):=by
    intro v hv
    let z:ℂ:=(v:ℂ)+(s:ℂ)*I
    have hIn:ball z r⊆S h:=fun w hw=>⟨(hBall v hv hw).1,by have:= (hBall v hv hw).2;linarith⟩
    refine ⟨A.diff.mono hIn,?_⟩
    intro w hw u hu he
    obtain ⟨n,hn⟩:=hFib _ (hIn hw) _ (hIn hu) (hBall v hv hw).2 (hBall v hv hu).2 he
    have hDist:dist u w<1:=by
      have hT:=dist_triangle u z w
      rw[dist_comm z w] at hT
      linarith[mem_ball.1 hw,mem_ball.1 hu]
    have hNorm:‖(n:ℂ)‖<1:=by simpa[dist_eq_norm,hn,add_sub_cancel_left] using hDist
    have hn0:n=0:=by
      by_contra h
      have hn1:1≤|n|:=by
        rcases le_or_gt 0 n with hp|hm
        · rw[abs_of_nonneg hp];omega
        · rw[abs_of_neg hm];omega
      have hn2:(1:ℝ)≤|(n:ℝ)|:=by rw[←Int.cast_abs];exact_mod_cast hn1
      exact (not_lt_of_ge hn2) (by simpa only [Complex.norm_intCast] using hNorm)
    simpa[hn0] using hn.symm
  obtain ⟨u,hu,hAnchor⟩:=actual_frontier_derivative_anchor hK hV hDiam
    (fun v hv=>(hP v hv).1.differentiableAt (ball_mem_nhds _ hr)) hFr
  intro x hx y hy
  rw[hFr] at hx
  obtain ⟨v,hv,rfl⟩:=hx
  let z:ℂ:=(v:ℂ)+(s:ℂ)*I
  have hDv:l*(Metric.diam K/2)≤‖deriv P z‖:=
    (mul_le_mul_of_nonneg_left hAnchor hl.le).trans (hRatio hP u hu v hv)
  by_contra! hClose
  have hQuarter:dist y (P z)<r*‖deriv P z‖/4:=hClose.trans_le (by
    change r*l/8*Metric.diam K≤r*‖deriv P z‖/4
    nlinarith[mul_le_mul_of_nonneg_left hDv hr.le])
  obtain ⟨w,hw,he⟩:=KoebeQuarter.quarter' hr (hP v hv).1 (hP v hv).2 (mem_ball.2 hQuarter)
  have hwH:w∈S h:=⟨(hBall v hv hw).1,by have:=(hBall v hv hw).2;linarith⟩
  have him:|w.im-s|<r:=by
    have hn:=mem_ball_iff_norm.1 hw
    have hI:=Complex.abs_im_le_norm (w-z)
    simpa[z] using hI.trans_lt hn
  rcases hy with hy|⟨q,hq,hqEq⟩
  · exact hY (A.maps hwH) (he.symm ▸ hy)
  · have hqH:q∈S h:=⟨hq.1,by linarith[hq.2]⟩
    obtain ⟨n,hn⟩:=hFib _ hwH _ hqH (hBall v hv hw).2 (by linarith[hq.2]) (he.trans hqEq.symm)
    have hi:=congrArg Complex.im hn
    simp at hi
    have hW:|w.im-s|<r:=him
    linarith[(abs_lt.1 hW).1,hq.2]

end GeneralMultibrot.ActualPrimitiveUniformCollarGap
