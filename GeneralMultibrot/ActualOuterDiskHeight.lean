/- The actual outer peripheral strip of a disk with compact interior
obstacles has height at least the genuine ordinary annulus between
the common obstacle radius and the disk boundary. The actual low
filter and a genuine winding about a point of a hole select a
nonzero deck integer; no outer Jordan extension is used. -/
module
public import GeneralMultibrot.ActualPeriodicLowStripLift
public import GeneralMultibrot.CanonicalPhysicalEnds
public import GeneralMultibrot.CanonicalWinding
public import GeneralMultibrot.BoundedCoverWidth
public import GeneralMultibrot.CanonicalActualAnnularChart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_signed_vertical_strip_height_le {h k:ℝ}{g:ℂ→ℂ}{n:ℤ}
    (hh:0<h)(hn:n≠0)(hg:DifferentiableOn ℂ g (verticalStrip h))
    (hm:MapsTo g (verticalStrip h) (verticalStrip k))
    (hp:∀z∈verticalStrip h,g (z+I)=g z+(n:ℂ)*I):h≤k:=by
  by_cases hn':0<n
  · have hnR:0<(n:ℝ):=by exact_mod_cast hn'
    have hn1:1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
    have H:=strip_degree_bound hh hnR hg hm (fun z hz=>by simpa only [Complex.ofReal_intCast] using hp z hz)
    nlinarith [mul_nonneg (sub_nonneg.mpr hn1) hh.le]
  · have hnR:0<((-n:ℤ):ℝ):=by exact_mod_cast (show 0< -n by omega)
    have hn1:1≤((-n:ℤ):ℝ):=by exact_mod_cast (show 1≤ -n by omega)
    let U:ℂ→ℂ:=fun z=>(k:ℂ)-g z
    have hUd:DifferentiableOn ℂ U (verticalStrip h):=
      (show DifferentiableOn ℂ (fun _:ℂ=>(k:ℂ)) (verticalStrip h) from differentiableOn_const _).sub hg
    have hUm:MapsTo U (verticalStrip h) (verticalStrip k):=by
      intro z hz
      have H:=hm hz
      change 0<(g z).re∧(g z).re<k at H
      change 0<((k:ℂ)-g z).re∧((k:ℂ)-g z).re<k
      rw [sub_re,ofReal_re]
      constructor <;> linarith
    have hUp:∀z∈verticalStrip h,U (z+I)=U z+(((-n:ℤ):ℝ):ℂ)*I:=by
      intro z hz
      dsimp[U]
      rw [hp z hz]
      push_cast
      ring
    have H:=strip_degree_bound hh hnR hUd hUm hUp
    nlinarith [mul_nonneg (sub_nonneg.mpr hn1) hh.le]

theorem actual_outer_disk_peripheral_height {G:Set ℂ}{r:ℝ}(hr:0<r)(hr1:r<1)
    (hGn:G.Nonempty)(hGr:G⊆closedBall (0:ℂ) r)
    {P:ℂ→ℂ}{h:ℝ}(A:AF (ball (0:ℂ) 1\G) (outerF (ball (0:ℂ) 1)) P h)
    (hOnto:∀t>0,∃ O∈outerF (ball (0:ℂ) 1),O∩(ball (0:ℂ) 1\G)⊆P '' S (min t h)):
    -Real.log r/(2*π)≤h:=by
  let m:ℝ:=-Real.log r/(2*π)
  let E:ℂ→ℂ:=fun z=>exp (2*(π:ℂ)*I*z)
  have hm:0<m:=div_pos (neg_pos.2 (Real.log_neg hr hr1)) (by positivity)
  have hEd:DifferentiableOn ℂ E (S m):=by dsimp[E];fun_prop
  have hNorm:∀z:ℂ,‖E z‖=Real.exp (-(2*π*z.im)):=by
    intro z
    dsimp[E]
    rw [norm_exp]
    congr 1
    simp [mul_re,mul_im] <;> ring
  have hRad:∀z∈S m,r<‖E z‖∧‖E z‖<1:=by
    intro z hz
    rw [hNorm]
    refine ⟨?_,Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos Real.two_pi_pos hz.1))⟩
    rw [←Real.exp_log hr]
    apply Real.exp_lt_exp.mpr
    have He:2*π*m= -Real.log r:=by dsimp[m];field_simp
    have H:=mul_lt_mul_of_pos_left hz.2 Real.two_pi_pos
    linarith
  have hEm:MapsTo E (S m) (ball (0:ℂ) 1\G):=fun z hz=>
    ⟨mem_ball_zero_iff.2 (hRad z hz).2,fun H=>not_le_of_gt (hRad z hz).1 (mem_closedBall_zero_iff.1 (hGr H))⟩
  have hEp:∀z∈S m,E (z+1)=E z:=by
    intro z hz
    dsimp[E]
    rw [mul_add,exp_add,mul_one,Complex.exp_two_pi_mul_I,mul_one]
  have hEnd:∀O∈outerF (ball (0:ℂ) 1),∃δ>0,∀z∈S m,z.im<δ→E z∈O:=by
    rintro O ⟨C,hCD,hCc,hCO⟩
    by_cases hCn:C.Nonempty
    · obtain ⟨a,ha,hMax⟩:=hCc.exists_isMaxOn hCn continuous_norm.continuousOn
      let t:ℝ:=(1+‖a‖)/2
      have ht:0<t:=by dsimp[t];positivity
      have ht1:t<1:=by dsimp[t];linarith [mem_ball_zero_iff.1 (hCD ha)]
      let δ:ℝ:=-Real.log t/(2*π)
      have hδ:0<δ:=div_pos (neg_pos.2 (Real.log_neg ht ht1)) (by positivity)
      refine ⟨δ,hδ,fun z hz hzi=>hCO ?_⟩
      intro H
      have h1:‖E z‖≤‖a‖:=hMax H
      have h2:t<‖E z‖:=by
        rw [hNorm,←Real.exp_log ht]
        apply Real.exp_lt_exp.2
        have hEq:2*π*δ= -Real.log t:=by dsimp[δ];field_simp
        linarith [mul_lt_mul_of_pos_left hzi Real.two_pi_pos]
      dsimp[t] at h2
      linarith [mem_ball_zero_iff.1 (hCD ha)]
    · exact ⟨1,one_pos,fun z hz hzi=>hCO (fun H=>hCn ⟨_,H⟩)⟩
  obtain ⟨T,n,Td,Tm,Te,Tp,_⟩:=actual_periodic_low_strip_lift hm A hOnto hEd hEm hEp hEnd
  obtain ⟨a,ha⟩:=hGn
  have haR:a∈closedBall (0:ℂ) r:=hGr ha
  let s:ℂ:=(m/2:ℝ)*I
  have hs:s∈S m:=by simp [s,S,hm]
  have hPath:∀t:ℝ,s+(t:ℂ)∈S m:=fun t=>by simpa [S] using hs
  let J:ℝ→ℂ:=fun t=>E (s+(t:ℂ))
  have hJc:ContinuousOn J (Icc (0:ℝ) 1):=hEd.continuousOn.comp (by fun_prop) (fun t _=>hPath t)
  have hJ01:J 0=J 1:=by simpa [J] using (hEp _ hs).symm
  have hWind0:wind J 0=1:=by
    let L:ℝ→ℂ:=fun t=>2*(π:ℂ)*I*(s+(t:ℂ))
    have hL:ContinuousOn L (Icc (0:ℝ) 1):=by dsimp[L];fun_prop
    have hLog:∀t∈Icc (0:ℝ) 1,exp (L t)=J t-0:=by intro t ht;simp [L,J,E]
    have HH:=wind_eq hL hLog
    apply mul_left_cancel₀ (show (2:ℂ)*π*I≠0 from two_pi_I_ne_zero)
    calc
      _=L 1-L 0:=HH.symm
      _=_:=by dsimp[L];push_cast;ring
  have hWind:wind J a=1:=by
    refine (wind_const hJc hJ01 ((convex_closedBall (0:ℂ) r).isPreconnected) ?_ haR
      (mem_closedBall_self hr.le)).trans hWind0
    intro x hx t ht he
    have H:‖x‖≤r:=mem_closedBall_zero_iff.1 hx
    have HE:=hRad _ (hPath t)
    change E (s+(t:ℂ))=x at he
    rw [he] at HE
    exact not_le_of_gt HE.1 H
  have hn:n≠0:=by
    intro he0
    obtain ⟨L,hLd,hLe⟩:=holomorphic_log (isOpen_S h)
      ((convex_S h).isSimplyConnected ⟨(h/2:ℝ)*I,by simp [S,A.h_pos]⟩)
      (A.diff.sub_const a) (fun z hz=>sub_ne_zero.2 (fun he=>(A.maps hz).2 (he.symm ▸ ha)))
    let l:ℝ→ℂ:=fun t=>L (T (s+(t:ℂ)))
    have hlc:ContinuousOn l (Icc (0:ℝ) 1):=
      (hLd.continuousOn.comp Td.continuousOn Tm).comp (by fun_prop) (fun t _=>hPath t)
    have hle:∀t∈Icc (0:ℝ) 1,exp (l t)=J t-a:=by
      intro t ht
      dsimp[l,J]
      rw [hLe _ (Tm (hPath t)),Te _ (hPath t)]
    have hW:=wind_eq hlc hle
    have hT0:T (s+1)=T s:=by simpa [he0] using Tp s hs
    have hL0:l 1=l 0:=by simpa [l] using congrArg L hT0
    rw [hWind,hL0,sub_self,mul_one] at hW
    exact two_pi_I_ne_zero hW.symm
  let g:ℂ→ℂ:=fun z=>-I*T (I*z)
  have hgd:DifferentiableOn ℂ g (verticalStrip m):=
    (differentiableOn_const (-I)).mul (Td.comp (by fun_prop) rotate_to_horizontal)
  have hgm:MapsTo g (verticalStrip m) (verticalStrip h):=fun z hz=>rotate_to_vertical (Tm (rotate_to_horizontal hz))
  have hgp:∀z∈verticalStrip m,g (z+I)=g z+(n:ℂ)*I:=by
    intro z hz
    have hSub:I*z-1∈S m:=by simpa [S] using CanonicalIdeal.add_mem (rotate_to_horizontal hz) (-1:ℤ)
    have H:=Tp _ hSub
    rw [sub_add_cancel] at H
    have He:T (I*z-1)=T (I*z)-(n:ℂ):=by linear_combination -H
    dsimp[g]
    rw [show I*(z+I)=I*z-1 by linear_combination I_sq,He]
    ring
  exact actual_signed_vertical_strip_height_le hm hn hgd hgm hgp

end GeneralMultibrot.ActualNormalizedFilledEnd
