/-
Private general-degree Multibrot. Local, nonperiodic version of the
positive-real-part annular reflection estimate. A quadratic harmonic
barrier on a genuine truncated rectangle yields linear boundary decay,
then the right-half-plane derivative bound gives Lipschitz extension
on every compact interior side interval. No periodicity, LC, or
preexisting complex boundary values.
-/
module
public import GeneralMultibrot.AnalyticStripReflectionBound
public import GeneralMultibrot.CanonicalAnnularCutPartition

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open scoped NNReal
open GeneralMultibrot GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.AnalyticStripReflectionBound GeneralMultibrot.LocalRealMaximum
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualRectangleEndExtension
set_option maxHeartbeats 1900000

/-- Local linear estimate on compact subintervals of a true open
vertical rectangle, using the harmonic polynomial 2w/R−(w/R)^2.
It vanishes at the selected boundary point, is ≥1 on the other
three sides, and is nonnegative everywhere in the rectangle. -/
theorem local_realpart_linear_at_rect_side {f:ℂ→ℂ} {h a b c d:ℝ}
    (hh:0<h) (hac:a<c) (hcd:c<d) (hdb:d<b)
    (hf:DifferentiableOn ℂ f (cutSector h a b))
    (hlow:∀ε>0,∃δ>0,∀z∈cutSector h a b,z.re<δ→(f z).re<ε) :
    ∃ r>0,r<h/2∧∀z∈cutSector r c d,(f z).re≤2*z.re/r := by
  obtain ⟨η,hη,hOne⟩:=hlow 1 one_pos
  let r:=min (min (h/4) (η/2)) (min ((c-a)/2) ((b-d)/2))
  have hr:0<r:=lt_min (lt_min (by positivity) (half_pos hη))
    (lt_min (half_pos (sub_pos.2 hac)) (half_pos (sub_pos.2 hdb)))
  have hrh:r<h/2:=by
    have h1:=min_le_left (min (h/4) (η/2)) (min ((c-a)/2) ((b-d)/2))
    have h2:=min_le_left (h/4) (η/2)
    dsimp [r];linarith
  have hrη:r<η:=by
    have h1:=min_le_left (min (h/4) (η/2)) (min ((c-a)/2) ((b-d)/2))
    have h2:=min_le_right (h/4) (η/2)
    dsimp [r];linarith
  have hra:r<c-a:=by
    have h1:=min_le_right (min (h/4) (η/2)) (min ((c-a)/2) ((b-d)/2))
    have h2:=min_le_left ((c-a)/2) ((b-d)/2)
    dsimp [r];linarith
  have hrb:r<b-d:=by
    have h1:=min_le_right (min (h/4) (η/2)) (min ((c-a)/2) ((b-d)/2))
    have h2:=min_le_right ((c-a)/2) ((b-d)/2)
    dsimp [r];linarith
  refine ⟨r,hr,hrh,?_⟩
  intro z hz
  by_contra! hbad
  let y:=z.im
  let ε:=((f z).re-2*z.re/r)/2
  have hε:0<ε:=by dsimp [ε];linarith
  obtain ⟨δ,hδ,hBelow⟩:=hlow ε hε
  let t:=min δ z.re/2
  have ht:0<t:=half_pos (lt_min hδ hz.1.1)
  have htz:t<z.re:=by dsimp [t];linarith [min_le_right δ z.re,hz.1.1]
  have htδ:t<δ:=by dsimp [t];linarith [min_le_left δ z.re]
  have htr:t<r:=htz.trans hz.1.2
  let D:=Ioo t r ×ℂ Ioo (y-r) (y+r)
  have hD:IsOpen D:=isOpen_Ioo.reProdIm isOpen_Ioo
  have hCl:closure D=Icc t r ×ℂ Icc (y-r) (y+r):=by
    rw [show D=Ioo t r ×ℂ Ioo (y-r) (y+r) from rfl,closure_reProdIm,closure_Ioo htr.ne,closure_Ioo (by linarith: y-r≠y+r)]
  have hDsub:closure D⊆cutSector h a b:=by
    intro w hw
    rw [hCl] at hw
    obtain ⟨hwx,hwy⟩:=mem_reProdIm.1 hw
    exact ⟨⟨ht.trans_le hwx.1,hwx.2.trans_lt (by linarith)⟩,
      ⟨by dsimp [y] at hwy;linarith [hz.2.1,hwy.1],by dsimp [y] at hwy;linarith [hz.2.2,hwy.2]⟩⟩
  have hDb:IsBounded D:=(show IsCompact (Icc t r ×ℂ Icc (y-r) (y+r)) from isCompact_Icc.reProdIm isCompact_Icc).isBounded.subset
    (fun w hw=>hCl ▸ subset_closure hw)
  let P:=fun w:ℂ=>2*((w-(y:ℂ)*I)/(r:ℂ))-((w-(y:ℂ)*I)/(r:ℂ))^2
  let F:=fun w=>f w-P w
  have hPr(w:ℂ):(P w).re=2*(w.re/r)-(w.re/r)^2+((w.im-y)/r)^2:=by
    dsimp [P]
    simp [Complex.sub_re,Complex.mul_re,Complex.div_ofReal_re,pow_two,Complex.sub_im,Complex.mul_im,Complex.div_ofReal_im]
    ring
  have hFd:DifferentiableOn ℂ F (closure D):=(hf.mono hDsub).sub (by dsimp [P];fun_prop)
  have hLoc:LocalRealPartOn (fun w=>(F w).re) D:=fun w hw=>⟨D,hD,hw,Subset.rfl,F,hFd.mono subset_closure,fun _ _=>rfl⟩
  have hFr:∀w∈frontier D,(F w).re≤ε:=by
    intro w hw
    have hwCl:=frontier_subset_closure hw
    have hwS:=hDsub hwCl
    have hwN:w∉D:=(hD.frontier_eq ▸ hw).2
    rw [hCl] at hwCl
    obtain ⟨hx,hy⟩:=mem_reProdIm.1 hwCl
    rcases hx.1.eq_or_lt with he|htw
    · have hsmall:=hBelow w hwS (by rw [←he];exact htδ)
      have hv:0≤w.re/r:=div_nonneg (ht.le.trans hx.1) hr.le
      have hv1:w.re/r≤1:=(div_le_one hr).2 hx.2
      have hprod:=mul_nonneg hv (by linarith : 0≤2-w.re/r)
      change (f w).re-(P w).re≤ε
      rw [hPr]
      nlinarith [sq_nonneg ((w.im-y)/r)]
    · have hOther:w.re=r∨w.im=y-r∨w.im=y+r:=by
        rcases hx.2.eq_or_lt with he|he
        · exact Or.inl he
        rcases hy.1.eq_or_lt with he'|he'
        · exact Or.inr (Or.inl he'.symm)
        rcases hy.2.eq_or_lt with he''|he''
        · exact Or.inr (Or.inr he'')
        exact (hwN (mem_reProdIm.2 ⟨⟨htw,he⟩,⟨he',he''⟩⟩)).elim
      have hOne':(f w).re<1:=hOne w hwS (hx.2.trans_lt hrη)
      have hv:0≤w.re/r:=div_nonneg (ht.le.trans hx.1) hr.le
      have hv1:w.re/r≤1:=(div_le_one hr).2 hx.2
      have hprod:=mul_nonneg hv (by linarith : 0≤2-w.re/r)
      have hP:1≤(P w).re:=by
        rw [hPr]
        rcases hOther with he|he|he
        · rw [he,div_self hr.ne'];nlinarith [sq_nonneg ((w.im-y)/r)]
        · rw [he,show (y-r-y)/r=(-1:ℝ) by field_simp [hr.ne'];ring];nlinarith
        · rw [he,show (y+r-y)/r=(1:ℝ) by field_simp [hr.ne'];ring];nlinarith
      change (f w).re-(P w).re≤ε
      linarith
  have hzD:z∈D:=mem_reProdIm.2 ⟨⟨htz,hz.1.2⟩,by dsimp [y];constructor <;> linarith⟩
  have hzBound:=localRealPart_le_on_closure hD hDb
    (continuous_re.comp_continuousOn hFd.continuousOn) hLoc hFr z (subset_closure hzD)
  change (f z).re-(P z).re≤ε at hzBound
  rw [hPr] at hzBound
  dsimp [y,ε] at hzBound
  simp only [sub_self,zero_div,zero_pow (by norm_num: (2:ℕ)≠0),add_zero] at hzBound
  ring_nf at hzBound hbad
  nlinarith [sq_nonneg (z.re*r⁻¹)]

/-- Actual complex continuous extension on every compact interior
subinterval of the lower side. Positivity and the right-half-plane
Schwarz estimate bound all genuine derivatives uniformly near it. -/
theorem actual_positive_rectangle_side_extension {f:ℂ→ℂ} {h a b c d:ℝ}
    (hh:0<h) (hac:a<c) (hcd:c<d) (hdb:d<b)
    (hf:DifferentiableOn ℂ f (cutSector h a b)) (hPos:∀z∈cutSector h a b,0<(f z).re)
    (hlow:∀ε>0,∃δ>0,∀z∈cutSector h a b,z.re<δ→(f z).re<ε) :
    ∃ r>0,r<h∧∃F:ℂ→ℂ,Continuous F∧EqOn F f (cutSector r c d)∧
      (∀s∈Ioo c d,(F ((s:ℂ)*I)).re=0)∧
      ∀s∈Ioo c d,Tendsto f (𝓝[cutSector h a b] ((s:ℂ)*I)) (𝓝 (F ((s:ℂ)*I))) := by
  obtain ⟨r,hr,hrh,hLin⟩:=local_realpart_linear_at_rect_side hh hac hcd hdb hf hlow
  let k:=min (r/2) (min (c-a) (b-d))
  have hk:0<k:=lt_min (half_pos hr) (lt_min (sub_pos.2 hac) (sub_pos.2 hdb))
  have hkr:k<r:=(min_le_left _ _).trans_lt (half_lt_self hr)
  have hkh:k<h:=by linarith
  have hkc:k≤c-a:=(min_le_right _ _).trans (min_le_left _ _)
  have hkd:k≤b-d:=(min_le_right _ _).trans (min_le_right _ _)
  have hSub:cutSector k c d⊆cutSector h a b:=fun z hz=>⟨⟨hz.1.1,hz.1.2.trans hkh⟩,⟨hac.trans hz.2.1,hz.2.2.trans hdb⟩⟩
  have hDer:∀z∈cutSector k c d,‖deriv f z‖≤8/r:=by
    intro z hz
    let ρ:=z.re/2
    have hρ:0<ρ:=half_pos hz.1.1
    have hBall:ball z ρ⊆cutSector h a b:=by
      intro w hw
      have hd:=mem_ball.1 hw
      rw [dist_eq_norm] at hd
      have hxr:=abs_re_le_norm (w-z)
      have hxi:=abs_im_le_norm (w-z)
      rw [sub_re] at hxr
      rw [sub_im] at hxi
      have hx:=abs_lt.1 (hxr.trans_lt hd)
      have hy:=abs_lt.1 (hxi.trans_lt hd)
      dsimp [ρ] at hx hy
      exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2,hkr,hrh]⟩,
        ⟨by linarith [hz.2.1,hz.1.2,hkc],by linarith [hz.2.2,hz.1.2,hkd]⟩⟩
    have h:=right_half_plane_deriv_bound hρ (hf.mono hBall) (fun _ hw=>hPos _ (hBall hw))
    have hL:=hLin z ⟨⟨hz.1.1,hz.1.2.trans hkr⟩,hz.2⟩
    dsimp [ρ] at h
    have h':‖deriv f z‖*z.re≤(8/r)*z.re:=by ring_nf at h hL ⊢;linarith
    exact le_of_mul_le_mul_right h' hz.1.1
  let C:ℝ≥0:=⟨8/r,by positivity⟩
  have hLip:LipschitzOnWith C f (cutSector k c d):=by
    apply (cutSector_convex _ _ _).lipschitzOnWith_of_nnNorm_deriv_le
    · intro z hz
      exact hf.differentiableAt ((cutSector_open _ _ _).mem_nhds (hSub hz))
    · intro z hz
      exact_mod_cast hDer z hz
  obtain ⟨F,hFL,hF⟩:=hLip.extend_finite_dimension
  have hFc:Continuous F:=hFL.continuous
  have hAxis(s:ℝ)(hs:s∈Ioo c d):((s:ℂ)*I)∈closure (cutSector k c d):=by
    have hz:(0:ℝ)∈closure (Ioo 0 k):=by rw [closure_Ioo hk.ne];exact ⟨le_rfl,hk.le⟩
    let P:=fun t:ℝ=>(t:ℂ)+(s:ℂ)*I
    have he:=mem_closure_image (show Continuous P by dsimp [P];fun_prop).continuousAt hz
    have hP:P '' Ioo 0 k⊆cutSector k c d:=by
      rintro _ ⟨t,ht,rfl⟩
      exact ⟨by simpa [P,verticalStrip] using ht,by simpa [P] using hs⟩
    simpa [P] using closure_mono hP he
  have hZero(s:ℝ)(hs:s∈Ioo c d):(F ((s:ℂ)*I)).re=0:=by
    let J:Set ℂ:={z|0≤(F z).re∧(F z).re≤2*z.re/r}
    have hJ:IsClosed J:=(isClosed_le continuous_const (continuous_re.comp hFc)).inter
      (isClosed_le (continuous_re.comp hFc) ((continuous_const.mul continuous_re).div_const _))
    have hJS:cutSector k c d⊆J:=by
      intro z hz
      change 0≤(F z).re∧(F z).re≤2*z.re/r
      rw [←hF hz]
      exact ⟨(hPos z (hSub hz)).le,hLin z ⟨⟨hz.1.1,hz.1.2.trans hkr⟩,hz.2⟩⟩
    have he:=closure_minimal hJS hJ (hAxis s hs)
    exact le_antisymm (by simpa using he.2) he.1
  refine ⟨k,hk,hkh,F,hFc,hF.symm,hZero,?_⟩
  intro s hs
  have hEv:∀ᶠ z in 𝓝[cutSector h a b] ((s:ℂ)*I),z∈cutSector k c d:=by
    have hN:{z:ℂ|z.re<k∧z.im∈Ioo c d}∈𝓝 ((s:ℂ)*I):=
      (isOpen_lt continuous_re continuous_const |>.inter (isOpen_Ioo.preimage continuous_im)).mem_nhds (by simpa [hk] using hs)
    filter_upwards [nhdsWithin_le_nhds hN,self_mem_nhdsWithin] with z hz hz'
    exact ⟨⟨hz'.1.1,hz.1⟩,hz.2⟩
  have hBase:Tendsto F (𝓝[cutSector h a b] ((s:ℂ)*I)) (𝓝 (F ((s:ℂ)*I))) := hFc.continuousAt.continuousWithinAt
  exact hBase.congr' (hEv.mono fun z hz=>(hF hz).symm)

end GeneralMultibrot.ActualRectangleEndExtension
