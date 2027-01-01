/-
Private general-degree Multibrot. Topological sewing core for
the genuine log-collar extension. Extend an actual injective
analytic collar by radial cones on both sides. Angular lift
monotonicity on the entire compact collar implies a continuous
inverse along every output direction. The radial coordinate
at fixed output direction is strictly monotone on the collar
by true injectivity and the signs at its two boundary circles;
the cones preserve this at both ends. Thus the extended map
is a genuine plane homeomorphism in logarithmic coordinates.
No global plane injectivity of the PHYSICAL projection is used.
-/
module
public import GeneralMultibrot.AnalyticRingInterpolation

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.ActualLogCollarCone
open GeneralMultibrot.AnalyticRingInterpolation (periodic_real_surjective)
set_option maxHeartbeats 1400000

/-- Continuous strict monotone family of complete real
coordinates has a jointly continuous inverse along fibers. -/
theorem continuous_parametric_real_inverse {G:ℝ×ℝ→ℝ}
    (hG:Continuous G) (hMono:∀ s:ℝ,StrictMono (fun t:ℝ=>G (s,t)))
    (hSurj:∀ s:ℝ,Surjective (fun t:ℝ=>G (s,t))) :
    ∃ T:ℝ×ℝ→ℝ,Continuous T ∧
      (∀s v,G (s,T (s,v))=v)∧∀s t,T (s,G (s,t))=t := by
  classical
  let T:ℝ×ℝ→ℝ:=fun p=>invFun (fun t:ℝ=>G (p.1,t)) p.2
  have hRight(s v:ℝ):G (s,T (s,v))=v:=(rightInverse_invFun (hSurj s)) v
  have hLeft(s t:ℝ):T (s,G (s,t))=t:=(hMono s).injective ((hRight s (G (s,t))))
  refine ⟨T,?_,hRight,hLeft⟩
  rw [continuous_iff_continuousAt]
  intro p
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro l hl
    have hlt:G (p.1,l)<p.2:=(hMono p.1 hl).trans_eq (hRight p.1 p.2)
    have hO:IsOpen {w:ℝ×ℝ| G (w.1,l)<w.2}:=
      isOpen_lt (hG.comp (continuous_fst.prodMk continuous_const)) continuous_snd
    filter_upwards [hO.mem_nhds hlt] with w hw
    have hlt':G (w.1,l)<G (w.1,T (w.1,w.2)):=by rwa [hRight]
    exact (hMono w.1).lt_iff_lt.mp hlt'
  · intro r hr
    have hlt:p.2<G (p.1,r):=(hRight p.1 p.2).symm.trans_lt (hMono p.1 hr)
    have hO:IsOpen {w:ℝ×ℝ| w.2<G (w.1,r)}:=
      isOpen_lt continuous_snd (hG.comp (continuous_fst.prodMk continuous_const))
    filter_upwards [hO.mem_nhds hlt] with w hw
    have hlt':G (w.1,T (w.1,w.2))<G (w.1,r):=by rwa [hRight]
    exact (hMono w.1).lt_iff_lt.mp hlt'

def clamp (a b s:ℝ):ℝ:=max a (min b s)
lemma clamp_mem {a b:ℝ} (hab:a≤b) (s:ℝ):clamp a b s∈Icc a b:=
  ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
lemma clamp_eq {a b s:ℝ} (hs:s∈Icc a b):clamp a b s=s:=by
  unfold clamp;rw [min_eq_right hs.2,max_eq_right hs.1]
lemma clamp_le_left {a b s:ℝ} (hab:a≤b)(hs:s≤a):clamp a b s=a:=by
  unfold clamp;rw [min_eq_right (hs.trans hab),max_eq_left hs]
lemma clamp_ge_right {a b s:ℝ} (hab:a≤b)(hs:b≤s):clamp a b s=b:=by
  unfold clamp;rw [min_eq_left hs,max_eq_right hab]
lemma clamp_continuous(a b:ℝ):Continuous (clamp a b):=continuous_const.max (continuous_const.min continuous_id)
lemma clamp_mono(a b:ℝ):Monotone (clamp a b):=fun s t h=>max_le_max_left _ (min_le_min_left _ h)

lemma remainder_mono {a b:ℝ}(hab:a≤b):Monotone (fun s:ℝ=>s-clamp a b s):=by
  intro s t hst
  change s-clamp a b s≤t-clamp a b t
  by_cases hs:s≤a
  · rw [clamp_le_left hab hs]
    by_cases ht:t≤a
    · rw [clamp_le_left hab ht];linarith
    by_cases ht':t≤b
    · rw [clamp_eq ⟨le_of_not_ge ht,ht'⟩];linarith
    · rw [clamp_ge_right hab (le_of_not_ge ht')];linarith
  · by_cases hs':s≤b
    · rw [clamp_eq ⟨le_of_not_ge hs,hs'⟩]
      by_cases ht:t≤b
      · rw [clamp_eq ⟨(le_of_not_ge hs).trans hst,ht⟩]
        simp
      · rw [clamp_ge_right hab (le_of_not_ge ht)];linarith
    · rw [clamp_ge_right hab (le_of_not_ge hs'),clamp_ge_right hab ((le_of_not_ge hs').trans hst)]
      linarith

def pt (s t:ℝ):ℂ:=(s:ℂ)+(t:ℂ)*I
@[simp] theorem pt_re (s t:ℝ):(pt s t).re=s:=by simp [pt]
@[simp] theorem pt_im (s t:ℝ):(pt s t).im=t:=by simp [pt]
@[simp] theorem pt_self (z:ℂ):pt z.re z.im=z:=Complex.re_add_im z
lemma pt_continuous : Continuous (fun p:ℝ×ℝ=>pt p.1 p.2):=by unfold pt;fun_prop

/-- A genuine normalized lifted annular collar, with both
radial edges strictly on opposite sides of the unit circle. -/
structure LogCollar (a b:ℝ) (F:ℂ→ℂ) : Prop where
  hab:a<b
  continuous:ContinuousOn F {z:ℂ|z.re∈Icc a b}
  injective:InjOn F {z:ℂ|z.re∈Icc a b}
  period:∀z, z.re∈Icc a b→F (z+I)=F z+I
  angular:∀s∈Icc a b,StrictMono (fun t:ℝ=>(F (pt s t)).im)
  left:∀t:ℝ,(F (pt a t)).re<0
  right:∀t:ℝ,0<(F (pt b t)).re

def extend (a b:ℝ) (F:ℂ→ℂ) (z:ℂ):ℂ:=
  F (pt (clamp a b z.re) z.im)+(z.re-clamp a b z.re:ℝ)
namespace LogCollar
variable {a b:ℝ}{F:ℂ→ℂ}(C:LogCollar a b F)
include C
lemma extend_eq {z:ℂ}(hz:z.re∈Icc a b):extend a b F z=F z:=by
  simp [extend,clamp_eq hz]
lemma extend_continuous:Continuous (extend a b F):=by
  have hc:Continuous (fun z:ℂ=>pt (clamp a b z.re) z.im):=
    pt_continuous.comp (((clamp_continuous a b).comp continuous_re).prodMk continuous_im)
  exact (C.continuous.comp_continuous hc (fun z=>by simpa using clamp_mem C.hab.le z.re)).add
    (continuous_ofReal.comp (continuous_re.sub ((clamp_continuous a b).comp continuous_re)))
lemma extend_im (s t:ℝ):(extend a b F (pt s t)).im=(F (pt (clamp a b s) t)).im:=by simp [extend]
lemma extend_re (s t:ℝ):(extend a b F (pt s t)).re=(F (pt (clamp a b s) t)).re+(s-clamp a b s):=by simp [extend]
lemma extend_period (z:ℂ):extend a b F (z+I)=extend a b F z+I:=by
  have he:pt (clamp a b z.re) (z.im+1)=pt (clamp a b z.re) z.im+I:=by unfold pt;push_cast;ring
  simp only [extend,add_re,I_re,add_zero,add_im,I_im,he]
  rw [C.period _ (by simpa using clamp_mem C.hab.le z.re)]
  ring
lemma extend_angular(s:ℝ):StrictMono (fun t:ℝ=>(extend a b F (pt s t)).im):=by
  simp only [C.extend_im];exact C.angular _ (clamp_mem C.hab.le s)
lemma extend_angular_surj(s:ℝ):Surjective (fun t:ℝ=>(extend a b F (pt s t)).im):=by
  apply periodic_real_surjective ((continuous_im.comp C.extend_continuous).comp
    (pt_continuous.comp (continuous_const.prodMk continuous_id)))
  intro t
  change (extend a b F (pt s (t+1))).im=(extend a b F (pt s t)).im+1
  have he:pt s (t+1)=pt s t+I:=by unfold pt;push_cast;ring
  rw [he,C.extend_period,add_im,I_im]

/-- True global logarithmic collar completion by explicit
cones. The proof constructs both angular and radial inversion
jointly, not solely existence of an inverse at each point. -/
theorem actual_global_log_collar_homeomorph :
    ∃ E:ℂ≃ₜℂ,∀z,E z=extend a b F z := by
  let V:ℝ×ℝ→ℝ:=fun p=>(extend a b F (pt p.1 p.2)).im
  have hV:Continuous V:=continuous_im.comp (C.extend_continuous.comp pt_continuous)
  obtain ⟨T,hT,hTR,hTL⟩:=continuous_parametric_real_inverse hV C.extend_angular C.extend_angular_surj
  let U:ℝ×ℝ→ℝ:=fun p=>(extend a b F (pt p.1 (T p))).re
  have hU:Continuous U:=continuous_re.comp (C.extend_continuous.comp
    (pt_continuous.comp (continuous_fst.prodMk hT)))
  have hTC(s v:ℝ):T (s,v)=T (clamp a b s,v):=by
    apply (C.extend_angular s).injective
    change V (s,T (s,v))=V (s,T (clamp a b s,v))
    rw [hTR]
    exact (hTR (clamp a b s) v).symm.trans (by
      change (extend a b F (pt (clamp a b s) (T (clamp a b s,v)))).im =
        (extend a b F (pt s (T (clamp a b s,v)))).im
      rw [C.extend_im,C.extend_im,clamp_eq (clamp_mem C.hab.le s)])
  have hUC(s v:ℝ):U (s,v)=U (clamp a b s,v)+(s-clamp a b s):=by
    change (extend a b F (pt s (T (s,v)))).re=
      (extend a b F (pt (clamp a b s) (T (clamp a b s,v)))).re+_
    rw [C.extend_re,C.extend_re,hTC,clamp_eq (clamp_mem C.hab.le s),sub_self,add_zero]
  have hUmon(v:ℝ):StrictMonoOn (fun s=>U (s,v)) (Icc a b):=by
    have hc:(Continuous (fun s=>U (s,v))):=hU.comp (continuous_id.prodMk continuous_const)
    have hInj:InjOn (fun s=>U (s,v)) (Icc a b):=by
      intro s hs t ht he
      have hFs:extend a b F (pt s (T (s,v)))=F (pt s (T (s,v))):=C.extend_eq (by simpa)
      have hFt:extend a b F (pt t (T (t,v)))=F (pt t (T (t,v))):=C.extend_eq (by simpa)
      have hEq:F (pt s (T (s,v)))=F (pt t (T (t,v))):=by
        rw [←hFs,←hFt]
        exact Complex.ext he ((hTR s v).trans (hTR t v).symm)
      simpa using congrArg Complex.re (C.injective (by simpa) (by simpa) hEq)
    have hAb:U (a,v)<U (b,v):=by
      change (extend a b F (pt a (T (a,v)))).re<(extend a b F (pt b (T (b,v)))).re
      rw [C.extend_eq (by simpa using (show a∈Icc a b from ⟨le_rfl,C.hab.le⟩)),
        C.extend_eq (by simpa using (show b∈Icc a b from ⟨C.hab.le,le_rfl⟩))]
      exact (C.left _).trans (C.right _)
    exact ContinuousOn.strictMonoOn_of_injOn_Icc C.hab.le hAb.le hc.continuousOn hInj
  have hUstrict(v:ℝ):StrictMono (fun s=>U (s,v)):=by
    intro s t hst
    change U (s,v)<U (t,v)
    rw [hUC s v,hUC t v]
    have hcl:(clamp a b s)≤(clamp a b t):=clamp_mono a b hst.le
    by_cases he:clamp a b s=clamp a b t
    · rw [he]
      linarith
    · exact add_lt_add_of_lt_of_le (hUmon v (clamp_mem C.hab.le s)
        (clamp_mem C.hab.le t) (lt_of_le_of_ne hcl he))
        (remainder_mono C.hab.le hst.le)
  have hUsurj(v:ℝ):Surjective (fun s=>U (s,v)):=by
    intro w
    let l:=a+min 0 (w-U (a,v))
    let r:=b+max 0 (w-U (b,v))
    have hl:l≤a:=by dsimp [l];linarith [min_le_left (0:ℝ) (w-U (a,v))]
    have hr:b≤r:=by dsimp [r];linarith [le_max_left (0:ℝ) (w-U (b,v))]
    have hL:U (l,v)≤w:=by
      rw [hUC l v,clamp_le_left C.hab.le hl]
      dsimp [l];linarith [min_le_right (0:ℝ) (w-U (a,v))]
    have hR:w≤U (r,v):=by
      rw [hUC r v,clamp_ge_right C.hab.le hr]
      dsimp [r];linarith [le_max_right (0:ℝ) (w-U (b,v))]
    obtain ⟨s,_,hs⟩:=intermediate_value_Icc (hl.trans (C.hab.le.trans hr))
      (hU.comp (continuous_id.prodMk continuous_const)).continuousOn (show w∈Icc (U (l,v)) (U (r,v)) from ⟨hL,hR⟩)
    exact ⟨s,hs⟩
  obtain ⟨S,hS,hSR,hSL⟩:=continuous_parametric_real_inverse
    (G:=fun p=>U (p.2,p.1)) (hU.comp (continuous_snd.prodMk continuous_fst)) hUstrict hUsurj
  let H:ℂ→ℂ:=extend a b F
  let G:ℂ→ℂ:=fun w=>pt (S (w.im,w.re)) (T (S (w.im,w.re),w.im))
  have hG:Continuous G:=pt_continuous.comp
    ((hS.comp (continuous_im.prodMk continuous_re)).prodMk
      (hT.comp ((hS.comp (continuous_im.prodMk continuous_re)).prodMk continuous_im)))
  have hHG:Function.RightInverse G H:=by
    intro z
    apply Complex.ext
    · exact hSR z.im z.re
    · exact hTR _ z.im
  have hGH:Function.LeftInverse G H:=by
    intro z
    have hTz:T (z.re,(H z).im)=z.im:=by simpa [V,H] using hTL z.re z.im
    have hUz:U (z.re,(H z).im)=(H z).re:=by
      change (H (pt z.re (T (z.re,(H z).im)))).re=(H z).re
      rw [hTz,pt_self]
    have hSz:S ((H z).im,(H z).re)=z.re:=by
      rw [←hUz];exact hSL _ _
    change pt (S ((H z).im,(H z).re)) (T (S ((H z).im,(H z).re),(H z).im))=z
    rw [hSz,hTz,pt_self]
  exact ⟨⟨⟨H,G,hGH,hHG⟩,C.extend_continuous,hG⟩,fun z=>rfl⟩
end LogCollar
end GeneralMultibrot.ActualLogCollarCone
