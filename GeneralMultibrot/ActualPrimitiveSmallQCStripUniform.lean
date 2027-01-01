/- The genuine reflected strip pair, normalized at two distinct
points of the actual lower ideal axis, has uniform absolute real
height error on every fixed low band as its distortion tends to one.
The sign of the deck is then forced to be positive. -/
module
public import GeneralMultibrot.ActualPrimitiveReflectedQCPlane
public import GeneralMultibrot.ActualPrimitiveSmallQCCompactness
public import NoWanderingDomains.QC.GeometricToAnalytic.InfinitesimalModulus
public import NoWanderingDomains.QC.Regularity.MetricExtraction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveReflectedQCPlane
open GeneralMultibrot.ActualPrimitiveSmallQCCompactness
open GeneralMultibrot.ActualPrimitiveQCStripBoundaryLimits
open NoWanderingDomains
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.PrimitiveExteriorAccess.ExteriorStrip (shifted_fundamental)
namespace GeneralMultibrot.ActualPrimitiveSmallQCStripUniform
set_option maxHeartbeats 2500000

/-- Uniform low-band closeness, with no assumption on the total height
of the strip beyond the displayed lower bound. -/
theorem actual_small_QC_strip_uniform {ν M η:ℝ}(hν:0<ν) (hM:0<M) (hη:0<η):
    ∃δ>0,∀{h k K:ℝ},ν≤h→0<k→1≤K→K≤1+δ→
      ∀{T R:ℂ→ℂ}{e:ℤ},(e=1∨e=-1)→
      QCStripMap h k ((K-1)/(K+1)) T e→
      QCStripMap k h ((K-1)/(K+1)) R e→
      (∀z∈verticalStrip h,R (T z)=z)→(∀z∈verticalStrip k,T (R z)=z)→
      e=1∧∀z∈verticalStrip h,z.re≤M→|(T z).re-z.re|<η:=by
  let A:=max M (ν/2)
  let ε:=min η (ν/4)
  have hA:0<A:=hM.trans_le (le_max_left _ _)
  have hε:0<ε:=lt_min hη (by positivity)
  obtain ⟨δ,hδ,hId⟩:=actual_small_QC_uniform_identity (isCompact_closedBall (0:ℂ) (A+1)) hε
  refine ⟨δ,hδ,?_⟩
  intro h k K hh hk hK hKδ T R e he P Q hRT hTR
  have hh0:0<h:=hν.trans_le hh
  obtain ⟨H,β,hH,hβ,hHE,hH0,hHI⟩:=actual_QC_reflect_whole_plane hh0 hk hK P Q hRT hTR
  have heC:(e:ℂ)≠0:=by rcases he with h|h <;> simp[h]
  have he2:(e:ℂ)^2=1:=by rcases he with h|h <;> simp[h]
  have heN:‖(e:ℂ)‖=1:=by rcases he with h|h <;> simp[h]
  let C:ℂ→ℂ:=fun z=>I*z+0
  let B:ℂ→ℂ:=fun z=>-(e:ℂ)*I*z+(e:ℂ)*I*H 0
  let E:=B∘H∘C
  have hE0:E 0=0:=by simp only [E, B, C, comp_apply, mul_zero, add_zero]; ring
  have hE1:E 1=1:=by
    dsimp[E,B,C]
    rw[mul_one,add_zero,hHI]
    calc _=(e:ℂ)^2:=by linear_combination -(e:ℂ)^2 * I_sq
      _=1:=he2
  have hDen:0<1-β.normInf:=sub_pos.mpr β.normInf_lt_one
  have hSum:0<β.K+1:=by linarith[β.one_le_K]
  have hβEq:β.K*(1-β.normInf)=1+β.normInf:=by
    rw[BeltramiCoeff.K,div_mul_cancel₀ _ hDen.ne']
  have hNorm:β.normInf≤(β.K-1)/(β.K+1):=by
    rw[le_div_iff₀ hSum];nlinarith
  have hGeomH:IsQCGeometric H β.K:=isQCGeometric_of_isQCAnalytic β.one_le_K hNorm hH
  have hGC:IsQCGeometric (H∘C) β.K:=isQCGeometric_comp_affine hGeomH I_ne_zero 0
  have hGE:IsQCGeometric E β.K:=isQCGeometric_affine_comp hGC (mul_ne_zero (neg_ne_zero.2 heC) I_ne_zero)
  have hGeom:=actual_geom_QC_mono hGE (hβ.trans hKδ)
  have hClose:∀w∈verticalStrip h,w.re≤A→|(T w).re-(e:ℝ)*w.re|<ε:=by
    intro w hw hwa
    obtain ⟨n,hn,hn'⟩:=shifted_fundamental 0 w.im
    let v:=w-(n:ℂ)*I
    have hv:v∈verticalStrip h:=by simpa[v,verticalStrip] using hw
    have hvr:v.re=w.re:=by simp[v]
    have hvi:0≤v.im∧v.im≤1:=by simp[v];push_cast at hn';constructor<;>linarith
    have hRe:(T w).re=(T v).re:=by
      rw[show w=v+(n:ℂ)*I by dsimp[v];ring,P.deck _ hv n];simp
    have hVnorm:‖v‖≤A+1:=by
      rw[←Complex.re_add_im v]
      calc ‖(v.re:ℂ)+(v.im:ℂ)*I‖≤‖(v.re:ℂ)‖+‖(v.im:ℂ)*I‖:=norm_add_le _ _
        _=v.re+v.im:=by simp[norm_mul,abs_of_nonneg hv.1.le,abs_of_nonneg hvi.1]
        _≤A+1:=by linarith
    have hBall:(-I*v)∈closedBall (0:ℂ) (A+1):=by
      rw[mem_closedBall_zero_iff,norm_mul,norm_neg,norm_I,one_mul];exact hVnorm
    have hNear:=hId hGeom hE0 hE1 (-I*v) hBall
    have hEeq:E (-I*v)-(-I*v)=-(e:ℂ)*I*(H v-H 0-(e:ℂ)*v):=by
      dsimp[E,B,C]
      rw[show I*(-I*v)+0=v by rw[←mul_assoc];simp[I_mul_I]]
      linear_combination -(I*v)*he2
    rw[hEeq,norm_mul,norm_mul,norm_neg,heN,norm_I,one_mul,one_mul] at hNear
    have hReB:= (abs_re_le_norm (H v-H 0-(e:ℂ)*v)).trans_lt hNear
    rw[hHE hv,sub_re,sub_re,hH0,sub_zero,mul_re,intCast_re,intCast_im,zero_mul,sub_zero,hvr,←hRe] at hReB
    exact hReB
  have hPositive:e=1:=by
    rcases he with hSign|hSign
    · exact hSign
    · exfalso
      let x:ℂ:=(ν/2:ℝ)
      have hx:x∈verticalStrip h:=by change 0<ν/2∧ν/2<h;constructor<;>linarith
      have hxa:x.re≤A:=by simpa only [x, ofReal_re, A] using le_max_right M (ν/2)
      have hB:=hClose x hx hxa
      have hTpos:0<(T x).re:=(P.maps hx).1
      simp only[hSign,Int.cast_neg,Int.cast_one,neg_one_mul,sub_neg_eq_add,x,ofReal_re,abs_of_pos (by positivity:(0:ℝ)<(T x).re+ν/2)] at hB
      linarith[min_le_right η (ν/4)]
  exact ⟨hPositive,fun z hz hzM=>by
    have hh:=hClose z hz (hzM.trans (le_max_left _ _))
    rw[hPositive,Int.cast_one,one_mul] at hh
    exact hh.trans_le (min_le_left _ _)⟩

end GeneralMultibrot.ActualPrimitiveSmallQCStripUniform
