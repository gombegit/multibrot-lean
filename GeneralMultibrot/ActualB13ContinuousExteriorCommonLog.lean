/- A single common lifted logarithm of a continuous actual exterior
coordinate with its principal ratio at infinity. This is the
topological version needed for actual hybrid charts; holomorphicity
is neither claimed nor needed. -/
module
public import GeneralMultibrot.CanonicalWinding
public import GeneralMultibrot.ActualArcOrderCore
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open scoped Real
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

def exteriorLogHalf : Set ℂ := {z | 0<z.re}

theorem actual_continuous_exterior_common_log {F:ℂ→ℂ}{a:ℂ}
    (hFc:ContinuousOn F exteriorLogHalf)(hFn:∀z∈exteriorLogHalf,F z≠0)
    (hPeriod:∀z∈exteriorLogHalf,F (z+2*(Real.pi:ℂ)*I)=F z)
    (ha:a≠0)(hRatio:Tendsto (fun z=>F z/exp z) (comap re atTop) (𝓝 a)):
    ∃L:ℂ→ℂ,∃b:ℂ,ContinuousOn L exteriorLogHalf∧
      (∀z∈exteriorLogHalf,exp (L z)=F z)∧
      (∀z∈exteriorLogHalf,L (z+2*(Real.pi:ℂ)*I)=L z+2*(Real.pi:ℂ)*I)∧
      Tendsto (fun z=>L z-z) (comap re atTop) (𝓝 b):=by
  let H:=exteriorLogHalf
  have hHo:IsOpen H:=continuous_re.isOpen_preimage _ isOpen_Ioi
  have hHc:Convex ℝ H:=(convex_Ioi 0).linear_preimage Complex.reLm
  have hHn:(1:ℂ)∈H:=by simp[H,exteriorLogHalf]
  obtain ⟨L,hLc,hLe⟩:=Complex.exists_continuousOn_eqOn_exp_comp
    (hHc.isSimplyConnected ⟨1,hHn⟩) hHo hFc
    (by rintro ⟨z,hz,hzero⟩;exact hFn z hz hzero)
  have hLE:∀z∈H,exp (L z)=F z:=hLe
  let q:ℂ→ℂ:=fun z=>F z/exp z/a
  have hT:Tendsto q (comap re atTop) (𝓝 1):=by
    have HT:Tendsto q (comap re atTop) (𝓝 (a/a)):=hRatio.div_const a
    rwa [div_self ha] at HT
  obtain ⟨R,hR⟩:=eventually_atTop.1 (eventually_comap.1
    (hT.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane)))
  let r:=max 1 R
  let S:Set ℂ:=re ⁻¹'Ioi r
  have hSub:S⊆H:=fun z hz=>lt_of_lt_of_le
    (show 0<r from zero_lt_one.trans_le (le_max_left _ _)) hz.le
  have hSc:Convex ℝ S:=(convex_Ioi r).linear_preimage Complex.reLm
  have hx:((r+1:ℝ):ℂ)∈S:=by change r<r+1;linarith
  have hQs:∀z∈S,q z∈slitPlane:=fun z hz=>hR z.re ((le_max_right _ _).trans hz.le) z rfl
  have hQc:ContinuousOn q S:=((hFc.mono hSub).div continuous_exp.continuousOn
    (fun _ _=>exp_ne_zero _)).div_const _
  let l:ℂ→ℂ:=fun z=>log (q z)+log a
  have hlc:ContinuousOn l S:=(hQc.clog hQs).add_const _
  have hE:∀z∈S,exp (L z-z)=exp (l z):=by
    intro z hz
    rw[exp_sub,hLE _ (hSub hz)]
    dsimp[l,q]
    rw[exp_add,exp_log (slitPlane_ne_zero (hQs z hz)),exp_log ha]
    dsimp[q]
    field_simp
  let x:ℂ:=((r+1:ℝ):ℂ)
  let b:ℂ:=L x-x-l x+log a
  have hEq:∀z∈S,L z-z=log (q z)+b:=by
    intro z hz
    have HE:=CanonicalWinding.log_unique hSc.isPreconnected
      ((hLc.mono hSub).sub continuousOn_id) hlc hE hx hz
    dsimp[b,l] at HE ⊢
    linear_combination HE
  have hS:∀ᶠ z in comap re atTop,z∈S:=by
    exact (show ∀ᶠ z:ℂ in comap re atTop,r<z.re from tendsto_comap.eventually_gt_atTop r)
  have hInf:Tendsto (fun z=>L z-z) (comap re atTop) (𝓝 b):=by
    have HL:Tendsto (fun z=>log (q z)+b) (comap re atTop) (𝓝 (log (1:ℂ)+b)):=
      (hT.clog one_mem_slitPlane).add_const b
    rw[log_one,zero_add] at HL
    exact HL.congr' (hS.mono fun z hz=>(hEq z hz).symm)
  let v:ℂ:=2*(Real.pi:ℂ)*I
  have hvr:v.re=0:=by simp[v,mul_re]
  have hShift:MapsTo (fun z:ℂ=>z+v) H H:=by
    intro z hz
    change 0<(z+v).re
    rw[add_re,hvr,add_zero]
    exact hz
  have hSame:∀z∈H,exp (L (z+v))=exp (L z):=by
    intro z hz
    rw[hLE _ (hShift hz),hLE _ hz]
    exact hPeriod z hz
  have hCons:∀z∈H,L (z+v)-L z=L (1+v)-L 1:=by
    intro z hz
    have H1:=CanonicalWinding.log_unique hHc.isPreconnected
      (hLc.comp (continuous_id.add continuous_const).continuousOn hShift) hLc hSame hHn hz
    change L (z+v)-L (1+v)=L z-L 1 at H1
    linear_combination H1
  have hInfShift:Tendsto (fun z:ℂ=>z+v) (comap re atTop) (comap re atTop):=
    tendsto_comap_iff.2 (tendsto_comap.congr (by
      intro z
      change z.re=(z+v).re
      rw[add_re,hvr,add_zero]))
  have hDiff:Tendsto (fun z=>L (z+v)-L z) (comap re atTop) (𝓝 v):=by
    have HH:=((hInf.comp hInfShift).sub hInf).add_const v
    rw[sub_self,zero_add] at HH
    exact HH.congr (by intro z;dsimp[Function.comp_def];ring)
  have hFilter:∀ᶠ z in comap re atTop,z∈H:=hS.mono fun _ hz=>hSub hz
  have hConst:Tendsto (fun z=>L (z+v)-L z) (comap re atTop) (𝓝 (L (1+v)-L 1)):=
    tendsto_const_nhds.congr' (hFilter.mono fun z hz=>(hCons z hz).symm)
  have hNe:NeBot (comap re atTop):=by
    rw[← map_neBot_iff]
    rw[map_comap_of_surjective (f:=re) (fun x=>⟨(x:ℂ),ofReal_re _⟩)]
    infer_instance
  have hVal:=tendsto_nhds_unique hConst hDiff
  refine ⟨L,b,hLc,hLE,?_,hInf⟩
  intro z hz
  have H1:=hCons z hz
  change L (z+v)=L z+v
  rw[hVal] at H1
  linear_combination H1

end GeneralMultibrot.ActualNormalizedFilledEnd
