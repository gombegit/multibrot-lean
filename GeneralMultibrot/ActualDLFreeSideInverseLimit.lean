/-
DL5 local reflected ordinary-side limit, including its FULL inverse
approach. Actual open mapping prevents a hidden choice of individual
access or deck when the two physical compacts differ.
-/
module
public import GeneralMultibrot.ActualDLFreeSideReflection
public import GeneralMultibrot.CanonicalActualCoarsePrefixMark

@[expose] public section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1300000

/-- An actual analytic reflected local lower side transports FULL
within-strip filters in both directions. The right inverse J is
taken in the real chosen universal deck, not a circular quotient. -/
theorem actual_reflected_inverse_side_limit {H J E:ℂ→ℂ}{a b r k h:ℝ}
    (hr:0<r)(hrh:r<h)(Ed:DifferentiableOn ℂ E (reflBox a b r))
    (Ee:EqOn E H (lowBox a b r))
    (E0:∀x∈Ioo a b,(E (x:ℂ)).im=0)
    (En:∀z∈reflBox a b r,z.im<0→(E z).im<0)
    (Ep:∀z∈reflBox a b r,0<z.im→0<(E z).im)
    (Hj:∀z∈lowBox a b r,J (H z)=z)
    {x:ℝ}(hx:x∈Ioo a b):
    Tendsto H (𝓝[S h] (x:ℂ)) (𝓝 ((E (x:ℂ)).re:ℂ))∧
    Tendsto J (𝓝[S k] ((E (x:ℂ)).re:ℂ)) (𝓝 (x:ℂ)):=by
  let p:ℂ:=(x:ℂ)
  let V:=reflBox a b r
  have hVo:IsOpen V:=reflBox_open _ _ _
  have hp:p∈V:=⟨by simpa [p] using hx,by simp [p,hr]⟩
  have he:E p=((E p).re:ℂ):=by apply Complex.ext <;> simp [p,E0 x hx]
  have hL:Tendsto H (𝓝[S h] p) (𝓝 (E p)):=by
    refine ((Ed.differentiableAt (hVo.mem_nhds hp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hVo.mem_nhds hp),self_mem_nhdsWithin] with z hz hzS
    exact Ee ⟨hz.1,hzS.1,hz.2.2⟩
  have hMap:𝓝 (E p)≤map E (𝓝 p):=by
    apply ((Ed.analyticAt (hVo.mem_nhds hp)).eventually_constant_or_nhds_le_map_nhds).resolve_left
    intro hloc
    have hT:= (actual_lower_strip_radial_tendsto hr x).mono_right nhdsWithin_le_nhds
    have hEv:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),p+(t:ℂ)*Complex.I∈V∧0<(p+(t:ℂ)*Complex.I).im:=by
      filter_upwards [Ioo_mem_nhdsGT hr] with t ht
      exact ⟨⟨by simpa [p] using hx,by simpa [p] using And.intro ((neg_neg_of_pos hr).trans ht.1) ht.2⟩,by simpa [p] using ht.1⟩
    have hC:=hT.eventually hloc
    obtain ⟨t,ht,hEq⟩:=(hEv.and hC).exists
    have hPos:=Ep _ ht.1 ht.2
    rw [hEq,E0 x hx] at hPos
    exact lt_irrefl _ hPos
  refine ⟨he ▸ hL,?_⟩
  rw [←he]
  intro O hO
  have hN:O∩V∈𝓝 p:=inter_mem hO (hVo.mem_nhds hp)
  have hImg:E '' (O∩V)∈𝓝 (E p):=hMap (image_mem_map hN)
  apply mem_of_superset (inter_mem (nhdsWithin_le_nhds hImg) self_mem_nhdsWithin)
  rintro w ⟨⟨z,hz,rfl⟩,hw⟩
  have hzPos:0<z.im:=by
    by_contra! hneg
    rcases lt_or_eq_of_le hneg with hn|hn
    · exact not_lt_of_ge (le_of_lt hw.1) (En _ hz.2 hn)
    · have hzR:z=(z.re:ℂ):=by apply Complex.ext <;> simp [hn]
      have h0:(E z).im=0:=by rw [hzR];exact E0 _ hz.2.1
      linarith [hw.1]
  have hzB:z∈lowBox a b r:=⟨hz.2.1,hzPos,hz.2.2.2⟩
  change J (E z)∈O
  rw [Ee hzB,Hj _ hzB]
  exact hz.1

end GeneralMultibrot.ActualDLRealAttachment
