/- The metric omega path is pushed outside its ACTUAL ordinary
rim, with fixed endpoints. The clamp changes no point beyond
that rim and moves only in the genuine annulus Kᶜ∩{|θ|≤r}.
If this annulus avoids all positive postcritical marks, the
homotopy preserves full positive-orbit complement, not just
ordinary winding. The same clamp is chosen by physical bush,
so equal low paths of sibling full accesses remain literally
equal after the clamp. -/
module
public import GeneralMultibrot.ActualB13SameDiskCapClass
public import GeneralMultibrot.CanonicalFullContinuumExterior
@[expose] public section
noncomputable section
open Set Topology Metric Complex Function
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 2600000

def actualOrdinaryClamp (φ θ:ℂ→ℂ)(r:ℝ)(z:ℂ):ℂ:=
  φ (((max r ‖θ z‖/‖θ z‖:ℝ):ℂ)*θ z)

theorem actual_ordinary_clamp_fixed {K:Set ℂ}{φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)
    {r:ℝ}{z:ℂ}(hz:z∉K)(hOut:r≤‖θ z‖):
    actualOrdinaryClamp φ θ r z=z:=by
  have hn:‖θ z‖≠0:=(zero_lt_one.trans (E.theta_maps hz)).ne'
  simp[actualOrdinaryClamp,max_eq_right hOut,div_self hn,E.right _ hz]

theorem actual_ordinary_clamp_path {K P:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ){r:ℝ}(hr:1<r)
    (hSafe:∀z∉K,‖θ z‖≤r→z∉P)
    {a b:ℂ}{g:ℝ→ℂ}
    (G:FullPath (Kᶜ∩Pᶜ) a b g)
    (ha:r≤‖θ a‖)(hb:r≤‖θ b‖):
    FullPath ({z|r≤‖θ z‖}∩Kᶜ∩Pᶜ) a b (actualOrdinaryClamp φ θ r∘g)∧
      Lnd (Kᶜ∩Pᶜ) g (actualOrdinaryClamp φ θ r∘g):=by
  let f:ℝ×ℝ→ℂ:=fun z=>θ (g z.2)
  let n:ℝ×ℝ→ℝ:=fun z=>‖f z‖
  let w:ℝ×ℝ→ℝ:=fun z=>(1-z.1)*n z+z.1*max r (n z)
  let v:ℝ×ℝ→ℂ:=fun z=>((w z/n z:ℝ):ℂ)*f z
  let H:=φ∘v
  have hF:ContinuousOn f (I₁×ˢI₁):=E.theta_diff.continuousOn.comp
    (G.1.comp continuous_snd.continuousOn (fun _ hz=>hz.2)) (fun _ hz=>(G.2.1 hz.2).1)
  have hn:ContinuousOn n (I₁×ˢI₁):=hF.norm
  have hW:ContinuousOn w (I₁×ˢI₁):=
    ((continuous_const.sub continuous_fst).continuousOn.mul hn).add
      (continuous_fst.continuousOn.mul (continuousOn_const.sup hn))
  have hN(z:ℝ×ℝ)(hz:z∈I₁×ˢI₁):1<n z:=E.theta_maps (G.2.1 hz.2).1
  have hWlo(z:ℝ×ℝ)(hz:z∈I₁×ˢI₁):n z≤w z:=by
    have ht:=mul_le_mul_of_nonneg_left (le_max_right r (n z)) hz.1.1
    dsimp[w]
    nlinarith
  have hWhi(z:ℝ×ℝ)(hz:z∈I₁×ˢI₁):w z≤max r (n z):=by
    have ht:=mul_le_mul_of_nonneg_left (le_max_right r (n z)) (sub_nonneg.2 hz.1.2)
    dsimp[w]
    nlinarith
  have hV:ContinuousOn v (I₁×ˢI₁):=
    (continuous_ofReal.comp_continuousOn (hW.div hn
      (fun z hz=>(zero_lt_one.trans (hN z hz)).ne'))).mul hF
  have hNorm(z:ℝ×ℝ)(hz:z∈I₁×ˢI₁):‖v z‖=w z:=by
    have hNpos:0<n z:=zero_lt_one.trans (hN z hz)
    have hWpos:0<w z:=hNpos.trans_le (hWlo z hz)
    dsimp[v]
    rw[norm_mul,norm_real,Real.norm_of_nonneg (div_nonneg hWpos.le hNpos.le)]
    change (w z/n z)*n z=w z
    exact div_mul_cancel₀ _ hNpos.ne'
  have hVout(z:ℝ×ℝ)(hz:z∈I₁×ˢI₁):v z∈GeneralMultibrot.ExteriorWinding.exterior:=by
    change 1<‖v z‖
    rw[hNorm z hz]
    exact (hN z hz).trans_le (hWlo z hz)
  have hHc:ContinuousOn H (I₁×ˢI₁):=
    E.phi_diff.continuousOn.comp hV hVout
  have hHn(z:ℝ×ℝ)(hz:z∈I₁×ˢI₁):‖θ (H z)‖=w z:=by
    change ‖θ (φ (v z))‖=w z
    rw[E.left _ (hVout z hz),hNorm z hz]
  have hFix(z:ℝ×ℝ)(hz:z∈I₁×ˢI₁)(h:n z≥r):H z=g z.2:=by
    have e:w z=n z:=by dsimp[w];rw[max_eq_right h];ring
    have hnz:n z≠0:=(zero_lt_one.trans (hN z hz)).ne'
    change φ (((w z/n z:ℝ):ℂ)*θ (g z.2))=g z.2
    rw[e,div_self hnz,ofReal_one,one_mul,E.right _ (G.2.1 hz.2).1]
  have hHmap:MapsTo H (I₁×ˢI₁) (Kᶜ∩Pᶜ):=by
    intro z hz
    have hK:H z∉K:=E.phi_maps (hVout z hz)
    refine ⟨hK,?_⟩
    by_cases hh:r≤n z
    · rw[hFix z hz hh];exact (G.2.1 hz.2).2
    · apply hSafe _ hK
      rw[hHn z hz]
      exact (hWhi z hz).trans (by rw[max_eq_left (lt_of_not_ge hh).le])
  have hZero(t:ℝ)(ht:t∈I₁):H (0,t)=g t:=by
    have hz:(0,t)∈I₁×ˢI₁:=⟨zI,ht⟩
    have e:w (0,t)=n (0,t):=by simp[w]
    have hnz:n (0,t)≠0:=(zero_lt_one.trans (hN _ hz)).ne'
    change φ (((w (0,t)/n (0,t):ℝ):ℂ)*θ (g t))=g t
    rw[e,div_self hnz,ofReal_one,one_mul,E.right _ (G.2.1 ht).1]
  have hOne(t:ℝ)(ht:t∈I₁):H (1,t)=(actualOrdinaryClamp φ θ r∘g) t:=by
    simp[H,v,w,n,f,actualOrdinaryClamp]
  have hEnd0(s:ℝ)(hs:s∈I₁):H (s,0)=a:=by
    have h:r≤n (s,0):=by simpa[n,f,G.2.2.1] using ha
    rw[hFix _ ⟨hs,zI⟩ h,G.2.2.1]
  have hEnd1(s:ℝ)(hs:s∈I₁):H (s,1)=b:=by
    have h:r≤n (s,1):=by simpa[n,f,G.2.2.2] using hb
    rw[hFix _ ⟨hs,oI⟩ h,G.2.2.2]
  have hClass:Lnd (Kᶜ∩Pᶜ) g (actualOrdinaryClamp φ θ r∘g):=
    ⟨H,hHc,hHmap.mono_left (prod_mono_right landed_sub),
      (fun t ht=>⟨hZero t ht,hOne t ht⟩),
      (fun s hs=>⟨(hEnd0 s hs).trans G.2.2.1.symm,(hEnd1 s hs).trans G.2.2.2.symm⟩)⟩
  refine ⟨⟨(hHc.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun t ht=>⟨oI,ht⟩)).congr (fun t ht=>(hOne t ht).symm),?_,
      (hOne 0 zI).symm.trans (hEnd0 1 oI),(hOne 1 oI).symm.trans (hEnd1 1 oI)⟩,hClass⟩
  intro t ht
  have hh:=hHmap (show (1,t)∈I₁×ˢI₁ from ⟨oI,ht⟩)
  rw[hOne t ht] at hh
  have hR:r≤‖θ ((actualOrdinaryClamp φ θ r∘g) t)‖:=by
    rw[←hOne t ht,hHn _ ⟨oI,ht⟩]
    simpa[w] using le_max_left r (n (1,t))
  exact ⟨⟨hR,hh.1⟩,hh.2⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
