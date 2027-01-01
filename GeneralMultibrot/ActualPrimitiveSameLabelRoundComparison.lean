/- Global round comparison constructed from the same actual chart and
source/target hybrid models. Low strict radius maps exterior to exterior
from the single actual separating circle, without requiring arbitrary
boundary accessibility or a global conformal extension of the chart.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveBoettcherExteriorGlobalQC
public import GeneralMultibrot.ActualPrimitiveZeroTwistProductUniqueness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.ActualPrimitiveBoettcherExteriorGlobalQC
open GeneralMultibrot.RigidityLocalQC (qc_comp)
namespace GeneralMultibrot.ActualPrimitiveSameLabelRoundComparison
set_option maxHeartbeats 6500000

theorem actual_homeomorph_outer_radius {A:ℂ≃ₜℂ}(hA:A 0=0)
    {r R:ℝ}(hr:0<r)(hR:0<R)(hSphere:∀w,‖w‖=R → r<‖A w‖):
    ∀w,R≤‖w‖ → r<‖A w‖:=by
  intro w hw
  by_contra hn
  have hAw:‖A w‖≤r:=not_lt.mp hn
  let h (t:ℝ):ℝ:=‖A.symm ((t:ℂ)*A w)‖
  have hh:Continuous h:=by dsimp[h];fun_prop
  have h0:h 0=0:=by
    simp only [h,Complex.ofReal_zero,zero_mul]
    rw [show A.symm 0=0 from (A.symm_apply_eq).2 hA.symm,norm_zero]
  have h1:h 1=‖w‖:=by simp[h]
  obtain ⟨t,ht,hEq⟩:=intermediate_value_Icc zero_le_one hh.continuousOn
    (show R∈Icc (h 0) (h 1) from ⟨h0.symm ▸ hR.le,h1.symm ▸ hw⟩)
  let z:=A.symm ((t:ℂ)*A w)
  have hz:‖z‖=R:=hEq
  have hAz:r<‖A z‖:=hSphere z hz
  have hzBound:‖A z‖≤r:=by
    change ‖A (A.symm ((t:ℂ)*A w))‖≤r
    rw[A.apply_symm_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hAw
  exact (not_lt_of_ge hzBound) hAz

theorem actual_same_label_global_round_comparison
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H₀ H₁ G:ℂ≃ₜℂ}{β₁ βG:BeltramiCoeff}
    (hH₁:IsQCAnalytic H₁ β₁)(hG:IsQCAnalytic G βG)
    (hH10:H₁ 0=0)(hG0:G 0=0)
    {r₀ a:ℝ}(hr₀:1<r₀)(ha:r₀<a)
    {J:ℂ→ℂ}
    (hJ:∀z∉filledJuliaSet d y,a≤‖globalPhi d hd y z‖→J (H₀ z)=G z)
    (hSphere:∀w,‖w‖=a→
      H₁.symm (G (globalChi d hd y w))∉filledJuliaSet d y∧
      r₀<‖globalPhi d hd y (H₁.symm (G (globalChi d hd y w)))‖):
    ∃A:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic A β∧A 0=0∧
      (∀w,a≤‖w‖ → r₀<‖A w‖)∧
      (∀w,a≤‖w‖→A w=globalPhi d hd y
        (H₁.symm (G (globalChi d hd y w))))∧
      ∀z∉filledJuliaSet d y,a≤‖globalPhi d hd y z‖→
        J (H₀ z)=H₁ (globalChi d hd y (A (globalPhi d hd y z))):=by
  obtain ⟨E,βE,βI,hE,hI,hE0,hEx,hEi⟩:=actual_boettcher_QC_extension_pair hd hy hr₀
  have hHome:hH₁.1.1.homeomorph (⇑H₁)=H₁:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨δ,hH₁I⟩:=hH₁.inverse_isQCAnalytic
  rw[hHome] at hH₁I
  obtain ⟨δ₁,hGE⟩:=qc_comp hG hE
  obtain ⟨δ₂,hInner⟩:=qc_comp hH₁I hGE
  obtain ⟨β,hAQC⟩:=qc_comp hI hInner
  let A:=((E.trans G).trans H₁.symm).trans E.symm
  have hA:IsQCAnalytic A β:=hAQC
  have hA0:A 0=0:=by
    change E.symm (H₁.symm (G (E 0)))=0
    have hI0:H₁.symm 0=0:=by apply H₁.injective;rw[H₁.apply_symm_apply,hH10]
    have hEI0:E.symm 0=0:=by apply E.injective;rw[E.apply_symm_apply,hE0]
    rw[hE0,hG0,hI0,hEI0]
  have hSphere' : ∀w,‖w‖=a → r₀<‖A w‖:=by
    intro w hw
    obtain ⟨hNot,hRad⟩:=hSphere w hw
    change r₀<‖E.symm (H₁.symm (G (E w)))‖
    rw[hEx w (hw.symm ▸ ha.le),hEi _ hNot hRad.le]
    exact hRad
  have hFar:∀w,a≤‖w‖ → r₀<‖A w‖:=actual_homeomorph_outer_radius hA0
    (zero_lt_one.trans hr₀) (zero_lt_one.trans (hr₀.trans ha)) hSphere'
  have hChiBack:∀w,a≤‖w‖→ globalChi d hd y (A w)=H₁.symm (G (globalChi d hd y w)):=by
    intro w hw
    rw[←hEx _ (hFar w hw).le]
    change E (E.symm (H₁.symm (G (E w))))=_
    rw[E.apply_symm_apply,hEx _ (ha.le.trans hw)]
  have hPhiBack:∀w,a≤‖w‖→A w=globalPhi d hd y
      (H₁.symm (G (globalChi d hd y w))):=by
    intro w hw
    rw[←hChiBack w hw]
    exact ((globalChart d hd).phi_chi (y,A w) (by
      change Real.exp (greenPotential d y 0)<‖A w‖
      rw[greenPotential_zero_of_mem hd hy,Real.exp_zero];exact hr₀.trans (hFar w hw))).symm
  refine ⟨A,β,hA,hA0,hFar,hPhiBack,?_⟩
  intro z hz hzFar
  have hzInv:globalChi d hd y (globalPhi d hd y z)=z:=
    (globalChart d hd).chi_phi (y,z) (by
      change greenPotential d y 0<greenPotential d y z
      rw[greenPotential_zero_of_mem hd hy]
      exact greenPotential_pos_of_not_mem_filled hd hz)
  rw[hJ z hz hzFar,hChiBack _ hzFar,hzInv,H₁.apply_symm_apply]

/-- Exact d-fold relation is a consequence of the same model
dynamics and actual physical annulus conjugacy, not an extra
conjugacy chosen in logarithmic coordinates. -/
theorem actual_round_power_from_same_label
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H₀ H₁:ℂ≃ₜℂ}{A J f g:ℂ→ℂ}{a ℓ u:ℝ}
    (ha:1<a)(haℓ:a<ℓ)(hPow:a<ℓ^d)
    (hFar:∀w,a≤‖w‖→1<‖A w‖)
    (hJA:∀z∉filledJuliaSet d y,a≤‖globalPhi d hd y z‖→
       J (H₀ z)=H₁ (globalChi d hd y (A (globalPhi d hd y z))))
    (hf:∀w,ℓ<‖w‖→‖w‖<u→f (H₀ (globalChi d hd y w))=
      H₀ (criticalIter d y (globalChi d hd y w)))
    (hg:∀w,ℓ<‖w‖→‖w‖<u→ g (H₁ (globalChi d hd y (A w)))=
      H₁ (criticalIter d y (globalChi d hd y (A w))))
    (hComp:∀w,ℓ<‖w‖→‖w‖<u→
      J (f (H₀ (globalChi d hd y w)))=g (J (H₀ (globalChi d hd y w)))):
    ∀w,ℓ<‖w‖→‖w‖<u→A (w^d)=(A w)^d:=by
  let χ:=globalChi d hd y
  let φ:=globalPhi d hd y
  have hRound (w:ℂ)(hw:1<‖w‖):(y,w)∈dynamicalRound d:=by
    change Real.exp (greenPotential d y 0)<‖w‖
    rwa[greenPotential_zero_of_mem hd hy,Real.exp_zero]
  have hChiOut (w:ℂ)(hw:1<‖w‖):χ w∉filledJuliaSet d y:=by
    have hh:χ w∈{z:ℂ|greenPotential d y 0<greenPotential d y z}:=
      (globalChart d hd).chi_maps (y,w) (hRound w hw)
    rwa[actual_domain_eq_basin d hd hy] at hh
  have hChiPhi (w:ℂ)(hw:1<‖w‖):globalPhi d hd y (globalChi d hd y w)=w:=
    (globalChart d hd).phi_chi (y,w) (hRound w hw)
  have hPowChi (w:ℂ)(hw:1<‖w‖):criticalIter d y (globalChi d hd y w)=globalChi d hd y (w^d):=by
    have hz:=hChiOut w hw
    have hDom:(y,χ w)∈dynamicalDomain d:=by
      change greenPotential d y 0<greenPotential d y (χ w)
      rw[greenPotential_zero_of_mem hd hy]
      exact greenPotential_pos_of_not_mem_filled hd hz
    have hOut:criticalIter d y (χ w)∉filledJuliaSet d y:=fun he=>
      hz (by rw[←preimage_filledJuliaSet hd y];exact he)
    have hDom':(y,criticalIter d y (χ w))∈dynamicalDomain d:=by
      change greenPotential d y 0<greenPotential d y (criticalIter d y (χ w))
      rw[greenPotential_zero_of_mem hd hy]
      exact greenPotential_pos_of_not_mem_filled hd hOut
    have hBack:= (globalChart d hd).chi_phi (y,criticalIter d y (χ w)) hDom'
    change χ (globalPhi d hd y (criticalIter d y (globalChi d hd y w)))=_ at hBack
    have hh:globalPhi d hd y (criticalIter d y (globalChi d hd y w))=(globalPhi d hd y (globalChi d hd y w))^d:=
      (globalChart d hd).conjugacy (y,χ w) hDom
    rw[hh,hChiPhi w hw] at hBack
    exact hBack.symm
  intro w hw₁ hw₂
  have hwA:a≤‖w‖:=(haℓ.trans hw₁).le
  have hw:1<‖w‖:=ha.trans_le hwA
  have hwdA:a≤‖w^d‖:=by
    rw[norm_pow]
    exact hPow.le.trans (pow_le_pow_left₀ (zero_le_one.trans (ha.trans haℓ).le) hw₁.le d)
  have hwd:1<‖w^d‖:=ha.trans_le hwdA
  have he:=hComp w hw₁ hw₂
  rw[hf w hw₁ hw₂,hPowChi w hw,hJA _ (hChiOut _ hwd) (by rwa[hChiPhi _ hwd]),
    hChiPhi _ hwd,hJA _ (hChiOut _ hw) (by rwa[hChiPhi _ hw]),hChiPhi _ hw,
    hg w hw₁ hw₂,hPowChi _ (hFar _ hwA)] at he
  have he':χ (A (w^d))=χ ((A w)^d):=H₁.injective he
  have hAwd:1<‖A (w^d)‖:=hFar _ hwdA
  have hAw:1<‖(A w)^d‖:=by
    rw[norm_pow];exact one_lt_pow₀ (hFar _ hwA) (by omega:d≠0)
  exact (hChiPhi _ hAwd).symm.trans ((congrArg φ he').trans (hChiPhi _ hAw))
end GeneralMultibrot.ActualPrimitiveSameLabelRoundComparison
