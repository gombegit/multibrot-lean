/- An ordinary exterior equipotential neighborhood and a genuine
global smooth cutoff with uniformly bounded energy in its own exterior
scale, independent of the shape of the physical full continuum. -/
module
public import GeneralMultibrot.ActualPhaseAUniqueVisitReturn
public import GeneralMultibrot.ActualPhysicalPullbackModulus
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real ENNReal ContDiff ComplexConjugate
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalGauss
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.UnboundedCuspTheory (lintegral_image_holo)
namespace GeneralMultibrot.ActualCircleEnergySeparation

def roundInside (K:Set ℂ)(θ:ℂ→ℂ)(R:ℝ):Set ℂ:=
  K∪{z:ℂ|z∉K∧‖θ z‖<R}

theorem actual_round_inside_open {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(E:ExteriorPair K φ θ){R:ℝ}(hR:1<R):
    IsOpen (roundInside K θ R):=by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  by_cases h:z∈K
  · filter_upwards [E.near h hR] with w hw
    by_cases h':w∈K
    · exact Or.inl h'
    · exact Or.inr ⟨h',hw h'⟩
  · have hzN:‖θ z‖<R:=by rcases hz with hz|hz;exact False.elim (h hz);exact hz.2
    have hθ:ContinuousAt θ z:=E.theta_diff.continuousOn.continuousAt (hK.isClosed.isOpen_compl.mem_nhds h)
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds h,hθ.norm.eventually_lt_const hzN] with w hwK hw
    exact Or.inr ⟨hwK,hw⟩

theorem actual_round_inside_eq {K:Set ℂ}{φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)(R:ℝ):
    roundInside K θ R=K∪φ '' {w:ℂ|1<‖w‖∧‖w‖<R}:=by
  ext z
  constructor
  · rintro (hz|⟨hz,hR⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨θ z,⟨E.theta_maps hz,hR⟩,E.right z hz⟩
  · rintro (hz|⟨w,hw,rfl⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨E.phi_maps hw.1,by rw [E.left w hw.1];exact hw.2⟩

theorem actual_round_inside_full {K:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ){R:ℝ}(hR:1<R):IsPreconnected (roundInside K θ R)ᶜ:=by
  let A: Set ℂ:={w|R≤‖w‖}
  have hAe:A⊆exterior:=fun w hw=>hR.trans_le hw
  have hEq:(roundInside K θ R)ᶜ=φ '' A:=by
    ext z;constructor
    · intro hz
      have hzk:z∈Kᶜ:=fun h=>hz (Or.inl h)
      exact ⟨θ z,not_lt.1 (fun h=>hz (Or.inr ⟨hzk,h⟩)),E.right z hzk⟩
    · rintro ⟨w,hw,rfl⟩ (hk|⟨hk,h⟩)
      · exact E.phi_maps (hAe hw) hk
      · rw [E.left w (hAe hw)] at h
        exact (not_lt.2 hw) h
  let S:Set (ℝ × ℂ):=Ici R ×ˢ sphere 0 1
  let g:ℝ × ℂ→ℂ:=fun t=>(t.1:ℂ)*t.2
  have hS:IsPreconnected S:=isPreconnected_Ici.prod
    (isPreconnected_sphere (by rw [Complex.rank_real_complex];norm_num) 0 1)
  have hg:Continuous g:=(Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd
  have hAeq:g '' S=A:=by
    ext w
    constructor
    · rintro ⟨⟨r,u⟩,h,rfl⟩
      change R≤‖(r:ℂ)*u‖
      rw [norm_mul,norm_real,Real.norm_of_nonneg (zero_le_one.trans (hR.le.trans h.1)),
        mem_sphere_zero_iff_norm.1 h.2,mul_one]
      exact h.1
    · intro hw
      have hn:0<‖w‖:=one_pos.trans (hR.trans_le hw)
      refine ⟨⟨‖w‖,w/(‖w‖:ℂ)⟩,⟨hw,?_⟩,?_⟩
      · rw [mem_sphere_zero_iff_norm,norm_div,norm_real,Real.norm_of_nonneg hn.le,div_self hn.ne']
      · dsimp [g]; field_simp [ofReal_ne_zero.2 hn.ne'] <;> ring
  rw [hEq]
  exact ((hAeq ▸ hS.image g hg.continuousOn)).image _ (E.phi_diff.continuousOn.mono hAe)

def roundStep (R:ℝ)(w:ℂ):ℝ:=
  Real.smoothTransition ((R^2-‖w‖^2)/((R^2-1)/2))

def roundPhysicalCut (K:Set ℂ)(θ:ℂ→ℂ)(R:ℝ)(z:ℂ):ℝ:=by
  classical
  exact if z∈K then 1 else roundStep R (θ z)

theorem roundStep_one {R:ℝ}(hR:1<R){w:ℂ}(hw:‖w‖^2≤(R^2+1)/2):
    roundStep R w=1:=by
  apply Real.smoothTransition.one_of_one_le
  have hs:0<(R^2-1)/2:=by nlinarith
  exact (le_div_iff₀ hs).2 (by linarith)

theorem roundStep_zero {R:ℝ}(hR:1<R){w:ℂ}(hw:R≤‖w‖):roundStep R w=0:=by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg w]) (by nlinarith)

theorem roundStep_contDiff (R:ℝ):ContDiff ℝ 1 (roundStep R):=by
  have hNorm:ContDiff ℝ 1 (fun w:ℂ=>‖w‖^2):=by
    have he:(fun w:ℂ=>‖w‖^2)=fun w=>w.re^2+w.im^2:=by
      funext w;rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring
    rw [he]
    exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hNorm).div_const _)

theorem actual_round_physical_cut_contDiff {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(E:ExteriorPair K φ θ){R:ℝ}(hR:1<R):
    ContDiff ℝ 1 (roundPhysicalCut K θ R):=by
  refine contDiff_iff_contDiffAt.2 fun z=>?_
  by_cases hz:z∈K
  · have hS:1<Real.sqrt ((R^2+1)/2):=by
      apply (Real.lt_sqrt (by norm_num)).2
      nlinarith
    apply (contDiffAt_const (c:=1)).congr_of_eventuallyEq
    filter_upwards [E.near hz hS] with w hw
    by_cases hk:w∈K
    · simp [roundPhysicalCut,hk]
    · rw [roundPhysicalCut,if_neg hk]
      apply roundStep_one hR
      exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 (hw hk).le |>.trans
        (Real.sq_sqrt (by nlinarith :0≤(R^2+1)/2)).le
  · have hO:IsOpen Kᶜ:=hK.isClosed.isOpen_compl
    have hA:ContDiffAt ℂ 1 θ z:=(E.theta_diff.analyticAt (hO.mem_nhds hz)).contDiffAt
    apply ((roundStep_contDiff R).contDiffAt.comp z (hA.restrict_scalars ℝ)).congr_of_eventuallyEq
    filter_upwards [hO.mem_nhds hz] with w hw
    simp [roundPhysicalCut,show w∉K from hw]

theorem actual_round_physical_cut_zero {K:Set ℂ}{θ:ℂ→ℂ}{R:ℝ}(hR:1<R)
    {z:ℂ}(hz:z∉roundInside K θ R):roundPhysicalCut K θ R z=0:=by
  have hk:z∉K:=fun H=>hz (Or.inl H)
  rw [roundPhysicalCut,if_neg hk]
  exact roundStep_zero hR (not_lt.1 (fun H=>hz (Or.inr ⟨hk,H⟩)))

end GeneralMultibrot.ActualCircleEnergySeparation
