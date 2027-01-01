/-
Private general-degree Multibrot. Actual finite physical route from the
original periodic-side landing to the genuine fan-tip landing. In the
fine cover a common actual low rectangle joins the old access to the
verified marked fan hop; a positive interior subpath reaches the true
fan-tip ray. The original physical tail, middle fine path and true
reverse fan-tip ray give one actual coarse prefix whose interior
avoids the coarse cusp mark ray. Precise time parametrizations retain
the original lift, the entire physical middle and the tip-ray tail.
-/
module
public import GeneralMultibrot.CanonicalActualCoarsePrefixMark
public import GeneralMultibrot.CanonicalActualMarkedFanHop

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 1800000

/-- Coarse lifts tending to the same finite real lower mark and
projecting to the same actual approach agree on a whole initial germ.
This pins the new constructed prefix to the original coarse lift. -/
theorem actual_same_lower_lift_germ {Y : Set ℂ} {N : Filter ℂ} {P : ℂ→ℂ} {h : ℝ}
    (A : AF Y N P h) {x : ℝ} {ζ ξ : ℝ→ℂ}
    (hζ : Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝[S h] (x:ℂ)))
    (hξ : Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝[S h] (x:ℂ)))
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ),P (ζ t)=P (ξ t)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),ζ t=ξ t := by
  obtain ⟨ε,hε,hInj⟩ := A.inj
  have hz := hζ.eventually self_mem_nhdsWithin
  have hw := hξ.eventually self_mem_nhdsWithin
  have hzL : ∀ᶠ t in 𝓝[>] (0:ℝ),(ζ t).im<ε :=
    ((continuous_im.tendsto _).comp (hζ.mono_right nhdsWithin_le_nhds)).eventually
      (gt_mem_nhds (by simpa using hε))
  have hwL : ∀ᶠ t in 𝓝[>] (0:ℝ),(ξ t).im<ε :=
    ((continuous_im.tendsto _).comp (hξ.mono_right nhdsWithin_le_nhds)).eventually
      (gt_mem_nhds (by simpa using hε))
  have hInterval : Ioo (x-1/3) (x+1/3)∈𝓝 ((x:ℂ).re) := Ioo_mem_nhds (by simp) (by simp)
  have hzR := ((continuous_re.tendsto _).comp (hζ.mono_right nhdsWithin_le_nhds)).eventually hInterval
  have hwR := ((continuous_re.tendsto _).comp (hξ.mono_right nhdsWithin_le_nhds)).eventually hInterval
  filter_upwards [hz,hw,hzL,hwL,hzR,hwR,he] with t hzt hwt hzi hwi hzr hwr het
  obtain ⟨n,hn⟩ := hInj _ hzt _ hwt hzi hwi het
  have hr : (ξ t).re=(ζ t).re+(n:ℝ) := by simpa using congrArg Complex.re hn
  change (ζ t).re∈Ioo (x-1/3) (x+1/3) at hzr
  change (ξ t).re∈Ioo (x-1/3) (x+1/3) at hwr
  have h₁ : (-1:ℝ)<(n:ℝ) := by linarith [hzr.2,hwr.1]
  have h₂ : (n:ℝ)<1 := by linarith [hzr.1,hwr.2]
  have h₁' : -1<n := by exact_mod_cast h₁
  have h₂' : n<1 := by exact_mod_cast h₂
  have h0 : n=0 := by omega
  simpa [h0] using hn.symm

/-- Splice the original completed access, actual middle path and
terminal true fan-tip access while retaining the initial and final
time scales. The middle is entirely in the physical allowed region,
and no contact with the removed old compact bush occurs at interior
times. -/
theorem actual_physical_prefix_three_paths {p z w q : ℂ} {D : Set ℂ}
    (α : Path p z) (μ : Path z w) (ρ : Path w q)
    (hα : ∀ t : I,0<t→α t∈D) (hμ : ∀ t,μ t∈D)
    (hρ : ∀ t : I,t<1→ρ t∈D) :
    ∃ γ : Path p q,(∀ t∈Ioo (0:I) 1,γ t∈D)∧
      (∀ t : ℝ,t≤1/4→γ.extend t=α.extend (4*t))∧
      (∀ t∈Icc (1/4:ℝ) (1/2),γ.extend t=μ.extend (4*t-1))∧
      (∀ t : ℝ,1/2≤t→γ.extend t=ρ.extend (2*t-1)) := by
  let γ := (α.trans μ).trans ρ
  refine ⟨γ,?_,?_,?_,?_⟩
  · intro t ht
    have h0 : 0<(t:ℝ) := ht.1
    have h1 : (t:ℝ)<1 := ht.2
    change ((α.trans μ).trans ρ) t∈D
    rw [Path.trans_apply]
    split_ifs with hh
    · rw [Path.trans_apply]
      split_ifs with hh'
      · exact hα _ (by change 0<2*(2*(t:ℝ));linarith)
      · exact hμ _
    · exact hρ _ (by change 2*(t:ℝ)-1<1;linarith)
  · intro t ht
    change ((α.trans μ).trans ρ).extend t=_
    rw [Path.extend_trans_of_le_half _ _ (by linarith),
      Path.extend_trans_of_le_half _ _ (by linarith)]
    congr 1
    ring
  · intro t ht
    change ((α.trans μ).trans ρ).extend t=_
    rw [Path.extend_trans_of_le_half _ _ ht.2,Path.extend_trans_of_half_le _ _ (by linarith [ht.1])]
    congr 1
    ring
  · exact fun t ht=>Path.extend_trans_of_half_le _ _ ht

/-- The complete actual avoiding prefix physical path has the exact
old and tip ordinary phases. This phase assertion is not assumed of
a generic path selected in the punctured plane. -/
theorem actual_physical_prefix_phase_splice {p z w q : ℂ} {D : Set ℂ} {θ : ℂ→ℂ}
    (α : Path p z) (μ : Path z w) (ρ : Path w q)
    (hα : ∀ t : I,0<t→α t∈D) (hμ : ∀ t,μ t∈D)
    (hρ : ∀ t : I,t<1→ρ t∈D) {a b : ℂ}
    (hA : Tendsto (θ∘α.extend) (𝓝[>] (0:ℝ)) (𝓝 a))
    (hB : Tendsto (θ∘ρ.extend) (𝓝[<] (1:ℝ)) (𝓝 b)) :
    ∃ γ : Path p q,(∀ t∈Ioo (0:I) 1,γ t∈D)∧
      Tendsto (θ∘γ.extend) (𝓝[>] (0:ℝ)) (𝓝 a)∧
      Tendsto (θ∘γ.extend) (𝓝[<] (1:ℝ)) (𝓝 b)∧
      (∀ t : ℝ,t≤1/4→γ.extend t=α.extend (4*t))∧
      (∀ t∈Icc (1/4:ℝ) (1/2),γ.extend t=μ.extend (4*t-1))∧
      (∀ t : ℝ,1/2≤t→γ.extend t=ρ.extend (2*t-1)) := by
  obtain ⟨γ,hγ,h0,hMid,h1⟩ := actual_physical_prefix_three_paths α μ ρ hα hμ hρ
  have hT : Tendsto (fun t:ℝ=>4*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : Continuous (fun t:ℝ=>4*t) := by fun_prop
      simpa using ((hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos (by norm_num) ht
  have hU : Tendsto (fun t:ℝ=>2*t-1) (𝓝[<] (1:ℝ)) (𝓝[<] (1:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : Continuous (fun t:ℝ=>2*t-1) := by fun_prop
      have he := (hc.continuousAt (x:=(1:ℝ))).tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
      norm_num at he
      exact he
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 2*t-1<1
      exact (by linarith [show t<1 from ht])
  refine ⟨γ,hγ,?_,?_,h0,hMid,h1⟩
  · refine (hA.comp hT).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/4 by norm_num)] with t ht
    change θ (α.extend (4*t))=θ (γ.extend t)
    rw [h0 t ht.2.le]
  · refine (hB.comp hU).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (1/2:ℝ)<1 by norm_num)] with t ht
    change θ (ρ.extend (2*t-1))=θ (γ.extend t)
    rw [h1 t ht.1.le]

/-- Actual fine middle: the old positive lift end z and the newly
constructed genuine marked-hop beginning are joined in a common
checked low rectangle. Following the hop to its actual intersection
time t gives the complete physical middle route. -/
theorem actual_fan_prefix_middle {Y : Set ℂ} {N : Filter ℂ} {P : ℂ→ℂ} {h : ℝ}
    (A : AF Y N P h) {J L : Set ℝ} (β : ProperIdealPath h 0 0 J L)
    {D : Set ℂ} (hβ : ∀ t∈Ioo (0:I) 1,P (β.path t)∈D)
    {a b τ : ℝ} (hτ : 0<τ) {z : S h} (hz : (z:ℂ)∈lowRect a b τ)
    (hβ0 : (β.path 0).re∈Ioo a b)
    (hLow : ∀ w∈S h,w∈lowRect a b τ→P w∈D)
    {t : I} (ht : t∈Ioo (0:I) 1) :
    ∃ μ : Path z (⟨β.path t,β.interior t ht⟩:S h),∀ s,P (μ s)∈D := by
  let v : ℝ→I := projIcc (0:ℝ) 1 zero_le_one
  let f : ℝ→ℂ := β.path∘v
  have fc : Continuous f := β.path.continuous.comp continuous_projIcc
  have f0 : f 0=β.path 0 := by
    change β.path (v 0)=_
    rw [show v 0=(0:I) from projIcc_of_mem _ (by norm_num)]
  have hA : ∀ᶠ u : ℝ in 𝓝[>] 0,(f u).re∈Ioo a b := by
    have hh := ((continuous_re.comp fc).continuousAt (x:=(0:ℝ))).tendsto
    rw [Function.comp_apply,f0] at hh
    exact (hh.eventually (Ioo_mem_nhds hβ0.1 hβ0.2)).filter_mono nhdsWithin_le_nhds
  have hB : ∀ᶠ u : ℝ in 𝓝[>] 0,(f u).im<τ := by
    have hh := ((continuous_im.comp fc).continuousAt (x:=(0:ℝ))).tendsto
    rw [Function.comp_apply,f0,β.start.2] at hh
    exact (hh.eventually (gt_mem_nhds hτ)).filter_mono nhdsWithin_le_nhds
  have hT : ∀ᶠ u:ℝ in 𝓝[>] 0,u∈Ioo (0:ℝ) (t:ℝ) := Ioo_mem_nhdsGT ht.1
  obtain ⟨u,hu,hA',hB'⟩ := (hT.and (hA.and hB)).exists
  have hu1 : u<1 := hu.2.trans ht.2
  let s : I := ⟨u,hu.1.le,hu1.le⟩
  have hs : s∈Ioo (0:I) 1 := ⟨hu.1,hu1⟩
  have hfs : f u=β.path s := by
    change β.path (v u)=_
    rw [show v u=s from projIcc_of_mem _ ⟨hu.1.le,hu1.le⟩]
  rw [hfs] at hA' hB'
  have hsL : β.path s∈lowRect a b τ := ⟨⟨hA'.1.le,hA'.2.le⟩,(β.interior s hs).1,hB'⟩
  let z' : S h := ⟨β.path s,β.interior s hs⟩
  obtain ⟨γ,hγ⟩ := actual_fine_low_rectangle_join A hz (y:=z') hsL hLow
  have hst : s≤t := hu.2.le
  let Lf : I→I := Icc.convexComb s t
  have Lc : Continuous Lf := Icc.continuous_convexComb s t
  have Lm : ∀ v : I,Lf v∈Ioo (0:I) 1 := fun v=>
    ⟨hs.1.trans_le (Icc.le_convexComb hst v),(Icc.convexComb_le hst v).trans_lt ht.2⟩
  let f' : I→S h := fun v=>⟨β.path (Lf v),β.interior _ (Lm v)⟩
  have f'c : Continuous f' := (β.path.continuous.comp Lc).subtype_mk _
  let δ : Path z' (⟨β.path t,β.interior t ht⟩:S h) :=
    ⟨⟨f',f'c⟩,by apply Subtype.ext;change β.path (Lf 0)=β.path s;simp [Lf],
      by apply Subtype.ext;change β.path (Lf 1)=β.path t;simp [Lf]⟩
  refine ⟨γ.trans δ,?_⟩
  intro v
  rw [Path.trans_apply]
  split_ifs with hv
  · exact hγ _
  · exact hβ _ (Lm _)

end GeneralMultibrot.CanonicalFullContinuum
